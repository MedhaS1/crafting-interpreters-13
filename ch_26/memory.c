#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "compiler.h"
#include "memory.h"
#include "vm.h"

#ifdef DEBUG_LOG_GC
#include "debug.h"
#endif

#define GC_HEAP_GROW_FACTOR 2

// Size of each semispace. Objects live here, but their extra data
// (string chars, chunks, upvalue arrays) is still allocated with malloc.
#define HEAP_SIZE (64 * 1024 * 1024)

static size_t align(size_t size) {
  return (size + 7) & ~(size_t)7;
}

void initHeap() {
  vm.heapStart = (char*)malloc(HEAP_SIZE);
  vm.otherSpace = (char*)malloc(HEAP_SIZE);
  if (vm.heapStart == NULL || vm.otherSpace == NULL) exit(1);
  vm.heapTop = vm.heapStart;
  vm.heapEnd = vm.heapStart + HEAP_SIZE;
}

// Since objects can move, we only collect between instructions
// (safe points). Allocating just asks for a collection.
static void requestGC() {
#ifdef DEBUG_STRESS_GC
  vm.gcPending = true;
#endif

  if (vm.bytesAllocated > vm.nextGC ||
      vm.heapTop - vm.heapStart > HEAP_SIZE / 2) {
    vm.gcPending = true;
  }
}

void* allocateInHeap(size_t size) {
  size = align(size);
  if (vm.heapTop + size > vm.heapEnd) {
    fprintf(stderr, "Out of memory.\n");
    exit(1);
  }

  void* result = vm.heapTop;
  vm.heapTop += size;
  vm.bytesAllocated += size;
  requestGC();
  return result;
}

void* reallocate(void* pointer, size_t oldSize, size_t newSize) {
  vm.bytesAllocated += newSize - oldSize;
  if (newSize > oldSize) {
    requestGC();
  }

  if (newSize == 0) {
    free(pointer);
    return NULL;
  }

  void* result = realloc(pointer, newSize);
  if (result == NULL) exit(1);
  return result;
}

static size_t objectSize(Obj* object) {
  switch (object->type) {
    case OBJ_CLOSURE:  return align(sizeof(ObjClosure));
    case OBJ_FUNCTION: return align(sizeof(ObjFunction));
    case OBJ_NATIVE:   return align(sizeof(ObjNative));
    case OBJ_STRING:   return align(sizeof(ObjString));
    case OBJ_UPVALUE:  return align(sizeof(ObjUpvalue));
  }
  return 0;
}

// Copies an object into to space and leaves a forwarding pointer
// behind. If it was already copied, just returns the new address.
static Obj* copyObject(Obj* object) {
  if (object == NULL) return NULL;
  if (object->forward != NULL) return object->forward;

  size_t size = objectSize(object);
  Obj* copy = (Obj*)vm.heapTop;
  vm.heapTop += size;
  memcpy(copy, object, size);

  // A closed upvalue points at its own "closed" field, which moved.
  if (object->type == OBJ_UPVALUE) {
    ObjUpvalue* oldUpvalue = (ObjUpvalue*)object;
    ObjUpvalue* newUpvalue = (ObjUpvalue*)copy;
    if (oldUpvalue->location == &oldUpvalue->closed) {
      newUpvalue->location = &newUpvalue->closed;
    }
  }

  object->forward = copy;

#ifdef DEBUG_LOG_GC
  printf("%p copy to %p ", (void*)object, (void*)copy);
  printValue(OBJ_VAL(copy));
  printf("\n");
#endif

  return copy;
}

static void copyValue(Value* value) {
  if (IS_OBJ(*value)) {
    *value = OBJ_VAL(copyObject(AS_OBJ(*value)));
  }
}

static void copyArray(ValueArray* array) {
  for (int i = 0; i < array->count; i++) {
    copyValue(&array->values[i]);
  }
}

static void copyTable(Table* table) {
  for (int i = 0; i < table->capacity; i++) {
    Entry* entry = &table->entries[i];
    entry->key = (ObjString*)copyObject((Obj*)entry->key);
    copyValue(&entry->value);
  }
}

// Fixes the references inside an object that is already in to space.
static void scanObject(Obj* object) {
  switch (object->type) {
    case OBJ_CLOSURE: {
      ObjClosure* closure = (ObjClosure*)object;
      closure->function = (ObjFunction*)copyObject(
          (Obj*)closure->function);
      for (int i = 0; i < closure->upvalueCount; i++) {
        closure->upvalues[i] = (ObjUpvalue*)copyObject(
            (Obj*)closure->upvalues[i]);
      }
      break;
    }
    case OBJ_FUNCTION: {
      ObjFunction* function = (ObjFunction*)object;
      function->name = (ObjString*)copyObject((Obj*)function->name);
      copyArray(&function->chunk.constants);
      break;
    }
    case OBJ_UPVALUE: {
      ObjUpvalue* upvalue = (ObjUpvalue*)object;
      copyValue(&upvalue->closed);
      if (upvalue->location == &upvalue->closed) {
        // Closed upvalues are no longer in the open list.
        upvalue->next = NULL;
      } else {
        upvalue->next = (ObjUpvalue*)copyObject((Obj*)upvalue->next);
      }
      break;
    }
    case OBJ_NATIVE:
    case OBJ_STRING:
      break;
  }
}

// Frees the data an object owns that was allocated with malloc. The object
// itself lives in a semispace so it doesn't get freed on its own.
static void freeObject(Obj* object) {
#ifdef DEBUG_LOG_GC
  printf("%p free type %d\n", (void*)object, object->type);
#endif

  switch (object->type) {
    case OBJ_CLOSURE: {
      ObjClosure* closure = (ObjClosure*)object;
      FREE_ARRAY(ObjUpvalue*, closure->upvalues,
                 closure->upvalueCount);
      break;
    }
    case OBJ_FUNCTION: {
      ObjFunction* function = (ObjFunction*)object;
      freeChunk(&function->chunk);
      break;
    }
    case OBJ_STRING: {
      ObjString* string = (ObjString*)object;
      FREE_ARRAY(char, string->chars, string->length + 1);
      break;
    }
    case OBJ_NATIVE:
    case OBJ_UPVALUE:
      break;
  }
}

static void copyRoots() {
  for (Value* slot = vm.stack; slot < vm.stackTop; slot++) {
    copyValue(slot);
  }

  for (int i = 0; i < vm.frameCount; i++) {
    vm.frames[i].closure = (ObjClosure*)copyObject(
        (Obj*)vm.frames[i].closure);
  }

  vm.openUpvalues = (ObjUpvalue*)copyObject((Obj*)vm.openUpvalues);

  copyTable(&vm.globals);
}

// The string table is weak: drop strings that weren't copied.
static void fixStringTable() {
  for (int i = 0; i < vm.strings.capacity; i++) {
    Entry* entry = &vm.strings.entries[i];
    if (entry->key == NULL) continue;

    if (entry->key->obj.forward != NULL) {
      entry->key = (ObjString*)entry->key->obj.forward;
    } else {
      tableDelete(&vm.strings, entry->key);
    }
  }
}

void collectGarbage() {
#ifdef DEBUG_LOG_GC
  printf("-- gc begin\n");
  size_t before = vm.bytesAllocated;
#endif

  // Flip the semispaces.
  char* fromStart = vm.heapStart;
  char* fromTop = vm.heapTop;
  vm.bytesAllocated -= fromTop - fromStart;

  vm.heapStart = vm.otherSpace;
  vm.otherSpace = fromStart;
  vm.heapTop = vm.heapStart;
  vm.heapEnd = vm.heapStart + HEAP_SIZE;

  // Cheney's algorithm: copy the roots, then scan to space
  // from left to right. The scan pointer catching up to the top means
  // everything reachable has been copied.
  char* scan = vm.heapStart;
  copyRoots();
  while (scan < vm.heapTop) {
    Obj* object = (Obj*)scan;
    scanObject(object);
    scan += objectSize(object);
  }

  fixStringTable();

  // Anything left in from space without a forwarding pointer is
  // garbage, so free the memory it owns.
  for (char* p = fromStart; p < fromTop; ) {
    Obj* object = (Obj*)p;
    p += objectSize(object);
    if (object->forward == NULL) freeObject(object);
  }

  vm.bytesAllocated += vm.heapTop - vm.heapStart;
  vm.nextGC = vm.bytesAllocated * GC_HEAP_GROW_FACTOR;
  vm.gcPending = false;

#ifdef DEBUG_LOG_GC
  printf("-- gc end\n");
  printf("   collected %zu bytes (from %zu to %zu) next at %zu\n",
         before - vm.bytesAllocated, before, vm.bytesAllocated,
         vm.nextGC);
#endif
}

void freeObjects() {
  for (char* p = vm.heapStart; p < vm.heapTop; ) {
    Obj* object = (Obj*)p;
    p += objectSize(object);
    freeObject(object);
  }

  free(vm.heapStart);
  free(vm.otherSpace);
}
