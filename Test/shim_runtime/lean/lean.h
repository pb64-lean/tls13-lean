/* Test-only subset of Lean 4.35's C ABI. The sanitizer harness implements
 * these functions with exact-size malloc allocations and unique ownership.
 * Never add this directory to the production include path. */
#ifndef TLS13_TEST_LEAN_H
#define TLS13_TEST_LEAN_H

#include <assert.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifdef NDEBUG
#error "shim_sanitizer_test requires assertions"
#endif

#define LEAN_EXPORT
enum { LeanMaxCtorTag = 243, LeanScalarArray = 248, LeanString = 249 };

typedef struct {
  int m_rc;
  unsigned m_cs_sz : 16;
  unsigned m_other : 8;
  unsigned m_tag : 8;
} lean_object;
typedef lean_object *lean_obj_arg;
typedef lean_object *b_lean_obj_arg;
typedef lean_object *lean_obj_res;

typedef struct {
  lean_object m_header;
  lean_object *m_objs[];
} lean_ctor_object;

typedef struct {
  lean_object m_header;
  size_t m_size, m_capacity;
  uint8_t m_data[];
} lean_sarray_object;

typedef struct {
  lean_object m_header;
  size_t m_size, m_capacity, m_length;
  char m_data[];
} lean_string_object;

static inline lean_object *lean_box(size_t n) {
  return (lean_object *)((n << 1) | 1);
}

static inline bool lean_is_scalar(lean_object *o) {
  return ((uintptr_t)o & 1) != 0;
}

static inline size_t lean_sarray_size(b_lean_obj_arg o) {
  assert(!lean_is_scalar(o) && o->m_tag == LeanScalarArray && o->m_other == 1);
  return ((lean_sarray_object *)o)->m_size;
}

static inline uint8_t *lean_sarray_cptr(lean_object *o) {
  assert(lean_sarray_size(o) <= ((lean_sarray_object *)o)->m_capacity);
  return ((lean_sarray_object *)o)->m_data;
}

lean_obj_res lean_alloc_sarray(unsigned elem_size, size_t size, size_t capacity);
lean_obj_res lean_alloc_ctor(unsigned tag, unsigned fields, unsigned scalar_size);
void lean_ctor_set(lean_object *o, unsigned i, lean_object *value);
void lean_dec_ref(lean_object *o);
static inline void lean_dec(lean_object *o) {
  if (!lean_is_scalar(o)) lean_dec_ref(o);
}
lean_obj_res lean_mk_string(const char *s);
lean_obj_res lean_mk_io_user_error(lean_obj_arg message);
lean_obj_res lean_io_result_mk_ok(lean_obj_arg value);
lean_obj_res lean_io_result_mk_error(lean_obj_arg error);

#endif
