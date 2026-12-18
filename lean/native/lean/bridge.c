// Pure narrow wrappers. No IO result, world token, gas, EVM dispatch or
// protocol parsing. Check the ABI bounds even when Lean checked the encoding.
#include <lean/lean.h>
#include <string.h>
#include "libomegyu_curves.h"

static size_t width(uint8_t curve, uint8_t group) {
    if (curve > BLS381 || (group != 1 && group != 2)) return 0;
    return (curve == BN254 ? 64 : 48) * group;
}

static lean_obj_res some(lean_obj_arg value) {
    lean_object *o = lean_alloc_ctor(1, 1, 0);
    lean_ctor_set(o, 0, value);
    return o;
}

// Outer none indicates an ABI or host error. A false predicate is a value.
static lean_obj_res truth(int result) {
    return result == 0 || result == 1 ? some(lean_box(result)) : lean_box(0);
}

static lean_obj_res bytes(const uint8_t *p, size_t n) {
    lean_object *o = lean_alloc_sarray(1, n, n);
    memcpy(lean_sarray_cptr(o), p, n);
    return some(o);
}

LEAN_EXPORT lean_obj_res omegyu_member(uint8_t curve, uint8_t group, b_lean_obj_arg p) {
    size_t n = width(curve, group);
    if (!n || lean_sarray_size(p) != n) return lean_box(0);
    return truth(gnark_member(curve, group, lean_sarray_cptr(p)));
}

static lean_obj_res arithmetic(uint8_t curve, b_lean_obj_arg p, b_lean_obj_arg q, bool mul) {
    uint8_t out[64];
    size_t n = width(curve, 1);
    if (!n || lean_sarray_size(p) != n || lean_sarray_size(q) != (mul ? 32 : n))
        return lean_box(0);
    int result = (mul ? gnark_mul : gnark_add)(curve, lean_sarray_cptr(p), lean_sarray_cptr(q), out);
    return result == 1 ? bytes(out, n) : lean_box(0);
}

LEAN_EXPORT lean_obj_res omegyu_add(uint8_t curve, b_lean_obj_arg p, b_lean_obj_arg q) {
    return arithmetic(curve, p, q, false);
}

LEAN_EXPORT lean_obj_res omegyu_mul(uint8_t curve, b_lean_obj_arg p, b_lean_obj_arg scalar) {
    return arithmetic(curve, p, scalar, true);
}

LEAN_EXPORT lean_obj_res omegyu_pair(uint8_t curve, b_lean_obj_arg p, b_lean_obj_arg q) {
    size_t n = width(curve, 1), a = lean_sarray_size(p), b = lean_sarray_size(q);
    if (!n || !a || a % n || b % (2*n) || a/n != b/(2*n)) return lean_box(0);
    return truth(gnark_pair(curve, lean_sarray_cptr(p), lean_sarray_cptr(q), a/n));
}

LEAN_EXPORT lean_obj_res omegyu_recover(b_lean_obj_arg h, uint8_t parity,
                                        b_lean_obj_arg r, b_lean_obj_arg s) {
    if (lean_sarray_size(h) != 32 || parity > 1 ||
        lean_sarray_size(r) != 32 || lean_sarray_size(s) != 32) return lean_box(0);
    uint8_t out[64];
    int result = gnark_recover(lean_sarray_cptr(h), parity, lean_sarray_cptr(r),
                               lean_sarray_cptr(s), out);
    if (result == 0) return some(lean_box(0));
    return result == 1 ? some(bytes(out, 64)) : lean_box(0);
}

// EIP-2537 uses uncompressed affine coordinates. Lean removes the padding
// and checks field bounds, lengths and group membership before arithmetic.
static size_t affine_width(uint8_t g) { return g == 1 ? 96 : g == 2 ? 192 : 0; }

LEAN_EXPORT lean_obj_res omegyu_bls_member(uint8_t g, uint8_t subgroup, b_lean_obj_arg p) {
    size_t n = affine_width(g);
    if (!n || lean_sarray_size(p) != n) return lean_box(0);
    return truth(gnark_bls_member(g, subgroup, lean_sarray_cptr(p)));
}

LEAN_EXPORT lean_obj_res omegyu_bls_add(uint8_t g, b_lean_obj_arg a, b_lean_obj_arg b) {
    uint8_t out[192];
    size_t n = affine_width(g);
    if (!n || lean_sarray_size(a) != n || lean_sarray_size(b) != n) return lean_box(0);
    int ok = gnark_bls_add(g, lean_sarray_cptr(a), lean_sarray_cptr(b), out);
    return ok == 1 ? bytes(out, n) : lean_box(0);
}

LEAN_EXPORT lean_obj_res omegyu_bls_msm(uint8_t g, b_lean_obj_arg a, b_lean_obj_arg k) {
    uint8_t out[192];
    size_t n = affine_width(g), len = lean_sarray_size(a), ks = lean_sarray_size(k);
    if (!n || !len || len % n || ks % 32 || len/n != ks/32) return lean_box(0);
    int ok = gnark_bls_msm(g, lean_sarray_cptr(a), lean_sarray_cptr(k), len/n, out);
    return ok == 1 ? bytes(out, n) : lean_box(0);
}

LEAN_EXPORT lean_obj_res omegyu_bls_pair(b_lean_obj_arg a, b_lean_obj_arg b) {
    size_t n = lean_sarray_size(a), m = lean_sarray_size(b);
    if (!n || n % 96 || m % 192 || n/96 != m/192) return lean_box(0);
    return truth(gnark_bls_pair(lean_sarray_cptr(a), lean_sarray_cptr(b), n/96));
}

LEAN_EXPORT lean_obj_res omegyu_bls_map(uint8_t g, b_lean_obj_arg a) {
    uint8_t out[192];
    size_t n = affine_width(g);
    if (!n || lean_sarray_size(a) != n/2) return lean_box(0);
    int ok = gnark_bls_map(g, lean_sarray_cptr(a), out);
    return ok == 1 ? bytes(out, n) : lean_box(0);
}
