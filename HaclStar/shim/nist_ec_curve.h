#ifndef TLS13_NIST_EC_CURVE_H
#define TLS13_NIST_EC_CURVE_H

#include <stddef.h>
#include <stdint.h>
#include <string.h>
#include "lib_memzero0.h"
#include "p224_64.c"
#include "p256_64.c"
#include "p384_64.c"
#include "p521_64.c"

/* Field operations dispatch only on the public curve. Elements occupy the
 * first 4, 6 or 9 words. The three Montgomery fields have canonical limbs.
 * P-521 has tight radix-2^58 limbs and must be serialized to test for zero. */
typedef uint64_t nist_fe[9];
typedef struct {
    nist_fe x, y, z;
} nist_point;

typedef struct {
    uint32_t bits, width;
    uint8_t p[66], n[66], gx[66], gy[66];
    nist_fe b;
    void (*add)(uint64_t *, const uint64_t *, const uint64_t *);
    void (*sub)(uint64_t *, const uint64_t *, const uint64_t *);
    void (*mul)(uint64_t *, const uint64_t *, const uint64_t *);
    void (*square)(uint64_t *, const uint64_t *);
    void (*select)(uint64_t *, unsigned char, const uint64_t *, const uint64_t *);
    void (*one)(uint64_t *);
    void (*from_le)(uint64_t *, const uint8_t *);
    void (*to_le)(uint8_t *, const uint64_t *);
    void (*to_mont)(uint64_t *, const uint64_t *);
    void (*from_mont)(uint64_t *, const uint64_t *);
} nist_curve;

/* P-521 add/sub produce loose bounds. Carry immediately to maintain the tight
 * invariant. Every tight input is also a valid loose input to carry_mul/square. */
static void nist_p521_add(uint64_t *out, const uint64_t *a, const uint64_t *b)
{
    fiat_p521_add(out, a, b);
    fiat_p521_carry(out, out);
}

static void nist_p521_sub(uint64_t *out, const uint64_t *a, const uint64_t *b)
{
    fiat_p521_sub(out, a, b);
    fiat_p521_carry(out, out);
}

static void nist_p521_one(uint64_t *out)
{
    memset(out, 0, sizeof(nist_fe));
    out[0] = 1;
}

#include "nist_ec_params.h"

static const nist_curve *nist_get_curve(uint8_t tag)
{
    return tag < sizeof(nist_curves) / sizeof(nist_curves[0]) ? &nist_curves[tag] : NULL;
}

/* SEC1 is big-endian. Fiat serializes little-endian standard residues.
 * Callers establish in < p before importing untrusted coordinates. */
static void nist_fe_import(const nist_curve *c, nist_fe out, const uint8_t *in)
{
    uint8_t le[66];
    for (size_t i = 0; i < c->width; i++)
        le[i] = in[c->width - 1 - i];
    c->from_le(out, le);
    if (c->to_mont)
        c->to_mont(out, out);
    Lib_Memzero0_memzero0(le, sizeof(le));
}

static void nist_fe_export(const nist_curve *c, uint8_t *out, const nist_fe in)
{
    uint8_t le[66];
    nist_fe standard;
    if (c->from_mont) {
        c->from_mont(standard, in);
        c->to_le(le, standard);
    } else {
        c->to_le(le, in);
    }
    for (size_t i = 0; i < c->width; i++)
        out[i] = le[c->width - 1 - i];
    Lib_Memzero0_memzero0(standard, sizeof(standard));
    Lib_Memzero0_memzero0(le, sizeof(le));
}

static int nist_fe_nonzero(const nist_curve *c, const nist_fe in)
{
    uint8_t bytes[66], any = 0;
    nist_fe_export(c, bytes, in);
    for (size_t i = 0; i < c->width; i++)
        any |= bytes[i];
    Lib_Memzero0_memzero0(bytes, sizeof(bytes));
    return any != 0;
}

static void nist_infinity(const nist_curve *c, nist_point *out)
{
    memset(out, 0, sizeof(*out));
    c->one(out->y);
}

static void nist_generator(const nist_curve *c, nist_point *out)
{
    memset(out, 0, sizeof(*out));
    nist_fe_import(c, out->x, c->gx);
    nist_fe_import(c, out->y, c->gy);
    c->one(out->z);
}

/* Input length is checked at the FFI boundary. SEC1 infinity and compressed
 * points are excluded. All four groups have cofactor one, so the affine curve
 * equation and canonical coordinate checks suffice. */
static int nist_point_decode(const nist_curve *c, nist_point *out, const uint8_t *in)
{
    const uint8_t *x = in + 1;
    const uint8_t *y = x + c->width;
    if (in[0] != 4 || memcmp(x, c->p, c->width) >= 0 || memcmp(y, c->p, c->width) >= 0) {
        Lib_Memzero0_memzero0(out, sizeof(*out));
        return 0;
    }

    nist_fe rhs, tmp;
    memset(out, 0, sizeof(*out));
    nist_fe_import(c, out->x, x);
    nist_fe_import(c, out->y, y);
    c->one(out->z);
    c->square(rhs, out->x);
    c->mul(rhs, rhs, out->x);
    c->add(tmp, out->x, out->x);
    c->add(tmp, tmp, out->x);
    c->sub(rhs, rhs, tmp);
    c->add(rhs, rhs, c->b);
    c->square(tmp, out->y);
    c->sub(tmp, tmp, rhs);
    int ok = !nist_fe_nonzero(c, tmp);
    Lib_Memzero0_memzero0(rhs, sizeof(rhs));
    Lib_Memzero0_memzero0(tmp, sizeof(tmp));
    if (!ok)
        Lib_Memzero0_memzero0(out, sizeof(*out));
    return ok;
}

/* Renes, Costello and Batina, https://eprint.iacr.org/2015/1060,
 * Algorithm 4. Each group of operations follows the indicated paper steps.
 * Coordinates are homogeneous (X:Y:Z), so affine x = X/Z and y = Y/Z.
 * Keeping r separate permits aliasing either input. */
static void nist_point_add(const nist_curve *c, nist_point *out,
                           const nist_point *p, const nist_point *q)
{
    struct { nist_fe t0, t1, t2, t3, t4; } t;
    nist_point r = {0};

    /* 1–8 */
    c->mul(t.t0, p->x, q->x);
    c->mul(t.t1, p->y, q->y);
    c->mul(t.t2, p->z, q->z);
    c->add(t.t3, p->x, p->y);
    c->add(t.t4, q->x, q->y);
    c->mul(t.t3, t.t3, t.t4);
    c->add(t.t4, t.t0, t.t1);
    c->sub(t.t3, t.t3, t.t4);

    /* 9–18 */
    c->add(t.t4, p->y, p->z);
    c->add(r.x, q->y, q->z);
    c->mul(t.t4, t.t4, r.x);
    c->add(r.x, t.t1, t.t2);
    c->sub(t.t4, t.t4, r.x);
    c->add(r.x, p->x, p->z);
    c->add(r.y, q->x, q->z);
    c->mul(r.x, r.x, r.y);
    c->add(r.y, t.t0, t.t2);
    c->sub(r.y, r.x, r.y);

    /* 19–34 */
    c->mul(r.z, c->b, t.t2);
    c->sub(r.x, r.y, r.z);
    c->add(r.z, r.x, r.x);
    c->add(r.x, r.x, r.z);
    c->sub(r.z, t.t1, r.x);
    c->add(r.x, t.t1, r.x);
    c->mul(r.y, c->b, r.y);
    c->add(t.t1, t.t2, t.t2);
    c->add(t.t2, t.t1, t.t2);
    c->sub(r.y, r.y, t.t2);
    c->sub(r.y, r.y, t.t0);
    c->add(t.t1, r.y, r.y);
    c->add(r.y, t.t1, r.y);
    c->add(t.t1, t.t0, t.t0);
    c->add(t.t0, t.t1, t.t0);
    c->sub(t.t0, t.t0, t.t2);

    /* 35–43 */
    c->mul(t.t1, t.t4, r.y);
    c->mul(t.t2, t.t0, r.y);
    c->mul(r.y, r.x, r.z);
    c->add(r.y, r.y, t.t2);
    c->mul(r.x, t.t3, r.x);
    c->sub(r.x, r.x, t.t1);
    c->mul(r.z, t.t4, r.z);
    c->mul(t.t1, t.t3, t.t0);
    c->add(r.z, r.z, t.t1);
    *out = r;
    Lib_Memzero0_memzero0(&r, sizeof(r));
    Lib_Memzero0_memzero0(&t, sizeof(t));
}

/* RCB Algorithm 6, also defined at infinity. */
static void nist_point_double(const nist_curve *c, nist_point *out, const nist_point *p)
{
    struct { nist_fe t0, t1, t2, t3; } t;
    nist_point r = {0};

    /* 1–15 */
    c->square(t.t0, p->x);
    c->square(t.t1, p->y);
    c->square(t.t2, p->z);
    c->mul(t.t3, p->x, p->y);
    c->add(t.t3, t.t3, t.t3);
    c->mul(r.z, p->x, p->z);
    c->add(r.z, r.z, r.z);
    c->mul(r.y, c->b, t.t2);
    c->sub(r.y, r.y, r.z);
    c->add(r.x, r.y, r.y);
    c->add(r.y, r.x, r.y);
    c->sub(r.x, t.t1, r.y);
    c->add(r.y, t.t1, r.y);
    c->mul(r.y, r.x, r.y);
    c->mul(r.x, r.x, t.t3);

    /* 16–27 */
    c->add(t.t3, t.t2, t.t2);
    c->add(t.t2, t.t2, t.t3);
    c->mul(r.z, c->b, r.z);
    c->sub(r.z, r.z, t.t2);
    c->sub(r.z, r.z, t.t0);
    c->add(t.t3, r.z, r.z);
    c->add(r.z, r.z, t.t3);
    c->add(t.t3, t.t0, t.t0);
    c->add(t.t0, t.t3, t.t0);
    c->sub(t.t0, t.t0, t.t2);
    c->mul(t.t0, t.t0, r.z);
    c->add(r.y, r.y, t.t0);

    /* 28–34 */
    c->mul(t.t0, p->y, p->z);
    c->add(t.t0, t.t0, t.t0);
    c->mul(r.z, t.t0, r.z);
    c->sub(r.x, r.x, r.z);
    c->mul(r.z, t.t0, t.t1);
    c->add(r.z, r.z, r.z);
    c->add(r.z, r.z, r.z);
    *out = r;
    Lib_Memzero0_memzero0(&r, sizeof(r));
    Lib_Memzero0_memzero0(&t, sizeof(t));
}

/* Fixed-window multiplication scans the entire table in order for every
 * nibble, including leading zeroes. Fiat's selectznz uses a value barrier
 * to protect the mask from conversion to a data-dependent branch. */
static void nist_point_mul(const nist_curve *c, nist_point *out, const nist_point *p,
                           const uint8_t *scalar)
{
    struct {
        nist_point table[16], accumulator, selected;
        uint8_t digit;
    } w = {0};
    nist_infinity(c, &w.table[0]);
    w.table[1] = *p;
    for (size_t i = 2; i < 16; i++)
        nist_point_add(c, &w.table[i], &w.table[i - 1], p);
    w.accumulator = w.table[0];
    for (size_t i = 0; i < 2 * c->width; i++) {
        for (unsigned j = 0; j < 4; j++)
            nist_point_double(c, &w.accumulator, &w.accumulator);
        unsigned shift = (i & 1) ? 0 : 4;
        w.digit = (scalar[i / 2] >> shift) & 15;
        for (uint8_t j = 0; j < 16; j++) {
            unsigned char take = (w.digit == j);
            c->select(w.selected.x, take, w.selected.x, w.table[j].x);
            c->select(w.selected.y, take, w.selected.y, w.table[j].y);
            c->select(w.selected.z, take, w.selected.z, w.table[j].z);
        }
        nist_point_add(c, &w.accumulator, &w.accumulator, &w.selected);
    }
    *out = w.accumulator;
    Lib_Memzero0_memzero0(&w, sizeof(w));
}

/* Square-and-multiply branches only on the fixed, public exponent p-2.
 * Subtraction propagates across byte boundaries for P-224. */
static void nist_fe_inv(const nist_curve *c, nist_fe out, const nist_fe in)
{
    uint8_t exponent[66];
    unsigned borrow = 2;
    for (size_t i = c->width; i > 0; i--) {
        unsigned byte = c->p[i - 1];
        exponent[i - 1] = (uint8_t)(byte - borrow);
        borrow = byte < borrow;
    }
    c->one(out);
    for (size_t i = 0; i < c->width; i++) {
        for (unsigned bit = 0x80; bit > 0; bit >>= 1) {
            c->square(out, out);
            if (exponent[i] & bit)
                c->mul(out, out, in);
        }
    }
    Lib_Memzero0_memzero0(exponent, sizeof(exponent));
}

static int nist_point_affine(const nist_curve *c, uint8_t *x, uint8_t *y,
                             const nist_point *p)
{
    if (!nist_fe_nonzero(c, p->z)) {
        Lib_Memzero0_memzero0(x, c->width);
        if (y)
            Lib_Memzero0_memzero0(y, c->width);
        return 0;
    }
    nist_fe inverse, coord;
    nist_fe_inv(c, inverse, p->z);
    c->mul(coord, p->x, inverse);
    nist_fe_export(c, x, coord);
    if (y) {
        c->mul(coord, p->y, inverse);
        nist_fe_export(c, y, coord);
    }
    Lib_Memzero0_memzero0(inverse, sizeof(inverse));
    Lib_Memzero0_memzero0(coord, sizeof(coord));
    return 1;
}

static int nist_point_x(const nist_curve *c, uint8_t *out, const nist_point *p)
{
    return nist_point_affine(c, out, NULL, p);
}

static int nist_point_encode(const nist_curve *c, uint8_t *out, const nist_point *p)
{
    if (!nist_point_affine(c, out + 1, out + 1 + c->width, p)) {
        Lib_Memzero0_memzero0(out, 1 + 2 * c->width);
        return 0;
    }
    out[0] = 4;
    return 1;
}

#endif
