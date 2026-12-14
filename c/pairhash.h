/* pairhash 0.0.4: a keyed hash for hash maps with a proven limit on collisions.
 * The same output as the Rust crate. See DESIGN.md for the algorithm, the proof, and what it does not cover.
 * It is not a cryptographic hash. One header, C99 or C++11. License: MIT OR Apache-2.0.
 *
 *     static pairhash_table table;            // once per process, from 260 random words
 *     pairhash_table_init(&table, random260);
 *     pairhash_keys keys;                     // once per map, from 6 random words
 *     pairhash_keys_init(&keys, random6);
 *     uint64_t h = pairhash(&table, &keys, data, size);
 *
 * Take the random words from the operating system. The limit on collisions holds only if they are secret.
 */
#ifndef PAIRHASH_H
#define PAIRHASH_H

#include <stddef.h>
#include <stdint.h>
#include <string.h>

#if defined(_MSC_VER) && defined(_M_X64) && !defined(__clang__)
#include <intrin.h>
#endif

#if defined(_MSC_VER)
#define PAIRHASH_INLINE static __forceinline
#define PAIRHASH_NOINLINE static __declspec(noinline)
#elif defined(__GNUC__)
#define PAIRHASH_INLINE static inline __attribute__((always_inline))
#define PAIRHASH_NOINLINE static __attribute__((noinline, unused))
#else
#define PAIRHASH_INLINE static inline
#define PAIRHASH_NOINLINE static inline
#endif

#define PAIRHASH_WORDS 128      /* key words per block */
#define PAIRHASH_WRITE_WORDS 9  /* key words for each write */
#define PAIRHASH_TABLE_RANDOM 260
#define PAIRHASH_KEYS_RANDOM 6

typedef struct { uint64_t lo, hi; } pairhash_u128;

/* Shared by every map of the process. */
typedef struct {
    uint64_t words[PAIRHASH_WORDS];
    pairhash_u128 point;
    uint64_t long_words[PAIRHASH_WORDS]; /* for data of more than 64 bytes only */
    pairhash_u128 long_point;
} pairhash_table;

/* Different for every map. */
typedef struct { pairhash_u128 a0, a1, b; } pairhash_keys;

typedef struct {
    pairhash_u128 acc, chain;
    unsigned used;
    const pairhash_table *table;
    const pairhash_keys *keys;
} pairhash_state;

/* 128 bit arithmetic */

PAIRHASH_INLINE pairhash_u128 pairhash__add(pairhash_u128 a, pairhash_u128 b) {
    pairhash_u128 r;
    r.lo = a.lo + b.lo;
    r.hi = a.hi + b.hi + (r.lo < a.lo);
    return r;
}

PAIRHASH_INLINE pairhash_u128 pairhash__add64(pairhash_u128 a, uint64_t b) {
    a.lo += b;
    a.hi += a.lo < b;
    return a;
}

PAIRHASH_INLINE pairhash_u128 pairhash__mul(uint64_t a, uint64_t b) {
    pairhash_u128 r;
#if defined(__SIZEOF_INT128__) && !defined(PAIRHASH_NO_INT128)
    __extension__ typedef unsigned __int128 pairhash__wide;
    pairhash__wide p = (pairhash__wide)a * b;
    r.lo = (uint64_t)p;
    r.hi = (uint64_t)(p >> 64);
#elif defined(_MSC_VER) && defined(_M_X64) && !defined(__clang__) && !defined(PAIRHASH_NO_INT128)
    r.lo = _umul128(a, b, &r.hi);
#else
    uint64_t al = (uint32_t)a, ah = a >> 32, bl = (uint32_t)b, bh = b >> 32;
    uint64_t ll = al * bl, lh = al * bh, hl = ah * bl, hh = ah * bh;
    uint64_t mid = (ll >> 32) + (uint32_t)lh + (uint32_t)hl;
    r.lo = mid << 32 | (uint32_t)ll;
    r.hi = hh + (lh >> 32) + (hl >> 32) + (mid >> 32);
#endif
    return r;
}

/* x modulo 2^127 - 1, at most 2^127 - 1 */
PAIRHASH_INLINE pairhash_u128 pairhash__reduce(pairhash_u128 x) {
    uint64_t top = x.hi >> 63;
    x.hi &= UINT64_MAX >> 1;
    return pairhash__add64(x, top);
}

/* x * point modulo 2^127 - 1, fully reduced, for x <= 2^127 - 1 and point < 2^126 */
PAIRHASH_INLINE pairhash_u128 pairhash__mul_mod(pairhash_u128 x, pairhash_u128 point) {
    pairhash_u128 ll = pairhash__mul(x.lo, point.lo), hh = pairhash__mul(x.hi, point.hi);
    /* (x.hi < 2^63 and point.hi < 2^62, so this cannot overflow.) */
    pairhash_u128 mid = pairhash__add(pairhash__mul(x.lo, point.hi), pairhash__mul(x.hi, point.lo));
    pairhash_u128 low, high, r;
    mid = pairhash__add64(mid, ll.hi);
    high = pairhash__add64(hh, mid.hi);
    high.hi = high.hi << 1 | high.lo >> 63;
    high.lo = high.lo << 1 | mid.lo >> 63;
    low.lo = ll.lo;
    low.hi = mid.lo & (UINT64_MAX >> 1);
    r = pairhash__reduce(pairhash__add(low, high));
    if (r.lo == UINT64_MAX && r.hi == UINT64_MAX >> 1) r.lo = r.hi = 0;
    return r;
}

/* Two more coefficients for a polynomial */
PAIRHASH_INLINE pairhash_u128 pairhash__extend(pairhash_u128 chain, pairhash_u128 sum, pairhash_u128 point) {
    chain = pairhash__mul_mod(pairhash__reduce(pairhash__add64(chain, sum.lo)), point);
    return pairhash__mul_mod(pairhash__reduce(pairhash__add64(chain, sum.hi)), point);
}

/* Absorbing */

PAIRHASH_INLINE uint64_t pairhash__read64(const uint8_t *p) {
#if defined(__BYTE_ORDER__) && __BYTE_ORDER__ == __ORDER_BIG_ENDIAN__
    uint64_t x;
    memcpy(&x, p, 8);
    return __builtin_bswap64(x);
#elif defined(__BYTE_ORDER__) || defined(_MSC_VER)
    uint64_t x;
    memcpy(&x, p, 8);
    return x;
#else
    uint64_t x = 0;
    int i;
    for (i = 7; i >= 0; i--) x = x << 8 | p[i];
    return x;
#endif
}

PAIRHASH_INLINE uint64_t pairhash__read32(const uint8_t *p) {
    return (uint32_t)p[0] | (uint32_t)p[1] << 8 | (uint32_t)p[2] << 16 | (uint32_t)p[3] << 24;
}

/* One NH term. The additions must be modular, not xors: the proof needs it. */
PAIRHASH_INLINE pairhash_u128 pairhash__pair(uint64_t a, uint64_t b, const uint64_t *k) {
    return pairhash__mul(a + k[0], b + k[1]);
}

PAIRHASH_INLINE pairhash_u128 pairhash__pair_at(const uint8_t *p, const uint64_t *k) {
    return pairhash__pair(pairhash__read64(p), pairhash__read64(p + 8), k);
}

/* size is a multiple of 16 */
PAIRHASH_INLINE pairhash_u128 pairhash__sum_blocks(const uint64_t *k, const uint8_t *p, size_t size) {
    pairhash_u128 even = {0, 0}, odd = {0, 0};
    while (size >= 32) {
        even = pairhash__add(even, pairhash__pair_at(p, k));
        odd = pairhash__add(odd, pairhash__pair_at(p + 16, k + 2));
        p += 32;
        k += 4;
        size -= 32;
    }
    if (size) even = pairhash__add(even, pairhash__pair_at(p, k));
    return pairhash__add(even, odd);
}

/* More than 64 bytes as 16, with keys of its own */
PAIRHASH_NOINLINE pairhash_u128 pairhash__digest(const pairhash_table *t, const uint8_t *p, size_t size) {
    pairhash_u128 chain = {1, 0};
    size_t body;
    while (size > PAIRHASH_WORDS * 8) {
        chain = pairhash__extend(chain, pairhash__sum_blocks(t->long_words, p, PAIRHASH_WORDS * 8), t->long_point);
        p += PAIRHASH_WORDS * 8;
        size -= PAIRHASH_WORDS * 8;
    }
    /* Whole pairs, then the last 16 bytes, which may overlap them, even those of the block before. */
    body = (size - 1) / 16 * 16;
    chain = pairhash__add(chain, pairhash__sum_blocks(t->long_words, p, body));
    return pairhash__add(chain, pairhash__pair_at(p + size - 16, t->long_words + body / 8));
}

PAIRHASH_NOINLINE pairhash_u128 pairhash__sum_over_16(const pairhash_table *t, const uint64_t *k, const uint8_t *p,
                                                      size_t size) {
    pairhash_u128 sum;
    if (size > 64) {
        sum = pairhash__digest(t, p, size);
        return pairhash__pair(sum.lo, sum.hi, k);
    }
    sum = pairhash__add(pairhash__pair_at(p, k), pairhash__pair_at(p + size - 16, k + 2));
    if (size <= 32) return sum;
    return pairhash__add(sum, pairhash__add(pairhash__pair_at(p + 16, k + 4), pairhash__pair_at(p + size - 32, k + 6)));
}

PAIRHASH_INLINE const uint64_t *pairhash__take(pairhash_state *s, unsigned n) {
    const uint64_t *k;
    if (s->used > PAIRHASH_WORDS - n) {
        /* sum = acc + used * 2^64 - chain */
        pairhash_u128 sum;
        sum.lo = s->acc.lo - s->chain.lo;
        sum.hi = s->acc.hi - s->chain.hi - (s->acc.lo < s->chain.lo) + s->used;
        s->chain = s->acc = pairhash__extend(s->chain, sum, s->table->point);
        s->used = 0;
    }
    k = s->table->words + s->used;
    s->used += n;
    return k;
}

/* Streaming. Each call is a separate field: writing "ab" then "c" is not the same as "a" then "bc". */

PAIRHASH_INLINE void pairhash_start(pairhash_state *s, const pairhash_table *table, const pairhash_keys *keys) {
    s->acc.lo = s->chain.lo = 1;
    s->acc.hi = s->chain.hi = 0;
    s->used = 0;
    s->table = table;
    s->keys = keys;
}

/* An integer of up to 64 bits */
PAIRHASH_INLINE void pairhash_write_int(pairhash_state *s, uint64_t x) {
    const uint64_t *k = pairhash__take(s, 1);
    s->acc = pairhash__add(s->acc, pairhash__mul(x, k[0]));
}

/* An integer of 128 bits */
PAIRHASH_INLINE void pairhash_write_u128(pairhash_state *s, uint64_t low, uint64_t high) {
    const uint64_t *k = pairhash__take(s, 2);
    s->acc = pairhash__add(s->acc, pairhash__pair(low, high, k));
}

PAIRHASH_INLINE void pairhash_write(pairhash_state *s, const void *data, size_t size) {
    const uint8_t *p = (const uint8_t *)data;
    const uint64_t *k = pairhash__take(s, PAIRHASH_WRITE_WORDS);
    pairhash_u128 sum;
    if (size <= 16) {
        uint64_t a = 0, b = 0;
        if (size >= 8) {
            a = pairhash__read64(p);
            b = pairhash__read64(p + size - 8);
        } else if (size >= 4) {
            a = pairhash__read32(p);
            b = pairhash__read32(p + size - 4);
        } else if (size) {
            a = p[0] | (uint64_t)p[size / 2] << 8 | (uint64_t)p[size - 1] << 16;
        }
        sum = pairhash__pair(a, b, k + 1);
    } else {
        sum = pairhash__sum_over_16(s->table, k + 1, p, size);
    }
    s->acc = pairhash__add(pairhash__add(s->acc, pairhash__mul(size, k[0])), sum);
}

PAIRHASH_INLINE uint64_t pairhash_finish(const pairhash_state *s) {
    uint64_t lo = s->acc.lo, hi = s->acc.hi + s->used;
    pairhash_u128 x, y, product;
    hi ^= lo << 32 | lo >> 32;
    x = pairhash__add64(s->keys->a0, lo);
    y = pairhash__add64(s->keys->a1, hi);
    product = pairhash__mul(x.lo, y.lo);
    product.hi += x.lo * y.hi + x.hi * y.lo;
    return pairhash__add(product, s->keys->b).hi;
}

/* The hash of one string */
PAIRHASH_INLINE uint64_t pairhash(const pairhash_table *table, const pairhash_keys *keys, const void *data,
                                  size_t size) {
    pairhash_state s;
    pairhash_start(&s, table, keys);
    pairhash_write(&s, data, size);
    return pairhash_finish(&s);
}

/* Keys */

PAIRHASH_INLINE pairhash_u128 pairhash__from_random(const uint64_t *random, unsigned shift) {
    pairhash_u128 r;
    r.hi = random[0];
    r.lo = random[1];
    if (shift) {
        r.lo = r.lo >> shift | r.hi << (64 - shift);
        r.hi >>= shift;
    }
    return r;
}

static inline void pairhash_table_init(pairhash_table *t, const uint64_t random[PAIRHASH_TABLE_RANDOM]) {
    memcpy(t->words, random, sizeof t->words);
    memcpy(t->long_words, random + PAIRHASH_WORDS, sizeof t->long_words);
    t->point = pairhash__from_random(random + 2 * PAIRHASH_WORDS, 2);
    t->long_point = pairhash__from_random(random + 2 * PAIRHASH_WORDS + 2, 2);
}

static inline void pairhash_keys_init(pairhash_keys *k, const uint64_t random[PAIRHASH_KEYS_RANDOM]) {
    k->a0 = pairhash__from_random(random, 0);
    k->a1 = pairhash__from_random(random + 2, 0);
    k->b = pairhash__from_random(random + 4, 0);
}

static inline uint64_t pairhash__splitmix(uint64_t *state) {
    uint64_t z = *state += UINT64_C(0x9e3779b97f4a7c15);
    z = (z ^ z >> 30) * UINT64_C(0xbf58476d1ce4e5b9);
    z = (z ^ z >> 27) * UINT64_C(0x94d049bb133111eb);
    return z ^ z >> 31;
}

/* The same as RandomState::with_seed in Rust: repeatable, so never for input which an attacker chooses. */
static inline void pairhash_table_fixed(pairhash_table *t) {
    uint64_t random[PAIRHASH_TABLE_RANDOM], state = UINT64_C(0x243f6a8885a308d3);
    int i;
    for (i = 0; i < PAIRHASH_TABLE_RANDOM; i++) random[i] = pairhash__splitmix(&state);
    pairhash_table_init(t, random);
}

static inline void pairhash_keys_from_seed(pairhash_keys *k, uint64_t seed) {
    uint64_t random[PAIRHASH_KEYS_RANDOM];
    int i;
    for (i = 0; i < PAIRHASH_KEYS_RANDOM; i++) random[i] = pairhash__splitmix(&seed);
    pairhash_keys_init(k, random);
}

#endif
