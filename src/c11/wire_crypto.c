/* Copyright 2026 Romain Kocupyr. SPDX-License-Identifier: Apache-2.0 */
#include "wire_crypto.h"

static inline uint32_t rotl32(uint32_t x, unsigned int n) {
    return (x << n) | (x >> (32U - n));
}

static inline uint32_t load_le32(const uint8_t *p) {
    return ((uint32_t)p[0]) |
           ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) |
           ((uint32_t)p[3] << 24);
}

static inline void store_le32(uint8_t *p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFU);
    p[1] = (uint8_t)((v >> 8) & 0xFFU);
    p[2] = (uint8_t)((v >> 16) & 0xFFU);
    p[3] = (uint8_t)((v >> 24) & 0xFFU);
}

void vc_chacha20_quarter_round(uint32_t s[16], size_t a, size_t b, size_t c, size_t d) {
    s[a] += s[b]; s[d] ^= s[a]; s[d] = rotl32(s[d], 16);
    s[c] += s[d]; s[b] ^= s[c]; s[b] = rotl32(s[b], 12);
    s[a] += s[b]; s[d] ^= s[a]; s[d] = rotl32(s[d], 8);
    s[c] += s[d]; s[b] ^= s[c]; s[b] = rotl32(s[b], 7);
}

void vc_chacha20_block(const uint8_t key[32], uint32_t counter, const uint8_t nonce[12],
                       uint8_t out[64]) {
    uint32_t init[16];
    init[0] = 0x61707865U;
    init[1] = 0x3320646EU;
    init[2] = 0x79622D32U;
    init[3] = 0x6B206574U;
    for (size_t i = 0; i < 8; ++i) {
        init[4 + i] = load_le32(key + 4 * i);
    }
    init[12] = counter;
    for (size_t i = 0; i < 3; ++i) {
        init[13 + i] = load_le32(nonce + 4 * i);
    }
    uint32_t x[16];
    for (size_t i = 0; i < 16; ++i) x[i] = init[i];
    for (int r = 0; r < 10; ++r) {
        vc_chacha20_quarter_round(x, 0, 4, 8, 12);
        vc_chacha20_quarter_round(x, 1, 5, 9, 13);
        vc_chacha20_quarter_round(x, 2, 6, 10, 14);
        vc_chacha20_quarter_round(x, 3, 7, 11, 15);
        vc_chacha20_quarter_round(x, 0, 5, 10, 15);
        vc_chacha20_quarter_round(x, 1, 6, 11, 12);
        vc_chacha20_quarter_round(x, 2, 7, 8, 13);
        vc_chacha20_quarter_round(x, 3, 4, 9, 14);
    }
    for (size_t i = 0; i < 16; ++i) {
        store_le32(out + 4 * i, x[i] + init[i]);
    }
}

void vc_poly1305_carry_limbs(uint64_t h[5]) {
    const uint64_t mask26 = (1ULL << 26) - 1ULL;
    /* Split before adding. A full input limb plus incoming carry may
       need 65 bits, but the low sum and next carry each fit in 40. */
    uint64_t c = 0;
    for (size_t i = 0; i < 5; ++i) {
        uint64_t low = (h[i] & mask26) + c;
        c = (h[i] >> 26) + (low >> 26);
        h[i] = low & mask26;
    }
    h[0] += c * 5ULL;
    c = h[0] >> 26; h[0] &= mask26; h[1] += c;
}

uint8_t vc_ct_eq_bytes(const uint8_t *a, const uint8_t *b, size_t n) {
    uint8_t diff = 0;
    for (size_t i = 0; i < n; ++i) {
        diff |= (uint8_t)(a[i] ^ b[i]);
    }
    /* Returns 1 iff diff == 0, without branching. */
    uint32_t d = (uint32_t)diff;
    return (uint8_t)(((d | (0U - d)) >> 31) ^ 1U);
}

void vc_ct_cswap_u32(uint32_t *a, uint32_t *b, uint32_t swap_bit) {
    uint32_t mask = 0U - (swap_bit & 1U);
    uint32_t diff = (*a ^ *b) & mask;
    *a ^= diff;
    *b ^= diff;
}

size_t vc_varint_encode(uint64_t val, uint8_t out[10]) {
    size_t i = 0;
    do {
        uint8_t b = (uint8_t)(val & 0x7FULL);
        val >>= 7;
        if (val != 0) {
            b |= 0x80U;
        }
        out[i++] = b;
    } while (val != 0);
    return i;
}

bool vc_varint_decode_canonical(const uint8_t *buf, size_t len, uint64_t *val_out,
                                size_t *consumed_out) {
    if (buf == NULL || val_out == NULL || consumed_out == NULL || len == 0) {
        return false;
    }
    uint64_t acc = 0;
    unsigned int shift = 0;
    for (size_t i = 0; i < len && i < 10; ++i) {
        uint8_t b = buf[i];
        uint64_t low = (uint64_t)(b & 0x7FU);
        /* Reject overlong non-canonical encodings (trailing 0x00 byte after continuation) */
        if (i > 0 && b == 0x00U) {
            return false;
        }
        /* Reject 10th byte overflowing 64-bit value */
        if (i == 9 && low > 1ULL) {
            return false;
        }
        acc |= (low << shift);
        if ((b & 0x80U) == 0) {
            *val_out = acc;
            *consumed_out = i + 1;
            return true;
        }
        shift += 7;
    }
    return false;
}
