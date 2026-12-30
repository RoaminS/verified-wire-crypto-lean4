/* Copyright 2026 Romain Kocupyr. SPDX-License-Identifier: Apache-2.0 */
#include "wire_crypto.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

int main(void) {
    /* 1. Official RFC 8439 Section 2.1.1 Quarter-Round Vector */
    uint32_t qr[16] = {0};
    qr[0] = 0x11111111U; qr[1] = 0x01020304U; qr[2] = 0x9b8d6f43U; qr[3] = 0x01234567U;
    vc_chacha20_quarter_round(qr, 0, 1, 2, 3);
    assert(qr[0] == 0xea2a92f4U && qr[1] == 0xcb1cf8ceU &&
           qr[2] == 0x4581472eU && qr[3] == 0x5881c4bbU);

    /* 2. Official RFC 8439 Section 2.3.2 ChaCha20 Block Vector */
    uint8_t key[32];
    for (uint8_t i = 0; i < 32; ++i) key[i] = i;
    const uint8_t nonce[12] = {0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x4a, 0x00, 0x00, 0x00, 0x00};
    uint8_t block[64];
    vc_chacha20_block(key, 1U, nonce, block);
    const uint8_t exp_head[8] = {0x10, 0xf1, 0xe7, 0xe4, 0xd1, 0x3b, 0x59, 0x15};
    const uint8_t exp_tail[4] = {0xa2, 0x50, 0x3c, 0x4e};
    assert(memcmp(block, exp_head, 8) == 0);
    assert(memcmp(block + 60, exp_tail, 4) == 0);

    /* 3. Poly1305 limb carry preserves exact value mod 2^130 - 5 */
    uint64_t h[5] = {(1ULL << 26) + 7ULL, (1ULL << 26) - 1ULL, 0ULL, 0ULL, (1ULL << 26) + 1ULL};
    vc_poly1305_carry_limbs(h);
    assert(h[0] == 12ULL && h[1] == 0ULL && h[2] == 1ULL && h[3] == 0ULL && h[4] == 1ULL);

    /* 4. Constant-time eq & cswap */
    const uint8_t s1[4] = {1, 2, 3, 4};
    const uint8_t s2[4] = {1, 2, 3, 4};
    const uint8_t s3[4] = {1, 2, 3, 5};
    assert(vc_ct_eq_bytes(s1, s2, 4) == 1);
    assert(vc_ct_eq_bytes(s1, s3, 4) == 0);
    uint32_t x = 0xCAFEBABEU, y = 0xDEADBEEFU;
    vc_ct_cswap_u32(&x, &y, 0);
    assert(x == 0xCAFEBABEU && y == 0xDEADBEEFU);
    vc_ct_cswap_u32(&x, &y, 1);
    assert(x == 0xDEADBEEFU && y == 0xCAFEBABEU);

    /* 5. Canonical varint round-trip & non-canonical rejection */
    const uint64_t vals[] = {0, 1, 127, 128, 16383, 16384, 0xFFFFFFFFULL, UINT64_MAX};
    for (size_t k = 0; k < sizeof(vals) / sizeof(vals[0]); ++k) {
        uint8_t enc[10];
        size_t n = vc_varint_encode(vals[k], enc);
        uint64_t dec = 0;
        size_t used = 0;
        assert(vc_varint_decode_canonical(enc, n, &dec, &used));
        assert(dec == vals[k] && used == n);
    }
    const uint8_t overlong[2] = {0x80, 0x00};
    uint64_t bad = 0;
    size_t used = 0;
    assert(!vc_varint_decode_canonical(overlong, 2, &bad, &used));

    printf("VC03_C11_DRIVER_PASS\n");
    return 0;
}
