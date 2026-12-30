/* Copyright 2026 Romain Kocupyr. SPDX-License-Identifier: Apache-2.0 */
#ifndef VERIFIED_WIRE_CRYPTO_H
#define VERIFIED_WIRE_CRYPTO_H

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

/* RFC 8439 Section 2.1 ChaCha20 quarter-round */
void vc_chacha20_quarter_round(uint32_t state[16], size_t a, size_t b, size_t c, size_t d);

/* RFC 8439 Section 2.3 ChaCha20 64-byte block function */
void vc_chacha20_block(const uint8_t key[32], uint32_t counter, const uint8_t nonce[12],
                       uint8_t out[64]);

/* Poly1305 5x26-bit limb partial carry-propagation modulo 2^130 - 5 */
void vc_poly1305_carry_limbs(uint64_t h[5]);

/* Constant-time byte slice equality (no secret-dependent branches or early exit) */
uint8_t vc_ct_eq_bytes(const uint8_t *a, const uint8_t *b, size_t n);

/* Constant-time conditional swap of two u32 values (mask in {0, 1}) */
void vc_ct_cswap_u32(uint32_t *a, uint32_t *b, uint32_t swap_bit);

/* Canonical unsigned LEB128 varint encode/decode (rejects overlong non-canonical bytes) */
size_t vc_varint_encode(uint64_t val, uint8_t out[10]);
bool vc_varint_decode_canonical(const uint8_t *buf, size_t len, uint64_t *val_out,
                                size_t *consumed_out);

#endif
