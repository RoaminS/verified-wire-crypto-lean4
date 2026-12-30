// Copyright 2026 Romain Kocupyr. SPDX-License-Identifier: Apache-2.0
#![cfg_attr(wire_core, no_std)]
//! Wire primitives with an optional standalone test driver.

pub fn poly1305_carry_limbs(h: &mut [u64; 5]) {
    const MASK: u128 = (1 << 26) - 1;
    let mut carry = 0u128;
    for limb in h.iter_mut() {
        let sum = u128::from(*limb) + carry;
        *limb = (sum & MASK) as u64;
        carry = sum >> 26;
    }
    let folded = u128::from(h[0]) + 5 * carry;
    h[0] = (folded & MASK) as u64;
    h[1] += (folded >> 26) as u64;
}

pub fn quarter_round(s: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize) {
    s[a] = s[a].wrapping_add(s[b]); s[d] ^= s[a]; s[d] = s[d].rotate_left(16);
    s[c] = s[c].wrapping_add(s[d]); s[b] ^= s[c]; s[b] = s[b].rotate_left(12);
    s[a] = s[a].wrapping_add(s[b]); s[d] ^= s[a]; s[d] = s[d].rotate_left(8);
    s[c] = s[c].wrapping_add(s[d]); s[b] ^= s[c]; s[b] = s[b].rotate_left(7);
}

pub fn chacha20_block(key: &[u8; 32], counter: u32, nonce: &[u8; 12]) -> [u8; 64] {
    let mut init = [0u32; 16];
    init[0] = 0x61707865; init[1] = 0x3320646e; init[2] = 0x79622d32; init[3] = 0x6b206574;
    for i in 0..8 {
        init[4 + i] = u32::from_le_bytes(key[4 * i..4 * i + 4].try_into().unwrap());
    }
    init[12] = counter;
    for i in 0..3 {
        init[13 + i] = u32::from_le_bytes(nonce[4 * i..4 * i + 4].try_into().unwrap());
    }
    let mut x = init;
    for _ in 0..10 {
        quarter_round(&mut x, 0, 4, 8, 12);
        quarter_round(&mut x, 1, 5, 9, 13);
        quarter_round(&mut x, 2, 6, 10, 14);
        quarter_round(&mut x, 3, 7, 11, 15);
        quarter_round(&mut x, 0, 5, 10, 15);
        quarter_round(&mut x, 1, 6, 11, 12);
        quarter_round(&mut x, 2, 7, 8, 13);
        quarter_round(&mut x, 3, 4, 9, 14);
    }
    let mut out = [0u8; 64];
    for i in 0..16 {
        out[4 * i..4 * i + 4].copy_from_slice(&x[i].wrapping_add(init[i]).to_le_bytes());
    }
    out
}

pub fn ct_eq_bytes(a: &[u8], b: &[u8]) -> u8 {
    if a.len() != b.len() { return 0; }
    let mut diff = 0u8;
    for i in 0..a.len() { diff |= a[i] ^ b[i]; }
    let d = diff as u32;
    (((d | d.wrapping_neg()) >> 31) ^ 1) as u8
}

pub fn ct_cswap_u32(a: &mut u32, b: &mut u32, swap_bit: u32) {
    let mask = 0u32.wrapping_sub(swap_bit & 1);
    let diff = (*a ^ *b) & mask;
    *a ^= diff;
    *b ^= diff;
}

pub fn encode_into(mut val: u64, out: &mut [u8; 10]) -> usize {
    let mut used = 0;
    loop {
        let mut b = (val & 0x7F) as u8;
        val >>= 7;
        if val != 0 { b |= 0x80; }
        out[used] = b;
        used += 1;
        if val == 0 { break; }
    }
    used
}

#[cfg(not(wire_core))]
pub fn varint_encode(val: u64) -> Vec<u8> {
    let mut out = [0; 10];
    let len = encode_into(val, &mut out);
    out[..len].to_vec()
}

pub fn varint_decode_canonical(buf: &[u8]) -> Option<(u64, usize)> {
    let mut acc = 0u64;
    let mut shift = 0u32;
    for (i, &b) in buf.iter().take(10).enumerate() {
        let low = (b & 0x7F) as u64;
        if i > 0 && b == 0x00 { return None; }
        if i == 9 && low > 1 { return None; }
        acc |= low << shift;
        if (b & 0x80) == 0 { return Some((acc, i + 1)); }
        shift += 7;
    }
    None
}

#[cfg(not(wire_core))]
fn main() {
    let mut key = [0u8; 32];
    for i in 0..32 { key[i] = i as u8; }
    let nonce = [0x00, 0x00, 0x00, 0x09, 0x00, 0x00, 0x00, 0x4a, 0x00, 0x00, 0x00, 0x00];
    let blk = chacha20_block(&key, 1, &nonce);
    assert_eq!(&blk[0..8], &[0x10, 0xf1, 0xe7, 0xe4, 0xd1, 0x3b, 0x59, 0x15]);
    assert_eq!(&blk[60..64], &[0xa2, 0x50, 0x3c, 0x4e]);
    assert_eq!(ct_eq_bytes(&[1, 2, 3], &[1, 2, 3]), 1);
    assert_eq!(ct_eq_bytes(&[1, 2, 3], &[1, 9, 3]), 0);
    assert_eq!(varint_decode_canonical(&[0x80, 0x00]), None);
    for &v in &[0u64, 1, 127, 128, 16384, u64::MAX] {
        let enc = varint_encode(v);
        assert_eq!(varint_decode_canonical(&enc), Some((v, enc.len())));
    }
    println!("VC03_RUST_DRIVER_PASS");
}
