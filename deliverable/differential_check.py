"""Replay the same integer records through two compiled drivers. Python 3.10+."""
import random
import struct
import subprocess as sp
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
C = ROOT / "src/c11"
RS = ROOT / "src/rust/wire_crypto.rs"
U32 = (1 << 32) - 1
MAX = (1 << 64) - 1
B = 1 << 26
RFC_Q = [0x11111111, 0x01020304, 0x9b8d6f43, 0x01234567]
RFC_BLOCK = bytes.fromhex(
    "10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4e"
    "d2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e")


def quarter(a, b, c, d):
    for k in (16, 12, 8, 7):
        a = (a+b) & U32
        d ^= a
        d = ((d << k) & U32) | (d >> (32-k))
        a, b, c, d = c, d, a, b
    return [a, b, c, d]


def block(key, count, nonce):
    init = struct.unpack("<16I", b"expand 32-byte k" + key + struct.pack("<I", count) + nonce)
    x = list(init)
    for _ in range(10):
        for stride in (0, 1):
            for i in range(4):
                ix = [4*j + (i+j*stride) % 4 for j in range(4)]
                for pos, word in zip(ix, quarter(*(x[k] for k in ix))):
                    x[pos] = word
    return struct.pack("<16I", *((a+b) & U32 for a, b in zip(init, x)))


def limbs(h):
    value = sum(v * B**i for i, v in enumerate(h))
    high, low = divmod(value, B**5)
    result = [(low // B**i) % B for i in range(5)]
    extra, result[0] = divmod(result[0] + 5*high, B)
    result[1] += extra
    assert (value-sum(v * B**i for i, v in enumerate(result))) == high*(B**5-5)
    return result


def encode(n):
    k = max(1, (n.bit_length()+6)//7)
    return bytes(((n >> (7*i)) & 127) + 128*(i+1 < k) for i in range(k))


def parse(buf):
    for i, b in enumerate(buf):
        if b < 128:
            v = sum((x & 127) << (7*j) for j, x in enumerate(buf[:i+1]))
            if v <= MAX and encode(v) == buf[:i+1]:
                return (1, v, i+1)
            break
    return (0, 0, 0)


def vectors():
    r = random.Random(8439)
    edges = [0, MAX] + [2**k+d for k in range(7, 64, 7) for d in (-1, 0, 1)]
    bad = [b"", b"\x80\0", b"\x81", b"\xff"*9+b"\x02", b"\x80"*10+b"\x01",
           b"\x80"*9+b"\x02"]
    for i in range(1024):
        q = [r.getrandbits(32) for _ in range(4)]
        key, ctr, nonce = r.randbytes(32), r.getrandbits(32), r.randbytes(12)
        h = [r.getrandbits(64) for _ in range(5)]
        if i == 0:
            q = RFC_Q
            key, ctr, nonce = bytes(range(32)), 1, bytes.fromhex("000000090000004a00000000")
            assert quarter(*q) == [0xea2a92f4, 0xcb1cf8ce, 0x4581472e, 0x5881c4bb]
            assert block(key, ctr, nonce) == RFC_BLOCK
            h = [0, 0, 0, 0, B]
        elif i == 1:
            h = [B, MAX, 0, 0, 0]
        elif i == 2:
            h = [MAX]*5
        a, b, flag = q[0], q[1], i % 2
        x = r.randbytes(i % 65)
        y = bytearray(x)
        if x and i % 3:
            y[0 if i % 3 == 1 else -1] ^= 1
        if i in (6, 7):
            x = bytes([1, 2, 3, 4])
            y = bytes([9, 2, 3, 4] if i == 6 else [1, 2, 3, 9])
        n = edges[i] if i < len(edges) else r.getrandbits(64)
        enc = encode(n)
        packet = enc + r.randbytes(i % 5)
        probe = bad[i] if i < len(bad) else r.randbytes(i % 13)
        yield ([*q, *key, ctr, *nonce, *h, flag, len(x), *x, *y, n,
                len(packet), *packet, len(probe), *probe],
               [*quarter(*q), *block(key, ctr, nonce), *limbs(h), int(x == y),
                *( (b, a) if flag else (a, b) ), len(enc), *enc, 1, n, len(enc), *parse(probe)])


C_MAIN = r"""
#include "wire_crypto.h"
#include <assert.h>
#include <stdio.h>
static uint64_t get(void) {
    uint64_t x;
    assert(fread(&x, sizeof x, 1, stdin) == 1);
    return x;
}
static void put(uint64_t x) { assert(fwrite(&x, sizeof x, 1, stdout) == 1); }
static void read_bytes(uint8_t *p, size_t n) {
    for (size_t i=0; i<n; i++) p[i] = get();
}
int main(void) {
    for (uint64_t left=get(); left; --left) {
        uint32_t q[16] = {0};
        for (int i=0; i<4; i++) q[i]=get();
        uint32_t a=q[0], b=q[1];
        vc_chacha20_quarter_round(q,0,1,2,3);
        for (int i=0; i<4; i++) put(q[i]);
        uint8_t key[32], nonce[12], out[64], x[64], y[64];
        read_bytes(key,32);
        uint32_t ctr=get();
        read_bytes(nonce,12);
        vc_chacha20_block(key,ctr,nonce,out);
        for (int i=0; i<64; i++) put(out[i]);
        uint64_t h[5];
        for (int i=0; i<5; i++) h[i]=get();
        vc_poly1305_carry_limbs(h);
        for (int i=0; i<5; i++) put(h[i]);
        uint32_t sw=get();
        size_t n=get();
        assert(n<=64);
        read_bytes(x,n); read_bytes(y,n);
        put(vc_ct_eq_bytes(x,y,n));
        vc_ct_cswap_u32(&a,&b,sw);
        put(a); put(b);
        n=vc_varint_encode(get(),out);
        put(n);
        for (size_t i=0; i<n; i++) put(out[i]);
        for (int i=0; i<2; i++) {
            n=get(); assert(n<=64); read_bytes(x,n);
            uint64_t v=0;
            size_t used=0;
            put(vc_varint_decode_canonical(x,n,&v,&used));
            put(v); put(used);
        }
    }
    assert(getchar()==EOF);
}
"""

R_MAIN = r"""
use std::io::{Read, Write};
use wire::*;
fn main() {
    let mut raw = Vec::new();
    std::io::stdin().read_to_end(&mut raw).unwrap();
    let mut words = raw.chunks_exact(8);
    let mut get = || u64::from_ne_bytes(words.next().unwrap().try_into().unwrap());
    let mut output = Vec::new();
    let mut put = |x: u64| output.extend_from_slice(&x.to_ne_bytes());
    for _ in 0..get() {
        let mut q = [0;16];
        for x in &mut q[..4] { *x = get() as u32; }
        let (mut a,mut b) = (q[0],q[1]);
        quarter_round(&mut q,0,1,2,3);
        for x in &q[..4] { put(*x as u64); }
        let key = std::array::from_fn(|_| get() as u8);
        let ctr = get() as u32;
        let nonce = std::array::from_fn(|_| get() as u8);
        for x in chacha20_block(&key,ctr,&nonce) { put(x as u64); }
        let mut h = std::array::from_fn(|_| get());
        poly1305_carry_limbs(&mut h);
        for x in h { put(x); }
        let sw = get() as u32;
        let n = get();
        let x: Vec<_> = (0..n).map(|_| get() as u8).collect();
        let y: Vec<_> = (0..n).map(|_| get() as u8).collect();
        put(ct_eq_bytes(&x,&y) as u64);
        ct_cswap_u32(&mut a,&mut b,sw);
        put(a as u64); put(b as u64);
        let mut out = [0;10];
        let k = encode_into(get(),&mut out);
        put(k as u64);
        for x in &out[..k] { put(*x as u64); }
        for _ in 0..2 {
            let buf: Vec<_> = (0..get()).map(|_| get() as u8).collect();
            let d = varint_decode_canonical(&buf);
            put(d.is_some() as u64);
            let (v, used) = d.unwrap_or_default();
            put(v); put(used as u64);
        }
    }
    assert!(words.next().is_none());
    std::io::stdout().write_all(&output).unwrap();
}
"""


def pack(values):
    return struct.pack(f"={len(values)}Q", *values)


def main(td):
    c, rs = td/"probe.c", td/"probe.rs"
    c.write_text(C_MAIN)
    rs.write_text(R_MAIN)
    clang = ["clang", "-std=c11", "-Wall", "-Wextra", "-Werror",
             "-fsanitize=undefined,address", "-fno-sanitize-recover=all",
             "-fno-omit-frame-pointer"]
    rust = ["rustc", "--edition=2021", "-Dwarnings", "-O"]
    sp.run([*clang, "-I", C, C/"wire_crypto.c", c, "-o", td/"c11"], check=True)
    lib = td/"libwire.rlib"
    sp.run([*rust, "--cfg", "wire_core", "--crate-type=rlib", "--crate-name=wire",
            RS, "-o", lib], check=True)
    sp.run([*rust, rs, "--extern", f"wire={lib}", "-o", td/"rust"], check=True)
    rows = list(vectors())
    data = pack([len(rows)]) + b"".join(pack(row) for row, _ in rows)
    results = []
    for name in ("c11", "rust"):
        p = sp.run([td/name], input=data, capture_output=True, check=True)
        assert not p.stderr, p.stderr
        results.append(p.stdout)
    offset = passed = 0
    for i, (_, expected) in enumerate(rows):
        target = pack(expected)
        end = offset + len(target)
        assert results[0][offset:end] == results[1][offset:end] == target, f"row {i}"
        offset = end
        passed += 1
    assert len(results[0]) == len(results[1]) == offset and passed == 1024
    markers = ["TIMING_LEAK_DETECTED", "NONCANONICAL_MALLEABILITY_ACCEPTED",
               "POLY1305_MOD_REDUCTION_CORRUPT", "CHACHA20_VECTOR_MISMATCH"]
    mutants = sorted((ROOT/"src/mutants").glob("*.c"))
    assert len(mutants) == len(markers) == 4
    caught = 0
    for source, msg in zip(mutants, markers):
        sp.run([*clang, source, "-o", td/"mutant"], check=True)
        p = sp.run([td/"mutant"], capture_output=True, text=True)
        assert (p.returncode, p.stdout, p.stderr) == (2, "", msg+"\n"), (source.name, p)
        caught += 1
    assert caught == 4
    print(f"PASS seed=8439 vectors={passed} C11/ASan/UBSan Rust/no_std Python mutants={caught}/4")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions required")
    with tempfile.TemporaryDirectory() as temp:
        main(Path(temp))
