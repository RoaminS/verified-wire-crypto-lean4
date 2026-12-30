module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import Mathlib

@[expose] public section

/-!
# VC03 — End-to-End Formally Verified C11 + Rust Cryptographic & Binary Wire Stack (ChaCha20 RFC 8439, Poly1305, Constant-Time Non-Interference, Canonical Varint) + BugInjection Disproofs

Canonical sealed Challenge interface (Palomar P1-P3 & O9 compliant).
All definitions below mirror `VerifiedWireCrypto/Model.lean` verbatim.
-/

namespace VerifiedWireCrypto

/-- 32-bit left rotation on `BitVec 32`. -/
def rotl32 (x : BitVec 32) (n : Nat) : BitVec 32 :=
  BitVec.rotateLeft x n

/-- RFC 8439 Section 2.1 ChaCha20 quarter-round on 4 words. -/
def quarterRound4 (a b c d : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a1 := a + b
  let d1 := rotl32 (d ^^^ a1) 16
  let c1 := c + d1
  let b1 := rotl32 (b ^^^ c1) 12
  let a2 := a1 + b1
  let d2 := rotl32 (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := rotl32 (b1 ^^^ c2) 7
  (a2, b2, c2, d2)

/-- Mutant 4: quarter-round with rotation typo (15 instead of 16). -/
def buggyQuarterRound4 (a b c d : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let a1 := a + b
  let d1 := rotl32 (d ^^^ a1) 15
  let c1 := c + d1
  let b1 := rotl32 (b ^^^ c1) 12
  let a2 := a1 + b1
  let d2 := rotl32 (d1 ^^^ a2) 8
  let c2 := c1 + d2
  let b2 := rotl32 (b1 ^^^ c2) 7
  (a2, b2, c2, d2)

/-- Poly1305 prime modulus $p = 2^{130} - 5$. -/
def poly1305Mod : Nat := 2 ^ 130 - 5

/-- Five radix-$2^{26}$ limbs representing a Poly1305 field element. -/
structure PolyLimbs where
  l0 : Nat
  l1 : Nat
  l2 : Nat
  l3 : Nat
  l4 : Nat
  deriving DecidableEq, Repr

def PolyLimbs.eval (h : PolyLimbs) : Nat :=
  h.l0 + h.l1 * 2 ^ 26 + h.l2 * 2 ^ 52 + h.l3 * 2 ^ 78 + h.l4 * 2 ^ 104

/-- Exact carry-propagation pass matching `vc_poly1305_carry_limbs` (modulo $2^{130}-5$). -/
def poly1305Carry (h : PolyLimbs) : PolyLimbs :=
  let b26 := 2 ^ 26
  let c0 := h.l0 / b26; let r0 := h.l0 % b26
  let s1 := h.l1 + c0
  let c1 := s1 / b26; let r1 := s1 % b26
  let s2 := h.l2 + c1
  let c2 := s2 / b26; let r2 := s2 % b26
  let s3 := h.l3 + c2
  let c3 := s3 / b26; let r3 := s3 % b26
  let s4 := h.l4 + c3
  let c4 := s4 / b26; let r4 := s4 % b26
  let t0 := r0 + c4 * 5
  let c5 := t0 / b26; let f0 := t0 % b26
  { l0 := f0, l1 := r1 + c5, l2 := r2, l3 := r3, l4 := r4 }

/-- Mutant 3: drops the `* 5` fold on `c4`. -/
def buggyPoly1305Carry (h : PolyLimbs) : PolyLimbs :=
  let b26 := 2 ^ 26
  let c0 := h.l0 / b26; let r0 := h.l0 % b26
  let s1 := h.l1 + c0
  let c1 := s1 / b26; let r1 := s1 % b26
  let s2 := h.l2 + c1
  let c2 := s2 / b26; let r2 := s2 % b26
  let s3 := h.l3 + c2
  let c3 := s3 / b26; let r3 := s3 % b26
  let s4 := h.l4 + c3
  let c4 := s4 / b26; let r4 := s4 % b26
  let t0 := r0 + c4
  let c5 := t0 / b26; let f0 := t0 % b26
  { l0 := f0, l1 := r1 + c5, l2 := r2, l3 := r3, l4 := r4 }

/-- Leakage observation event for constant-time non-interference model. -/
inductive LeakEvent where
  | loopStep : Nat → LeakEvent
  | done : LeakEvent
  deriving DecidableEq, Repr

/-- Constant-time byte comparison returning `(equal?, leakage_trace)`. -/
def ctEqAux : Nat → List UInt8 → List UInt8 → UInt8 → List LeakEvent → Bool × List LeakEvent
  | idx, a :: as, b :: bs, acc, tr =>
    ctEqAux (idx + 1) as bs (acc ||| (a ^^^ b)) (tr ++ [LeakEvent.loopStep idx])
  | _, [], [], acc, tr => (acc == 0, tr ++ [LeakEvent.done])
  | _, _, _, _, tr => (false, tr ++ [LeakEvent.done])

def ctEqTrace (xs ys : List UInt8) : Bool × List LeakEvent :=
  ctEqAux 0 xs ys 0 []

/-- Mutant 1: Early-exit comparison whose leakage trace depends on secret bytes. -/
def leakyEqAux : Nat → List UInt8 → List UInt8 → List LeakEvent → Bool × List LeakEvent
  | idx, a :: as, b :: bs, tr =>
    if a != b then (false, tr ++ [LeakEvent.loopStep idx, LeakEvent.done])
    else leakyEqAux (idx + 1) as bs (tr ++ [LeakEvent.loopStep idx])
  | _, [], [], tr => (true, tr ++ [LeakEvent.done])
  | _, _, _, tr => (false, tr ++ [LeakEvent.done])

def leakyEqTrace (xs ys : List UInt8) : Bool × List LeakEvent :=
  leakyEqAux 0 xs ys []

/-- Branchless constant-time conditional swap on `BitVec 32`. -/
def ctCswap32 (a b : BitVec 32) (swap : Bool) : BitVec 32 × BitVec 32 :=
  let mask : BitVec 32 := if swap then BitVec.allOnes 32 else 0
  let diff := (a ^^^ b) &&& mask
  (a ^^^ diff, b ^^^ diff)

/-- Canonical unsigned LEB128 varint encoding (pure structural recursion with fuel). -/
def varintEncodeFuel : Nat → Nat → List UInt8
  | 0, _ => []
  | fuel + 1, n =>
    let low : UInt8 := UInt8.ofNat (n % 128)
    let rest := n / 128
    if rest == 0 then [low]
    else (low ||| 0x80) :: varintEncodeFuel fuel rest

def varintEncode (n : Nat) : List UInt8 :=
  varintEncodeFuel (n + 1) n

/-- Canonical LEB128 varint decoder rejecting overlong trailing `0x00` bytes. -/
def varintDecodeAux (first : Bool) (shift : Nat) (acc : Nat) :
    List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: rest =>
    if !first && b == 0 then none
    else
      let low : Nat := (b &&& 0x7F).toNat
      let acc' := acc + low * (2 ^ shift)
      if (b &&& 0x80) == 0 then some (acc', rest)
      else varintDecodeAux false (shift + 7) acc' rest

def varintDecodeCanonical (bs : List UInt8) : Option (Nat × List UInt8) :=
  varintDecodeAux true 0 0 bs

/-- Mutant 2: Non-canonical decoder that fails to reject overlong `0x80 0x00`. -/
def buggyVarintDecodeAux (shift : Nat) (acc : Nat) : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: rest =>
    let low : Nat := (b &&& 0x7F).toNat
    let acc' := acc + low * (2 ^ shift)
    if (b &&& 0x80) == 0 then some (acc', rest)
    else buggyVarintDecodeAux (shift + 7) acc' rest

def buggyVarintDecode (bs : List UInt8) : Option (Nat × List UInt8) :=
  buggyVarintDecodeAux 0 0 bs

end VerifiedWireCrypto

namespace VerifiedWireCrypto

/-- Theorem 1: RFC 8439 Section 2.1.1 ChaCha20 quarter-round vector matches bit-for-bit. -/
theorem chacha20_rfc8439_qr_exact :
    quarterRound4 0x11111111#32 0x01020304#32 0x9b8d6f43#32 0x01234567#32 =
    (0xea2a92f4#32, 0xcb1cf8ce#32, 0x4581472e#32, 0x5881c4bb#32) := by
  sorry

/-- Theorem 2: Poly1305 5x26-bit limb carry propagation preserves exact value modulo $2^{130}-5$. -/
theorem poly1305_limb_carry_mod_p (h : PolyLimbs) :
    (poly1305Carry h).eval % poly1305Mod = h.eval % poly1305Mod := by
  sorry

/-- Theorem 3: Constant-time non-interference & functional correctness:
(a) `ctEqTrace` agrees with exact list equality when lengths match,
(b) its leakage trace depends ONLY on public length (identical for any same-length secret inputs),
(c) `ctCswap32` swaps iff `swap = true`. -/
theorem ct_eq_and_cswap_noninterference (xs ys xs' ys' : List UInt8)
    (hlen1 : xs.length = ys.length) (hlen2 : xs'.length = ys'.length)
    (hlen : xs.length = xs'.length) (a b : BitVec 32) (sw : Bool) :
    (ctEqTrace xs ys).1 = decide (xs = ys) ∧
    (ctEqTrace xs ys).2 = (ctEqTrace xs' ys').2 ∧
    ctCswap32 a b sw = (if sw then (b, a) else (a, b)) := by
  sorry

/-- Theorem 4: Canonical LEB128 varint round-trip & injectivity (no malleability):
`varintDecodeCanonical (varintEncode n ++ tail) = some (n, tail)` and any two canonical
byte strings decoding to the same value with empty remainder are identical. -/
theorem varint_canonical_roundtrip_and_unique (n : Nat) (tail : List UInt8) :
    varintDecodeCanonical (varintEncode n ++ tail) = some (n, tail) ∧
    ∀ bs1 bs2 : List UInt8,
      varintDecodeCanonical bs1 = some (n, []) →
      varintDecodeCanonical bs2 = some (n, []) →
      bs1 = bs2 := by
  sorry

/-- Theorem 5 (BugInjection Disproofs): All 4 planted CVE/timing/malleability/crypto mutants
provably violate their respective security/correctness theorems. -/
theorem bug_injection_all_four_disproved :
    (leakyEqTrace [1, 2, 3, 4] [9, 2, 3, 4]).2 ≠ (leakyEqTrace [1, 2, 3, 4] [1, 2, 3, 9]).2 ∧
    buggyVarintDecode [0x80, 0x00] = some (0, []) ∧
    (buggyPoly1305Carry { l0 := 0, l1 := 0, l2 := 0, l3 := 0, l4 := 2 ^ 26 }).eval % poly1305Mod ≠
      (PolyLimbs.mk 0 0 0 0 (2 ^ 26)).eval % poly1305Mod ∧
    buggyQuarterRound4 0x11111111#32 0x01020304#32 0x9b8d6f43#32 0x01234567#32 ≠
      (0xea2a92f4#32, 0xcb1cf8ce#32, 0x4581472e#32, 0x5881c4bb#32) := by
  sorry

end VerifiedWireCrypto
