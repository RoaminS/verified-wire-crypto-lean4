module
/- Copyright 2026 Romain Kocupyr.
SPDX-License-Identifier: Apache-2.0 -/
public import Mathlib

@[expose] public section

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
