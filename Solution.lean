module
public import VerifiedWireCrypto

@[expose] public section

namespace VerifiedWireCrypto

theorem chacha20_rfc8439_qr_exact :
    quarterRound4 0x11111111#32 0x01020304#32 0x9b8d6f43#32 0x01234567#32 =
    (0xea2a92f4#32, 0xcb1cf8ce#32, 0x4581472e#32, 0x5881c4bb#32) := by
  exact quarterVector

theorem poly1305_limb_carry_mod_p (h : PolyLimbs) :
    (poly1305Carry h).eval % poly1305Mod = h.eval % poly1305Mod := by
  exact carryCorrect h

theorem ct_eq_and_cswap_noninterference (xs ys xs' ys' : List UInt8)
    (hlen1 : xs.length = ys.length) (hlen2 : xs'.length = ys'.length)
    (hlen : xs.length = xs'.length) (a b : BitVec 32) (sw : Bool) :
    (ctEqTrace xs ys).1 = decide (xs = ys) ∧
    (ctEqTrace xs ys).2 = (ctEqTrace xs' ys').2 ∧
    ctCswap32 a b sw = (if sw then (b, a) else (a, b)) := by
  exact compareCorrect xs ys xs' ys' hlen1 hlen2 hlen a b sw

theorem varint_canonical_roundtrip_and_unique (n : Nat) (tail : List UInt8) :
    varintDecodeCanonical (varintEncode n ++ tail) = some (n, tail) ∧
    ∀ bs1 bs2 : List UInt8,
      varintDecodeCanonical bs1 = some (n, []) →
      varintDecodeCanonical bs2 = some (n, []) →
      bs1 = bs2 := by
  exact wireCorrect n tail

theorem bug_injection_all_four_disproved :
    (leakyEqTrace [1, 2, 3, 4] [9, 2, 3, 4]).2 ≠ (leakyEqTrace [1, 2, 3, 4] [1, 2, 3, 9]).2 ∧
    buggyVarintDecode [0x80, 0x00] = some (0, []) ∧
    (buggyPoly1305Carry { l0 := 0, l1 := 0, l2 := 0, l3 := 0, l4 := 2 ^ 26 }).eval % poly1305Mod ≠
      (PolyLimbs.mk 0 0 0 0 (2 ^ 26)).eval % poly1305Mod ∧
    buggyQuarterRound4 0x11111111#32 0x01020304#32 0x9b8d6f43#32 0x01234567#32 ≠
      (0xea2a92f4#32, 0xcb1cf8ce#32, 0x4581472e#32, 0x5881c4bb#32) := by
  exact fourFailures

end VerifiedWireCrypto
