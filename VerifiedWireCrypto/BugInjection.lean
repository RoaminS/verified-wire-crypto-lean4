module
public import VerifiedWireCrypto.Model

@[expose] public section

namespace VerifiedWireCrypto

theorem earlyExit :
    (leakyEqTrace [1, 2, 3, 4] [9, 2, 3, 4]).2 ≠ (leakyEqTrace [1, 2, 3, 4] [1, 2, 3, 9]).2 := by
  decide

theorem overlong : buggyVarintDecode [0x80, 0x00] = some (0, []) ∧
    buggyVarintDecode [0] = some (0, []) ∧
    ([0x80, 0] : List UInt8) ≠ [0] ∧ varintDecodeCanonical [0x80, 0] = none := by
  decide

theorem mutantNotUnique :
    ¬ (∀ xs ys : List UInt8, buggyVarintDecode xs = some (0, []) →
      buggyVarintDecode ys = some (0, []) → xs = ys) := by
  intro unique
  exact overlong.2.2.1 (unique _ _ overlong.1 overlong.2.1)

theorem lostFactor :
    (buggyPoly1305Carry ⟨0, 0, 0, 0, 2 ^ 26⟩).eval % poly1305Mod ≠
      (PolyLimbs.mk 0 0 0 0 (2 ^ 26)).eval % poly1305Mod := by
  decide

theorem wrongRotation :
    buggyQuarterRound4 0x11111111#32 0x01020304#32 0x9b8d6f43#32 0x01234567#32 ≠
      (0xea2a92f4#32, 0xcb1cf8ce#32, 0x4581472e#32, 0x5881c4bb#32) := by
  decide

theorem fourFailures :
    (leakyEqTrace [1, 2, 3, 4] [9, 2, 3, 4]).2 ≠ (leakyEqTrace [1, 2, 3, 4] [1, 2, 3, 9]).2 ∧
    buggyVarintDecode [0x80, 0x00] = some (0, []) ∧
    (buggyPoly1305Carry { l0 := 0, l1 := 0, l2 := 0, l3 := 0, l4 := 2 ^ 26 }).eval % poly1305Mod ≠
      (PolyLimbs.mk 0 0 0 0 (2 ^ 26)).eval % poly1305Mod ∧
    buggyQuarterRound4 0x11111111#32 0x01020304#32 0x9b8d6f43#32 0x01234567#32 ≠
      (0xea2a92f4#32, 0xcb1cf8ce#32, 0x4581472e#32, 0x5881c4bb#32) := by
  exact ⟨earlyExit, overlong.1, lostFactor, wrongRotation⟩

end VerifiedWireCrypto
