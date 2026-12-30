module
public import VerifiedWireCrypto.Model

@[expose] public section

namespace VerifiedWireCrypto

theorem carryWitness :
    ∃ h : PolyLimbs, h.eval = 2^130 ∧ (poly1305Carry h).eval = 5 := by
  exact ⟨⟨0, 0, 0, 0, 2^26⟩, by decide⟩

/-- Two shared regression vectors where a 64-bit intermediate would wrap. -/
theorem fullWidthWitness :
    poly1305Carry ⟨2^26, 2^64-1, 0, 0, 0⟩ = ⟨0, 0, 0, 4096, 0⟩ ∧
    poly1305Carry ⟨2^64-1, 2^64-1, 2^64-1, 2^64-1, 2^64-1⟩ =
      ⟨20479, 67129343, 4094, 4095, 4095⟩ := by
  decide

/-- The mathematical decoder extends beyond the machine interface. -/
theorem machineBoundary :
    varintDecodeCanonical [128,128,128,128,128,128,128,128,128,2] =
      some (2^64, []) := by
  decide

theorem comparisonWitness :
    ∃ x y u v : List UInt8, x.length = y.length ∧ u.length = v.length ∧
      x.length = u.length ∧ (ctEqTrace x y).1 = true ∧ (ctEqTrace u v).1 = false ∧
      (ctEqTrace x y).2 = (ctEqTrace u v).2 ∧
      ctCswap32 1 2 false = (1, 2) ∧ ctCswap32 1 2 true = (2, 1) := by
  exact ⟨[1, 2], [1, 2], [3, 4], [3, 5], by decide⟩

theorem parserWitness :
    ∃ x y : List UInt8, varintDecodeCanonical x = some (128, []) ∧
      varintDecodeCanonical y = some (128, []) ∧
      varintDecodeCanonical (varintEncode 128 ++ [7]) = some (128, [7]) ∧
      varintDecodeCanonical [128] = none := by
  exact ⟨[128, 1], [128, 1], by decide⟩

end VerifiedWireCrypto
