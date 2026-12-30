module
public import VerifiedWireCrypto.Semantics

@[expose] public section

namespace VerifiedWireCrypto

theorem canonicalPrefix (bs : List UInt8) (v : Nat) (tail : List UInt8)
    (ok : varintDecodeCanonical bs = some (v, tail)) :
    bs = varintEncode v ++ tail := by
  obtain ⟨n, _, hv, enc⟩ := writtenRead bs true 0 0 v tail ok
  have eq : v = n := by simpa using hv
  rw [eq]
  exact enc (n+1) (Nat.lt_succ_self _)

theorem quarterVector :
    quarterRound4 0x11111111#32 0x01020304#32 0x9b8d6f43#32 0x01234567#32 =
    (0xea2a92f4#32, 0xcb1cf8ce#32, 0x4581472e#32, 0x5881c4bb#32) := by
  decide

theorem carryCorrect (h : PolyLimbs) :
    (poly1305Carry h).eval % poly1305Mod = h.eval % poly1305Mod := by
  obtain ⟨c, hc⟩ := carryExact h
  rw [← hc, Nat.add_mul_mod_self_right]

theorem compareCorrect (xs ys xs' ys' : List UInt8)
    (hlen1 : xs.length = ys.length) (hlen2 : xs'.length = ys'.length)
    (hlen : xs.length = xs'.length) (a b : BitVec 32) (sw : Bool) :
    (ctEqTrace xs ys).1 = decide (xs = ys) ∧
    (ctEqTrace xs ys).2 = (ctEqTrace xs' ys').2 ∧
    ctCswap32 a b sw = (if sw then (b, a) else (a, b)) := by
  refine ⟨?_, ?_, swapRun a b sw⟩
  · apply Bool.eq_iff_iff.mpr
    rw [ctEqTrace, eqRun xs ys 0 0 [] hlen1, decide_eq_true_iff]
    simp
  · unfold ctEqTrace
    rw [traceRun xs ys _ _ _ hlen1, traceRun xs' ys' _ _ _ hlen2, hlen]

theorem wireCorrect (n : Nat) (tail : List UInt8) :
    varintDecodeCanonical (varintEncode n ++ tail) = some (n, tail) ∧
    ∀ bs1 bs2 : List UInt8,
      varintDecodeCanonical bs1 = some (n, []) →
      varintDecodeCanonical bs2 = some (n, []) →
      bs1 = bs2 := by
  constructor
  · simpa [varintDecodeCanonical, varintEncode] using
      readWritten (n+1) n true 0 0 tail (Nat.lt_succ_self _) (Or.inl rfl)
  · intro xs ys hx hy
    exact (canonicalPrefix xs n [] hx).trans (canonicalPrefix ys n [] hy).symm

end VerifiedWireCrypto
