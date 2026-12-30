module
public import VerifiedWireCrypto.Model

@[expose] public section

namespace VerifiedWireCrypto

/-- Splitting a machine limb before addition reproduces the unbounded sum.
    The carry bound is inductive, starting at zero. -/
theorem splitLimb (x c : Nat) (hx : x < 2^64) (hc : c < 2^39) :
    let b := 2^26
    let low := x % b + c
    let next := x / b + low / b
    low < 2^40 ∧ next < 2^39 ∧ low % b = (x+c) % b ∧ next = (x+c) / b := by
  dsimp only
  omega

/-- Only the carry out of limb four changes the integer represented. -/
theorem carryExact (h : PolyLimbs) :
    ∃ c : Nat, (poly1305Carry h).eval + c * poly1305Mod = h.eval := by
  let b := 2 ^ 26
  let c₀ := h.l0 / b
  let c₁ := (h.l1 + c₀) / b
  let c₂ := (h.l2 + c₁) / b
  let c₃ := (h.l3 + c₂) / b
  refine ⟨(h.l4 + c₃) / b, ?_⟩
  simp only [PolyLimbs.eval, poly1305Carry, poly1305Mod, c₃, c₂, c₁, c₀, b]
  omega

theorem accZero (x a b : UInt8) :
    x ||| (a ^^^ b) = 0 ↔ x = 0 ∧ a = b := by
  have inj (u v : UInt8) : u = v ↔ u.toBitVec = v.toBitVec := by
    cases u
    cases v
    simp
  rw [inj, UInt8.toBitVec_or, UInt8.toBitVec_xor, inj x 0, inj a b]
  change _ = 0#8 ↔ _ = 0#8 ∧ _
  rw [BitVec.or_eq_zero_iff, BitVec.xor_eq_zero_iff]

/-- Public schedule, with an arbitrary prefix for the induction step. -/
def schedule : Nat → Nat → List LeakEvent → List LeakEvent
  | 0, _, tr => tr ++ [.done]
  | n+1, i, tr => schedule n (i+1) (tr ++ [.loopStep i])

theorem eqRun (xs ys : List UInt8) (i : Nat) (x : UInt8) (tr : List LeakEvent)
    (hlen : xs.length = ys.length) :
    (ctEqAux i xs ys x tr).1 = true ↔ x = 0 ∧ xs = ys := by
  induction xs generalizing ys i x tr with
  | nil => cases ys <;> simp_all [ctEqAux]
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      rw [ctEqAux, ih ys _ _ _ (by simpa using hlen), accZero]
      simp only [List.cons.injEq, and_assoc]

theorem traceRun (xs ys : List UInt8) (i : Nat) (x : UInt8) (tr : List LeakEvent)
    (hlen : xs.length = ys.length) :
    (ctEqAux i xs ys x tr).2 = schedule xs.length i tr := by
  induction xs generalizing ys i x tr with
  | nil => cases ys <;> simp_all [ctEqAux, schedule]
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      rw [ctEqAux, List.length_cons, schedule]
      exact ih ys _ _ _ (by simpa using hlen)

theorem swapRun (a b : BitVec 32) (s : Bool) :
    ctCswap32 a b s = if s then (b, a) else (a, b) := by
  cases s
  · simp [ctCswap32]
  · have l : a ^^^ (a ^^^ b) = b := by rw [← BitVec.xor_assoc]; simp
    have r : b ^^^ (a ^^^ b) = a := by
      rw [BitVec.xor_comm a b, ← BitVec.xor_assoc]
      simp
    simp only [ctCswap32, ite_true, BitVec.and_allOnes, l, r]

/- The two possible byte forms for each seven-bit payload. -/
set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem digitTable : ∀ i : Fin 128,
    let b := UInt8.ofNat i.val
    let c := b ||| 128
    (b &&& 127).toNat = i.val ∧ (b &&& 128) = 0 ∧
    (b = 0 ↔ i.val = 0) ∧ (c &&& 127).toNat = i.val ∧
    (c &&& 128) ≠ 0 ∧ c ≠ 0 ∧ c.toNat = i.val + 128 := by
  decide

theorem byteForms (b : UInt8) :
    ∃ d : Nat, d < 128 ∧ (b = UInt8.ofNat d ∨ b = (UInt8.ofNat d ||| 128)) := by
  have bound : b.toNat < 256 := b.toNat_lt
  by_cases h : b.toNat < 128
  · exact ⟨b.toNat, h, Or.inl (by simp)⟩
  · have hd : b.toNat - 128 < 128 := by omega
    obtain ⟨_, _, _, _, _, _, hi⟩ := digitTable ⟨_, hd⟩
    change (UInt8.ofNat (b.toNat - 128) ||| 128).toNat = b.toNat - 128 + 128 at hi
    refine ⟨_, hd, Or.inr ?_⟩
    have he : b.toNat = (UInt8.ofNat (b.toNat - 128) ||| 128).toNat := by omega
    simpa only [UInt8.ofNat_toNat] using congrArg UInt8.ofNat he

theorem terminal (d : Nat) (hd : d < 128) (f : Bool) (s a : Nat) (bs : List UInt8) :
    varintDecodeAux f s a (UInt8.ofNat d :: bs) =
      if f = true ∨ d ≠ 0 then some (a + d * 2^s, bs) else none := by
  obtain ⟨low, high, zero, _⟩ := digitTable ⟨d, hd⟩
  change (UInt8.ofNat d &&& 127).toNat = d at low
  change (UInt8.ofNat d &&& 128) = 0 at high
  change UInt8.ofNat d = 0 ↔ d = 0 at zero
  cases f <;> simp [varintDecodeAux, low, high, zero, ite_not]

theorem more (d : Nat) (hd : d < 128) (f : Bool) (s a : Nat) (bs : List UInt8) :
    varintDecodeAux f s a ((UInt8.ofNat d ||| 128) :: bs) =
      varintDecodeAux false (s+7) (a + d * 2^s) bs := by
  obtain ⟨_, _, _, low, high, nz, _⟩ := digitTable ⟨d, hd⟩
  change ((UInt8.ofNat d ||| 128) &&& 127).toNat = d at low
  change ((UInt8.ofNat d ||| 128) &&& 128) ≠ 0 at high
  change (UInt8.ofNat d ||| 128) ≠ 0 at nz
  simp [varintDecodeAux, low, high, nz]

theorem place (a d q s : Nat) :
    a + d * 2^s + q * 2^(s+7) = a + (d + 128*q) * 2^s := by
  rw [pow_add]
  ring

theorem readWritten (fuel n : Nat) (f : Bool) (s a : Nat) (bs : List UInt8)
    (enough : n < fuel) (valid : f = true ∨ n ≠ 0) :
    varintDecodeAux f s a (varintEncodeFuel fuel n ++ bs) = some (a + n * 2^s, bs) := by
  induction fuel generalizing n f s a with
  | zero => omega
  | succ k ih =>
    by_cases h : n / 128 = 0
    · have lt : n < 128 := by omega
      simp only [varintEncodeFuel, beq_iff_eq, h, ite_true, Nat.mod_eq_of_lt lt,
        List.cons_append, List.nil_append]
      rw [terminal n lt, ite_eq_left valid]
    · have lt : n % 128 < 128 := by omega
      simp only [varintEncodeFuel, beq_iff_eq, h, ite_false, List.cons_append]
      rw [more _ lt, ih _ _ _ _ (by omega) (Or.inr h), place, Nat.mod_add_div]

/-- Recover a canonical prefix of any successful parse, including the recursive
    requirement that the decoded quotient be positive. -/
theorem writtenRead (bs : List UInt8) (f : Bool) (s a v : Nat) (tail : List UInt8)
    (ok : varintDecodeAux f s a bs = some (v, tail)) :
    ∃ n : Nat, (f = true ∨ n ≠ 0) ∧ v = a + n * 2^s ∧
      ∀ k : Nat, n < k → bs = varintEncodeFuel k n ++ tail := by
  induction bs generalizing f s a with
  | nil => simp [varintDecodeAux] at ok
  | cons b bs ih =>
    obtain ⟨d, hd, rfl | rfl⟩ := byteForms b
    · rw [terminal d hd] at ok
      split at ok
      next hv =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj ok)
        refine ⟨d, hv, rfl, ?_⟩
        intro k hk
        cases k with
        | zero => omega
        | succ k =>
          have he : d / 128 = 0 := by omega
          simp [varintEncodeFuel, he, Nat.mod_eq_of_lt hd]
      next => contradiction
    · rw [more d hd] at ok
      obtain ⟨q, pos, hv, enc⟩ := ih false _ _ ok
      have nz : q ≠ 0 := by simpa using pos
      rw [place] at hv
      refine ⟨d + 128*q, Or.inr (by omega), hv, ?_⟩
      intro k hk
      cases k with
      | zero => omega
      | succ k =>
        have div : (d + 128*q) / 128 = q := by omega
        have rem : (d + 128*q) % 128 = d := by omega
        simp only [varintEncodeFuel, div, rem, beq_iff_eq, nz, ite_false, List.cons_append]
        exact congrArg (List.cons _) (enc k (by omega))

end VerifiedWireCrypto
