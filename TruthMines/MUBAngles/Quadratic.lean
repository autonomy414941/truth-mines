module

public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

namespace TruthMines.MUBAngles

variable {K : Type*} [Field K] [CharZero K]

/-- The square class of the dimension must contain a prime greater than three. -/
def OutsideSmallClasses (d : ℕ) : Prop :=
  ¬ IsSquare d ∧ ¬ IsSquare (2*d) ∧ ¬ IsSquare (3*d) ∧ ¬ IsSquare (6*d)

/-- Removing one generator of a multiquadratic stabilizer. -/
private theorem remove_one (S : (K ≃ₐ[ℚ] K) → Prop)
    (hS : ∀ σ τ, S σ → S τ → S (σ * τ))
    {x y : K} (hx : ∀ σ : K ≃ₐ[ℚ] K, σ (x^2) = x^2)
    (hy : ∀ σ : K ≃ₐ[ℚ] K, σ (y^2) = y^2)
    (h : ∀ σ, S σ → σ y = y → σ x = x) :
    (∀ σ, S σ → σ x = x) ∨ (∀ σ, S σ → σ (x*y) = x*y) := by
  by_cases he : ∀ σ, S σ → σ x = x
  · exact .inl he
  push Not at he
  obtain ⟨τ, hτ, hn⟩ := he
  have ht : τ x = -x := (sq_eq_sq_iff_eq_or_eq_neg.mp
    ((map_pow τ x 2).symm.trans (hx τ))).resolve_left hn
  have ht' : τ y = -y := (sq_eq_sq_iff_eq_or_eq_neg.mp
    ((map_pow τ y 2).symm.trans (hy τ))).resolve_left (fun h' => hn (h τ hτ h'))
  right
  intro σ hσ
  rw [map_mul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((map_pow σ y 2).symm.trans (hy σ)) with hs | hs
  · rw [h σ hσ hs, hs]
  have h' := h (σ * τ) (hS σ τ hσ hτ) (by rw [AlgEquiv.mul_apply, ht', map_neg, hs, neg_neg])
  rw [AlgEquiv.mul_apply, ht, map_neg] at h'
  rw [hs, mul_neg, ← neg_mul, h']

variable [IsGalois ℚ K]

private theorem no_fixed {n : ℕ} (hn : ¬ IsSquare n) {x : K}
    (hx : x^2 = n ∨ x^2 = -(n : K)) (h : ∀ σ : K ≃ₐ[ℚ] K, σ x = x) : False := by
  obtain ⟨r, hr⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ) x).mpr h
  subst x
  apply hn
  rw [← Rat.isSquare_natCast_iff]
  refine ⟨r, ?_⟩
  have hinj := (algebraMap ℚ K).injective
  rcases hx with hx | hx
  · apply hinj
    rw [← sq, map_pow, map_natCast, hx]
  · have hr' : r ^ 2 = -(n : ℚ) := hinj (by rw [map_pow, map_neg, map_natCast, hx])
    nlinarith [sq_nonneg r, Nat.cast_nonneg (α := ℚ) n]

private theorem no_fixed_i {n : ℕ} (hn : ¬ IsSquare n) {x i : K} (hi : i^2 = -1)
    (hx : x^2 = n ∨ x^2 = -(n : K))
    (h : ∀ σ : K ≃ₐ[ℚ] K, σ i = i → σ x = x) : False := by
  have hx' : ∀ σ : K ≃ₐ[ℚ] K, σ (x^2) = x^2 := by intro σ; rcases hx with e|e <;> simp [e]
  rcases remove_one (fun _ => True) (by simp) hx' (y := i) (by simp [hi])
    (fun σ _ => h σ) with h'|h'
  · exact no_fixed hn hx (fun σ => h' σ trivial)
  · apply no_fixed hn _ (fun σ => h' σ trivial)
    rcases hx with e|e <;> simp [mul_pow, hi, e]


private theorem no_fixed_is {n : ℕ} (hn : ¬ IsSquare n) (hn' : ¬ IsSquare (2*n))
    {x i s : K} (hi : i^2 = -1) (hs : s^2 = 2)
    (hx : x^2 = n ∨ x^2 = -(n : K))
    (h : ∀ σ : K ≃ₐ[ℚ] K, σ i = i → σ s = s → σ x = x) : False := by
  have hx' : ∀ σ : K ≃ₐ[ℚ] K, σ (x^2) = x^2 := by intro σ; rcases hx with e|e <;> simp [e]
  rcases remove_one (fun σ => σ i = i)
      (by intro σ τ h₁ h₂; rw [AlgEquiv.mul_apply, h₂, h₁])
      hx' (y := s) (by intro σ; rw [hs, map_ofNat]) h with h'|h'
  · exact no_fixed_i hn hi hx h'
  · apply no_fixed_i hn' hi _ h'
    rcases hx with e|e <;> simp [mul_pow, hs, e, mul_comm]

/-- Every square root outside the four positive square classes in the 24th cyclotomic
field can be negated while fixing the three quadratic generators. -/
theorem move_sqrt {d : ℕ} (hd : OutsideSmallClasses d)
    {q i s t : K} (hq : q^2 = d) (hi : i^2 = -1) (hs : s^2 = 2) (ht : t^2 = -3) :
    ∃ σ : K ≃ₐ[ℚ] K, σ i = i ∧ σ s = s ∧ σ t = t ∧ σ q = -q := by
  by_contra! h
  have h' : ∀ σ : K ≃ₐ[ℚ] K, σ i = i ∧ σ s = s → σ t = t → σ q = q := by
    rintro σ ⟨hi', hs'⟩ ht'
    exact (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hq, map_natCast])).resolve_right
      (h σ hi' hs' ht')
  rcases remove_one (fun σ => σ i = i ∧ σ s = s)
      (by rintro σ τ ⟨h₁,h₂⟩ ⟨h₃,h₄⟩; simp [AlgEquiv.mul_apply,h₃,h₄,h₁,h₂])
      (x := q) (by simp [hq]) (y := t) (by intro σ; rw [ht, map_neg, map_ofNat]) h' with hh|hh
  · exact no_fixed_is hd.1 hd.2.1 hi hs (.inl hq) (fun σ a b => hh σ ⟨a,b⟩)
  · refine no_fixed_is hd.2.2.1 ?_ hi hs (.inr ?_) (fun σ a b => hh σ ⟨a,b⟩)
    · rw [← mul_assoc]
      exact hd.2.2.2
    · rw [mul_pow, hq, ht]; push_cast; ring

end TruthMines.MUBAngles
