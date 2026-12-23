module

public import TruthMines.ThermalPressure.Portion

/-!
# Controlling band and total mass after a transfer step
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : ThermalTransfer H) {p : ℕ}

/-- Absolute value of an entry. The first index is the source. -/
def entry (A : H →L[ℂ] H) (z : T.Index × T.Index) : ℝ :=
  ‖⟪T.basis z.2, A (T.basis z.1)⟫_ℂ‖

theorem entry_nonneg (A : H →L[ℂ] H) (z : T.Index × T.Index) :
    0 ≤ entry T A z := norm_nonneg _

theorem entry_star (A : H →L[ℂ] H) (z : T.Index × T.Index) :
    entry T (star A) z.swap = entry T A z := by
  simp only [entry, Prod.fst_swap, Prod.snd_swap, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]
  exact norm_inner_symm _ _

theorem weight_eq (p : ℕ) (A : H →L[ℂ] H) (z : T.Index × T.Index) :
    T.weight p 0 0 A z = T.value z.1 ^ p / T.Z p * entry T A z ^ 2 := by
  simp only [ThermalTransfer.weight, entry, mul_zero, add_zero, Nat.sub_zero, pow_zero, mul_one]

theorem shift_entry {A B : H →L[ℂ] H} (h : A * T.op = T.op * B) (z : T.Index × T.Index) :
    T.value z.1 * entry T A z = T.value z.2 * entry T B z := by
  have he := congrArg (fun F : H →L[ℂ] H => ‖⟪T.basis z.2, F (T.basis z.1)⟫_ℂ‖) h
  simp only [mul_apply_eq_comp, T.eigen, map_smul, inner_smul_right,
    ← T.positive.inner_left_eq_inner_right (T.basis z.2) (B (T.basis z.1)),
    inner_smul_left, Complex.conj_ofReal, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (T.nonneg _)] at he
  exact he

theorem shift_star {A B : H →L[ℂ] H} (h : A * T.op = T.op * B) :
    star B * T.op = T.op * star A := by
  have hs : star T.op = T.op := T.positive.isSelfAdjoint
  have e := congrArg star h.symm
  rw [star_mul T.op B, star_mul A T.op, hs] at e
  exact e

theorem shift_portion (hp : 0 < p) {A B : H →L[ℂ] H} (h : A * T.op = T.op * B)
    (P : T.Index × T.Index → Prop) [DecidablePred P] {q : ℝ}
    (hq : ∀ z, P z → T.value z.2 ≤ q * T.value z.1) :
    portion T p P A ≤ q^2 * portion T p P B := by
  refine hasSum_le (fun z => ?_) (portion_sum T P hp _)
    ((portion_sum T P hp B).mul_left (q^2))
  split
  next hz =>
    rw [weight_eq, weight_eq]
    rcases (T.nonneg z.1).eq_or_lt with hi|hi
    · simp only [← hi, zero_pow hp.ne', zero_div, zero_mul, mul_zero, le_refl]
    have h1 : entry T A z ≤ q * entry T B z := by
      apply le_of_mul_le_mul_left _ hi
      rw [shift_entry T h, ← mul_assoc, mul_comm (T.value z.1)]
      exact mul_le_mul_of_nonneg_right (hq z hz) (entry_nonneg T B _)
    rw [mul_left_comm (q^2), ← mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (entry_nonneg T A _) h1 _)
      (T.mass_nonneg hp _)
  rw [mul_zero]

private lemma tail_algebra {a b c x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 < c)
    (he : a*x = b*y) (hp : 2 ≤ p) :
    a^p * x^2 ≤ c^2 * (a^p * y^2) + c⁻¹^(p-2) * (b^p * y^2) := by
  have hpow : a^p * x^2 = a^(p-2) * (b*y)^2 := by
    rw [← he, mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hp]
  rw [hpow]
  rcases le_total b (c*a) with h|h
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [mul_pow]
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hb h 2) (sq_nonneg y))
      (pow_nonneg ha (p-2))).trans_eq
    rw [mul_pow, ← mul_assoc, mul_left_comm _ (c^2), ← pow_add, Nat.sub_add_cancel hp]
    ring
  apply le_add_of_nonneg_of_le (by positivity)
  have h1 : a ≤ c⁻¹*b := by rwa [le_inv_mul_iff₀ hc]
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha h1 (p-2)) (sq_nonneg _)).trans_eq ?_
  rw [mul_pow, mul_pow, mul_assoc, ← mul_assoc (b ^ (p-2)), ← pow_add, Nat.sub_add_cancel hp]

/-- An operator transported in the other direction may amplify the high
ratios. Their contribution to its squared norm is exponentially small
in the period, with a cost involving only the transported test. -/
theorem shift_bound (hp : 2 ≤ p) {A B : H →L[ℂ] H} (h : A * T.op = T.op * B)
    {c : ℝ} (hc : 0 < c) :
    thermalSq T p A ≤ c^2 * thermalSq T p B + c⁻¹^(p-2) * ‖B‖^2 := by
  have hp' : 0 < p := by omega
  have hz := T.pos p hp'
  have hr := (Equiv.prodComm T.Index T.Index).hasSum_iff.mpr (thermalSq_weights T hp' (star B))
  have hh : thermalSq T p A ≤ c^2 * thermalSq T p B + c⁻¹^(p-2) * thermalSq T p (star B) := by
    refine hasSum_le (fun z => ?_) (thermalSq_weights T hp' _)
      (((thermalSq_weights T hp' B).mul_left (c^2)).add (hr.mul_left (c⁻¹^(p-2))))
    simp only [Function.comp_apply, Equiv.prodComm_apply, weight_eq, entry_star, Prod.fst_swap]
    have h1 := tail_algebra (T.nonneg _) (T.nonneg _) hc (shift_entry T h z) hp
    field_simp
    apply h1.trans_eq
    rw [one_div]
    ring
  apply hh.trans
  have hb := thermalSq_le T hp' (star B)
  rw [norm_star] at hb
  exact add_le_add_right (mul_le_mul_of_nonneg_left hb (by positivity)) _

end TruthMines.ThermalPressure
