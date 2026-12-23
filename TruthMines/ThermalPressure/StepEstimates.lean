module

public import TruthMines.ThermalPressure.Tail

/-!
# The change in spectral weights under one approximate step
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : ThermalTransfer H) {p : ℕ}

variable {F D Z : H →L[ℂ] H} {ε u : ℝ}

/-- A better approximation of the inverse transfer can cost arbitrarily
much in operator norm. That norm does not enter this inequality. -/
theorem step_band (hp : 0 < p) (h : D * T.op = T.op * Z)
    (hz : thermalSq T p (star (Z-F)) ≤ ε) (P : T.Index × T.Index → Prop)
    [DecidablePred P] {q : ℝ} (hq : ∀ z, P z → T.value z.2 ≤ q * T.value z.1) (hu : 0 < u) :
    portion T p P (star F) ≤ (1+u)*q^2 * portion T p P (star D) + (1+u⁻¹)*ε := by
  have he : star F = star Z + -(star (Z-F)) := by
    rw [star_sub]
    abel
  rw [he, mul_assoc]
  apply (portion_add T P hp _ _ hu).trans
  rw [thermalSq_neg T hp]
  exact add_le_add (mul_le_mul_of_nonneg_left
    (shift_portion T hp (shift_star T h) P hq) (by positivity))
    (mul_le_mul_of_nonneg_left hz (by positivity))

/-- Only the regularized operator Z is needed in the last term. -/
theorem step_total (hp : 2 ≤ p) (h : D * T.op = T.op * Z)
    (hz : thermalSq T p (Z-F) ≤ ε) {M : ℝ} (hm : ‖Z‖ ≤ M) (hu : 0 < u) :
    thermalSq T p D ≤ (1+u)^3 * thermalSq T p F +
      ((1+u)^2*(1+u⁻¹)*ε + (1+u)⁻¹^(p-2)*M^2) := by
  have h0 : 0 < p := by omega
  have he := thermalSq_add T h0 F (Z-F) hu
  rw [show F + (Z-F) = Z by abel] at he
  apply (shift_bound T hp h (show 0 < 1+u by positivity)).trans
  have ht := mul_le_mul_of_nonneg_left
    (he.trans (add_le_add_right (mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ 1+u⁻¹)) _))
    (sq_nonneg (1+u))
  exact (add_le_add ht (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg Z) hm 2) (by positivity))).trans_eq (by ring)

theorem step_below (hp : 0 < p) (h : D * T.op = T.op * Z)
    (hz : thermalSq T p (star (Z-F)) ≤ ε) {M : ℝ} (hm : ‖D‖ ≤ M) (r : ℝ) :
    below T p r (star F) ≤ 2*r^2 * M^2 + 2*ε := by
  let P (z : T.Index × T.Index) := T.value z.2 < r * T.value z.1
  have hq (z) (hz' : P z) : T.value z.2 ≤ r * T.value z.1 := le_of_lt hz'
  have hm' : portion T p P (star D) ≤ M^2 := by
    apply (portion_le T P hp _).trans
    apply (thermalSq_le T hp _).trans
    rw [norm_star]
    exact pow_le_pow_left₀ (norm_nonneg D) hm 2
  have ht := step_band T hp h hz P hq one_pos
  rw [inv_one, one_add_one_eq_two] at ht
  exact ht.trans (add_le_add_left (mul_le_mul_of_nonneg_left hm' (by positivity)) _)

end TruthMines.ThermalPressure
