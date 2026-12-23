module

public import TruthMines.ThermalPressure.Mass

/-!
# Measuring a portion of the spectral transitions
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : ThermalTransfer H) {p : ℕ}

/-- Retain an arbitrary family of ordered spectral transitions. -/
def portion (p : ℕ) (P : T.Index × T.Index → Prop) [DecidablePred P]
    (A : H →L[ℂ] H) : ℝ :=
  ∑' ij, if P ij then T.weight p 0 0 A ij else 0

variable (P : T.Index × T.Index → Prop) [DecidablePred P]

theorem portion_sum (hp : 0 < p) (A : H →L[ℂ] H) :
    HasSum (fun ij => if P ij then T.weight p 0 0 A ij else 0) (portion T p P A) := by
  refine Summable.hasSum (Summable.of_nonneg_of_le (fun ij => ?_) (fun ij => ?_)
    (thermalSq_weights T hp A).summable)
  · split
    · exact T.weight_nonneg hp 0 0 A ij
    · exact le_rfl
  · split
    · exact le_rfl
    · exact T.weight_nonneg hp 0 0 A ij

theorem portion_nonneg (hp : 0 < p) (A : H →L[ℂ] H) : 0 ≤ portion T p P A := by
  unfold portion
  refine tsum_nonneg fun i => ?_
  split
  · exact T.weight_nonneg hp 0 0 A i
  · exact le_rfl

theorem portion_le (hp : 0 < p) (A : H →L[ℂ] H) :
    portion T p P A ≤ thermalSq T p A := by
  refine hasSum_le (fun i => ?_) (portion_sum T P hp A) (thermalSq_weights T hp A)
  split
  · exact le_rfl
  · exact T.weight_nonneg hp 0 0 A i

theorem portion_mono {Q : T.Index × T.Index → Prop} [DecidablePred Q]
    (h : ∀ i, P i → Q i) (hp : 0 < p) (A : H →L[ℂ] H) :
    portion T p P A ≤ portion T p Q A := by
  refine hasSum_le (fun i => ?_) (portion_sum T P hp A) (portion_sum T Q hp A)
  by_cases hi : P i
  · simp only [ite_eq_left hi, ite_eq_left (h i hi), le_refl]
  rw [ite_eq_right hi]
  split
  · exact T.weight_nonneg hp 0 0 A i
  · exact le_rfl

theorem portion_add (hp : 0 < p) (A B : H →L[ℂ] H) {u : ℝ} (hu : 0 < u) :
    portion T p P (A+B) ≤ (1+u) * portion T p P A + (1+u⁻¹) * thermalSq T p B := by
  refine hasSum_le (fun ij => ?_) (portion_sum T P hp _)
    (((portion_sum T P hp A).mul_left (1+u)).add ((thermalSq_weights T hp B).mul_left (1+u⁻¹)))
  split
  · simp only [ThermalTransfer.weight, mul_zero, add_zero, Nat.sub_zero, pow_zero, mul_one,
      add_apply, inner_add_right]
    rw [mul_left_comm (1+u), mul_left_comm (1+u⁻¹), ← mul_add]
    exact mul_le_mul_of_nonneg_left (triangle_sq _ _ hu) (T.mass_nonneg hp _)
  rw [mul_zero, zero_add]
  exact mul_nonneg (by positivity) (T.weight_nonneg hp 0 0 B ij)

theorem portion_scale (hp : 0 < p) (c : ℂ) (A : H →L[ℂ] H) :
    portion T p P (c • A) = ‖c‖^2 * portion T p P A := by
  refine (portion_sum T P hp _).unique
    (((portion_sum T P hp A).mul_left (‖c‖^2)).congr_fun fun ij => ?_)
  split
  · simp only [ThermalTransfer.weight, smul_apply, inner_smul_right, norm_mul]
    ring
  rw [mul_zero]

theorem thermalSq_scale (hp : 0 < p) (c : ℂ) (A : H →L[ℂ] H) :
    thermalSq T p (c • A) = ‖c‖^2 * thermalSq T p A := by
  refine (thermalSq_sum T hp _).unique
    (((thermalSq_sum T hp A).mul_left (‖c‖^2)).congr_fun fun i => ?_)
  simp only [smul_apply, norm_smul]
  ring

end TruthMines.ThermalPressure
