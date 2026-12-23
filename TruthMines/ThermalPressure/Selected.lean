module

public import TruthMines.ThermalPressure.Readout

/-!
# Positive-frequency weights and the two-copy moment
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open scoped InnerProductSpace ComplexConjugate
open TruthMines.Core.InformationTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

namespace Ensemble

variable (R : Ensemble H I) (P : I → I → Prop) [DecidableRel P]

/-- Column mass selected by a relation on ordered pairs (source, target). -/
def selected (A : H →L[ℂ] H) : ℝ :=
  ∑ i, ∑ j, if P i j then R.u i ^ 2 * ‖R.matrix A j i‖ ^ 2 else 0

theorem selected_le (B : H →L[ℂ] H) : R.selected P B ≤ R.mass B := by
  refine Finset.sum_le_sum fun i _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (R.ortho.sum_inner_products_le (s := Finset.univ) (B (R.e i))) (sq_nonneg (R.u i)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  split
  · exact le_rfl
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

theorem selected_sub (A B : H →L[ℂ] H) :
    R.selected P A ≤ 2 * R.selected P (A - B) + 2 * R.mass B := by
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_left
    (R.selected_le P B) (by norm_num : (0:ℝ) ≤ 2)) _)
  simp only [selected, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split
  · rw [← mul_left_comm (R.u i ^ 2) 2, ← mul_left_comm (R.u i ^ 2) 2, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h : R.matrix A j i = R.matrix (A-B) j i + R.matrix B j i := by
      simp [matrix_apply]
    conv_lhs => rw [h]
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
    nlinarith [sq_nonneg (‖R.matrix (A-B) j i‖ - ‖R.matrix B j i‖)]
  simp

theorem selected_affinity {α : ℝ} (hp : ∀ i j, P i j → α * R.u i ≤ R.u j)
    (B : H →L[ℂ] H) :
    α * R.selected P B ≤ R.affinity B := by
  rw [affinity, Finset.sum_comm]
  simp only [selected, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  split
  next h =>
    rw [← mul_assoc, sq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (hp i j h) (R.nonneg i)) (sq_nonneg _)
  rw [mul_zero]
  exact mul_nonneg (mul_nonneg (R.nonneg _) (R.nonneg _)) (sq_nonneg _)

theorem affinity_charge [CompleteSpace H] {α η : ℝ} (ha : 0 ≤ α) (he : 0 ≤ η)
    (hp : ∀ i j, P i j → α * R.u i ≤ R.u j) (A B : H →L[ℂ] H)
    (hb : R.mass B ≤ R.mass (star A)) :
    α^2 * η * (R.selected P A - 2 * R.mass (star A) - η) ≤ R.affinity (A - B)^2 := by
  have h : R.selected P A - 2 * R.mass (star A) ≤ 2 * R.selected P (A-B) := by
    linarith [R.selected_sub P A B]
  have h' : α * (R.selected P A - 2 * R.mass (star A)) ≤ 2 * R.affinity (A-B) := by
    linarith [mul_le_mul_of_nonneg_left h ha, R.selected_affinity P hp (A-B)]
  linarith [mul_le_mul_of_nonneg_left h' (mul_nonneg ha he),
    sq_nonneg (R.affinity (A-B) - α*η)]

end Ensemble

end TruthMines.ThermalPressure
