module

public import TruthMines.ThermalPressure.Ensemble

/-!
# Schwarz bounds for predictions by earlier measurements
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open scoped InnerProductSpace ComplexConjugate
open TruthMines.Core.InformationTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable {I X Y : Type} [Fintype I] [Fintype X] [Fintype Y]

namespace Measurement

variable (E : Measurement H X)

private theorem coherent_term (x : X) (v w : H) (z : ℂ) :
    2 * (z * ⟪w, E.op x v⟫_ℂ).re ≤
      (⟪w, E.op x w⟫_ℂ).re + ‖z‖ ^ 2 * (⟪v, E.op x v⟫_ℂ).re := by
  have hp := (E.positive x).re_inner_nonneg_right (w - z • v)
  change 0 ≤ (⟪w - z • v, E.op x (w - z • v)⟫_ℂ).re at hp
  have hf : ⟪v, E.op x w⟫_ℂ = conj ⟪w, E.op x v⟫_ℂ := by
    rw [inner_conj_symm, (E.positive x).inner_left_eq_inner_right]
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right, hf,
    ← map_mul, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow] at hp
  simp only [Complex.sub_re, Complex.conj_re] at hp
  have hj (z : ℂ) : ((‖z‖ ^ 2 : ℝ) * ⟪v, E.op x v⟫_ℂ).re =
      ‖z‖ ^ 2 * (⟪v, E.op x v⟫_ℂ).re := by
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hj] at hp
  linarith

private theorem inner_sq (v : H) : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  change ((↑‖v‖ : ℂ)^2).re = _
  rw [← Complex.ofReal_pow, Complex.ofReal_re]

theorem readout_le (v w : H) (g : X → ℂ) :
    2 * (⟪w, E.readout g v⟫_ℂ).re ≤ ‖w‖ ^ 2 + ∑ x, ‖g x‖ ^ 2 * (⟪v, E.op x v⟫_ℂ).re := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun x _ => E.coherent_term x v w (g x))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Complex.re_sum, ← Complex.re_sum,
    ← inner_sum, E.sum_on, inner_sq] at hs
  rw [E.readout_apply, inner_sum]
  simp only [inner_smul_right]
  exact hs

theorem readout_sq (v : H) (g : X → ℂ) :
    ‖E.readout g v‖ ^ 2 ≤ ∑ x, ‖g x‖ ^ 2 * (⟪v, E.op x v⟫_ℂ).re := by
  have h := E.readout_le v (E.readout g v) g
  rw [inner_sq] at h
  linarith

end Measurement

namespace Ensemble

variable (R : Ensemble H I) (E : Measurement H X)

theorem predicted_moment (g : X → ℂ) :
    ∑ i, R.u i ^ 2 * (∑ x, ‖g x‖ ^ 2 * (⟪R.e i, E.op x (R.e i)⟫_ℂ).re) =
      ∑ x, (R.marginal E).w x * ‖g x‖ ^ 2 := by
  simp only [marginal, average, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem mass_readout_le (g : X → ℂ) :
    R.mass (E.readout g) ≤ ∑ x, (R.marginal E).w x * ‖g x‖ ^ 2 := by
  rw [← R.predicted_moment E]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (E.readout_sq (R.e i) g) (sq_nonneg _)

theorem dual_mass [CompleteSpace H] (A : H →L[ℂ] H) (g : X → ℂ) :
    2 * (R.average (A * E.readout g)).re ≤ R.mass (star A) +
      ∑ x, (R.marginal E).w x * ‖g x‖ ^ 2 := by
  rw [← R.predicted_moment E, average, mass, ← Finset.sum_add_distrib,
    Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.star_eq_adjoint, mul_left_comm, ← mul_add]
  exact mul_le_mul_of_nonneg_left (E.readout_le _ _ g) (sq_nonneg _)

end Ensemble

end TruthMines.ThermalPressure
