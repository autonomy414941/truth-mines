module
public import TruthMines.Results.WilsonThinSlope.Statement
public import TruthMines.Results.WilsonThinSlope.JetAlgebra
public import TruthMines.Results.WilsonThinSlope.SmoothBlock


@[expose] public section

open Filter MeasureTheory Set
open scoped Topology BigOperators Real ComplexConjugate

namespace TruthMines.Results.WilsonThinSlope

noncomputable section

def jetMul : Jet →L[ℂ] Jet →L[ℂ] Jet :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp
      (LinearMap.mk₂ ℂ mul mul_add_left mul_scale_left mul_add_right mul_scale_right))

lemma mul_bound (a b : Jet) : ‖mul a b‖ ≤ ‖jetMul‖ * ‖a‖ * ‖b‖ :=
  (jetMul a).le_opNorm b |>.trans
    (mul_le_mul_of_nonneg_right (jetMul.le_opNorm a) (norm_nonneg b))

lemma norm_dagger (a : Jet) : ‖dagger a‖ = ‖a‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    simpa [dagger] using norm_le_pi_norm a i
  · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    intro i
    simpa [dagger] using norm_le_pi_norm (dagger a) i

lemma sandwich_bound (c : Axis → Jet) (a : Block) (i j : Axis) :
    ‖sandwich c a i j‖ ≤ ‖jetMul‖^2 * ‖a‖ * (‖c i‖^2 + ‖c j‖^2) := by
  rw [sandwich]
  have ha := (norm_le_pi_norm (a i) j).trans (norm_le_pi_norm a i)
  calc
    _ ≤ ‖jetMul‖ * ‖mul (c i) (a i j)‖ * ‖dagger (c j)‖ := mul_bound _ _
    _ ≤ ‖jetMul‖ * (‖jetMul‖ * ‖c i‖ * ‖a‖) * ‖c j‖ := by
      rw [norm_dagger]
      gcongr
      exact (mul_bound _ _).trans (by gcongr)
    _ = ‖jetMul‖^2 * ‖a‖ * (‖c i‖ * ‖c j‖) := by ring
    _ ≤ _ := by
      gcongr
      nlinarith [sq_nonneg (‖c i‖ - ‖c j‖)]

lemma sandwich_delta (c : Axis → Jet) (a b : Block) :
    sandwich c a - sandwich c b = sandwich c (a-b) := by
  funext i j
  simp only [sandwich, Pi.sub_apply]
  change jetMul (jetMul (c i) (a i j)) _ - jetMul (jetMul (c i) (b i j)) _ =
    jetMul (jetMul (c i) (a i j - b i j)) _
  rw [map_sub, map_sub, sub_apply]

lemma inv_zero_entry (a : Block) (i j : Axis) :
    inv a i j 0 = if i = j then (a i i 0)⁻¹ else 0 := by
  by_cases h : i = j <;> simp [inv, firstInv, jet, recip, h]

lemma sandwich_zero_entry (c : Axis → Jet) (a : Block) (i j : Axis) :
    sandwich c a i j 0 = c i 0 * a i j 0 * conj (c j 0) := by
  simp [sandwich, mul, jet, dagger]

lemma longitudinal_value (g : Axis → Jet) (a : Block) :
    longitudinal g a 0 = ∑ i, ((‖g i 0‖ ^ 2 : ℝ) : ℂ) / a i i 0 := by
  simp only [longitudinal, Finset.sum_apply, mul, jet]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [dagger, inv_zero_entry, div_eq_mul_inv, Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
    ring
  · intro j _ h
    simp [inv_zero_entry, h.symm]
  · simp

end

end TruthMines.Results.WilsonThinSlope
