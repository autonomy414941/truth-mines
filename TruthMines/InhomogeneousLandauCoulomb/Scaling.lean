import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import TruthMines.InhomogeneousLandauCoulomb.Basic

/-!
# Scaling of the potential and non-integrability of power tails
-/

open MeasureTheory Set Filter Topology

noncomputable section

namespace TruthMines.LandauCoulomb

/-- The potential `a[h]` scales like the square of the velocity scale. -/
lemma potential_scaling (h : V → ℝ) {c μ : ℝ} (hμ : 0 < μ) (v : V) :
    potential (fun w => c * h (μ⁻¹ • w)) v = c * μ ^ 2 * potential h (μ⁻¹ • v) := by
  let F : V → ℝ := fun u => (4 * Real.pi * ‖v - μ • u‖)⁻¹ * (c * h u)
  have h1 : potential (fun w => c * h (μ⁻¹ • w)) v = ∫ w, F (μ⁻¹ • w) := by
    simp only [potential, F]
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    simp only [smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
  have h2 : ∀ u, F u = c * μ⁻¹ * ((4 * Real.pi * ‖μ⁻¹ • v - u‖)⁻¹ * h u) := by
    intro u
    have h3 : v - μ • u = μ • (μ⁻¹ • v - u) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hμ.ne', one_smul]
    simp only [F]
    rw [h3, norm_smul, Real.norm_eq_abs, abs_of_pos hμ, mul_inv, mul_inv, mul_inv, mul_inv]
    ring
  rw [h1, Measure.integral_comp_inv_smul_of_nonneg _ F hμ.le]
  simp only [h2, integral_const_mul, potential, finrank_euclideanSpace, Fintype.card_fin,
    smul_eq_mul]
  field_simp

/-- A tail of size `|w|^{-1/b}` has no finite moment of order `k` once `b (k + 3) ≥ 1`. -/
lemma not_integrable_tail {b k A c : ℝ} (hb : 0 < b) (hbk : 1 ≤ b * (k + 3)) (hA : 0 < A)
    (hc : 0 < c) :
    ¬ Integrable fun w : V => ‖w‖ ^ k * (c / (A + ‖w‖ ^ (1 / b))) := by
  intro hint
  have h1 := (integrable_fun_norm_addHaar (volume : Measure V)
    (f := fun y : ℝ => y ^ k * (c / (A + y ^ (1 / b))))).mp hint
  have h2 : IntegrableOn (fun y : ℝ => y ^ (2 + k - 1 / b)) (Ioi (1 : ℝ)) := by
    have h3 := (h1.mono_set (Ioi_subset_Ioi zero_le_one)).const_mul ((A + 1) / c)
    refine Integrable.mono' h3 (by fun_prop) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun y (hy : 1 < y) => ?_)
    have hy0 : 0 < y := one_pos.trans hy
    have hs : 1 ≤ y ^ (1 / b) := Real.one_le_rpow hy.le (by positivity)
    have hs0 : 0 < y ^ (1 / b) := one_pos.trans_le hs
    rw [Real.norm_eq_abs, abs_of_pos (by positivity), Real.rpow_sub hy0, Real.rpow_add hy0]
    simp only [finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
    norm_num only
    have h4 : (y ^ (1 / b))⁻¹ ≤ (A + 1) / (A + y ^ (1 / b)) := by
      rw [inv_eq_one_div, div_le_div_iff₀ hs0 (by positivity)]
      nlinarith
    have hyk : 0 < y ^ k := by positivity
    calc y ^ (2 : ℝ) * y ^ k / y ^ (1 / b) = y ^ 2 * y ^ k * (y ^ (1 / b))⁻¹ := by
          rw [Real.rpow_two]; ring
      _ ≤ y ^ 2 * y ^ k * ((A + 1) / (A + y ^ (1 / b))) := by gcongr
      _ = (A + 1) / c * (y ^ 2 * (y ^ k * (c / (A + y ^ (1 / b))))) := by field_simp
  refine not_integrableOn_Ioi_rpow_of_neg_one_le (a := 1) ?_ h2
  have h5 : 1 / b ≤ k + 3 := by rw [div_le_iff₀ hb]; linarith
  linarith

end TruthMines.LandauCoulomb
