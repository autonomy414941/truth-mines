/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.HeatEstimates
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.HeatEquation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Time dependence and heat evolution

At every strictly positive time the spatial derivative convolutions
are continuous in time, and the heat convolution solves the actual
heat equation. The compact-time Gaussian bounds justify the time
differentiation under Bochner integration.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Filter MeasureTheory Set InnerProductSpace
open scoped NNReal Topology Laplacian

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

omit [MeasurableSpace E] [BorelSpace E] in
theorem heatKernel_derivative_continuousAt_time {t : ℝ} (ht : 0 < t)
    (n : ℕ) (z : E) :
    ContinuousAt (fun s => iteratedFDeriv ℝ n (heatKernel s) z) t := by
  have hs : ContinuousAt Real.sqrt t := Real.continuous_sqrt.continuousAt
  have hne := (Real.sqrt_pos.2 ht).ne'
  have hi : ContinuousAt (fun s => (Real.sqrt s)⁻¹) t := hs.inv₀ hne
  have hmass : ContinuousAt (fun s => (Real.sqrt s ^ Module.finrank ℝ E)⁻¹) t :=
    (hs.pow _).inv₀ (pow_ne_zero _ hne)
  have hK := ((heatKernel_contDiff (E := E) 1).continuous_iteratedFDeriv (m := n) (by simp))
  have h : ContinuousAt (fun s => ((Real.sqrt s ^ (Module.finrank ℝ E))⁻¹ *
        ((Real.sqrt s)⁻¹)^n) •
        iteratedFDeriv ℝ n (heatKernel 1) ((Real.sqrt s)⁻¹ • z)) t :=
    (hmass.mul (hi.pow n)).smul (hK.continuousAt.comp (hi.smul continuousAt_const))
  apply h.congr
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact (heatKernel_derivative_scale hs n z).symm

omit [CompleteSpace F] in
/-- Time-continuity follows from actual kernel dilation and dominated
convergence on a compact positive interval. -/
theorem heatJet_continuousAt_time {t : ℝ} (ht : 0 < t) (n : ℕ)
    {f : E → F} (hf : Continuous f) {M : ℝ} (_hM : 0 ≤ M)
    (hb : ∀ y, ‖f y‖ ≤ M) (x : E) :
    ContinuousAt (fun s => heatJet s n f x) t := by
  let a := t/2
  let b := 2*t
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hmem : Icc a b ∈ 𝓝 t := Icc_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith)
  obtain ⟨C,hC,hD⟩ := heatKernel_local_domination (E := E) ha hab n x
  let g : E → ℝ := fun y => (C*M)*gaussian ((4*b)⁻¹/4) (y-x)
  have hg : Integrable g :=
    (TruthMines.Core.Analysis.GaussianIntegral.integrable_exp_neg_mul_norm_sub_sq
      (by positivity : 0 < (4*b)⁻¹/4) x).const_mul _
  apply tendsto_integral_filter_of_dominated_convergence g
    (Eventually.of_forall fun s => (heatJetIntegrand_continuous hf s n x).aestronglyMeasurable)
  · filter_upwards [hmem] with s hs
    filter_upwards [] with y
    rw [heatJetIntegrand, ContinuousMultilinearMap.norm_smulRight]
    exact (mul_le_mul (hD s hs x (Metric.mem_ball_self zero_lt_one) y)
      (hb y) (norm_nonneg _) (mul_nonneg hC (Real.exp_nonneg _))).trans_eq (by dsimp [g]; ring)
  · exact hg
  · filter_upwards [] with y
    let L := (ContinuousMultilinearMap.smulRightL ℝ (fun _ : Fin n => E) F).flip (f y)
    exact L.continuous.continuousAt.comp (heatKernel_derivative_continuousAt_time ht n (x-y))

omit [CompleteSpace F] in
theorem heatJet_continuousOn_time (n : ℕ) {f : E → F} (hf : Continuous f)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M) (x : E) :
    ContinuousOn (fun t => heatJet t n f x) (Ioi 0) :=
  fun _ ht => (heatJet_continuousAt_time ht n hf hM hb x).continuousWithinAt

omit [MeasurableSpace E] [BorelSpace E] in
private theorem norm_laplacian_heatKernel_le (s : ℝ) (z : E) :
    ‖(Δ (heatKernel (E := E) s) : E → ℝ) z‖ ≤ (Module.finrank ℝ E : ℝ) *
      ‖iteratedFDeriv ℝ 2 (heatKernel s) z‖ := by
  let B := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (heatKernel (E := E) s) B]
  calc
    _ ≤ ∑ i, ‖iteratedFDeriv ℝ 2 (heatKernel s) z ![B i,B i]‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin (Module.finrank ℝ E), ‖iteratedFDeriv ℝ 2 (heatKernel s) z‖ := by
      apply Finset.sum_le_sum
      intro i _
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans_eq ?_
      simp [Fin.prod_univ_two, B.orthonormal.norm_eq_one i]
    _ = _ := by simp [nsmul_eq_mul]

/-- Laplacian of the heat convolution, written as the integral of the
genuine kernel Laplacian. -/
theorem laplacian_heatConvolve {t : ℝ} (ht : 0 < t) {f : E → F} (hf : Continuous f)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ y, ‖f y‖ ≤ M) (x : E) :
    (Δ (heatConvolve t f)) x = ∫ y : E, (Δ (heatKernel (E := E) t) : E → ℝ) (x-y) • f y := by
  let B := stdOrthonormalBasis ℝ E
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis (heatConvolve t f) B]
  rw [iteratedFDeriv_heatConvolve ht hf hM hb]
  simp only [heatJet, ContinuousMultilinearMap.integral_apply
    (heatJetIntegrand_integrable ht 2 hf hM hb x)]
  simp only [heatJetIntegrand, ContinuousMultilinearMap.smulRight_apply]
  simp only [laplacian_eq_iteratedFDeriv_orthonormalBasis (heatKernel (E := E) t) B, Finset.sum_smul]
  rw [integral_finsetSum]
  intro i hi
  let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => E) F ![B i,B i]
  exact L.integrable_comp (heatJetIntegrand_integrable ht 2 hf hM hb x)

/-- The heat convolution obeys the true heat equation at positive times. -/
theorem heatConvolve_hasDerivAt_time {t : ℝ} (ht : 0 < t)
    {f : E → F} (hf : Continuous f) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ y, ‖f y‖ ≤ M) (x : E) :
    HasDerivAt (fun s => heatConvolve s f x) ((Δ (heatConvolve t f)) x) t := by
  let a := t/2
  let b := 2*t
  have ha : 0 < a := by dsimp [a]; positivity
  have hab : a ≤ b := by dsimp [a,b]; linarith
  have hmem : Icc a b ∈ 𝓝 t := Icc_mem_nhds (by dsimp [a]; linarith) (by dsimp [b]; linarith)
  obtain ⟨C,hC,hD⟩ := heatKernel_local_domination (E := E) ha hab 2 x
  let d : ℝ := Module.finrank ℝ E
  let g : E → ℝ := fun y => (d*C*M)*gaussian ((4*b)⁻¹/4) (y-x)
  have hg : Integrable g :=
    (TruthMines.Core.Analysis.GaussianIntegral.integrable_exp_neg_mul_norm_sub_sq
      (by positivity : 0 < (4*b)⁻¹/4) x).const_mul _
  rw [laplacian_heatConvolve ht hf hM hb]
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le hmem
      (Eventually.of_forall fun s =>
        (((heatKernel_contDiff (E := E) s).continuous.comp
          (continuous_const.sub continuous_id)).smul hf).aestronglyMeasurable)
      (heatConvolve_integrand_integrable ht hf hM hb x)
      (F' := fun s y => (Δ (heatKernel (E := E) s) : E → ℝ) (x-y) • f y)
      ?_ ?_ hg ?_).2
  · have hl : Continuous (Δ (heatKernel (E := E) t)) := by
      have hK := (heatKernel_contDiff (E := E) t).continuous
      have he : (Δ (heatKernel (E := E) t)) =
        fun z => heatKernel t z *
          ((heatSlope t)^2 * ‖z‖^2 + heatSlope t * (Module.finrank ℝ E : ℝ)) :=
        funext (laplacian_heatKernel ht)
      rw [he]
      fun_prop
    exact ((hl.comp (continuous_const.sub continuous_id)).smul hf).aestronglyMeasurable
  · filter_upwards [] with y s hs
    rw [norm_smul]
    have hN := norm_laplacian_heatKernel_le s (x-y)
    have h := hD s hs x (Metric.mem_ball_self zero_lt_one) y
    calc
      _ ≤ (d * (C * gaussian ((4*b)⁻¹/4) (y-x))) * M := by
        exact mul_le_mul (hN.trans (mul_le_mul_of_nonneg_left h (by positivity)))
          (hb y) (norm_nonneg _) (mul_nonneg (by dsimp [d]; positivity) (mul_nonneg hC (Real.exp_nonneg _)))
      _ = g y := by dsimp [g]; ring
  · filter_upwards [] with y s hs
    exact (heatKernel_hasDerivAt_time (ha.trans_le hs.1) (x-y)).smul_const (f y)

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
