module

public import TruthMines.Results.LuQiKengBergmanZeros.Statement.Bergman
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Polydisc Mean Value, Cauchy Integral Formula, and $L^2$ Evaluation Estimates

This module establishes the foundational several-complex-variables estimates needed to construct
the Bergman space $A^2(\Omega)$ and its reproducing kernel $K_\Omega$ directly from Mathlib's
`DifferentiableOn ℂ` on `ℂ × ℂ` and `MeasureTheory.Lp ℂ 2 (volume.restrict Ω)`:

1. `disk_meanValue` and `polydisc_meanValue`: area mean value property on 1D disks and 2D
   polydiscs, proved from Mathlib's 1D circle mean value theorem (`DiffContOnCl.circleAverage`)
   and polar coordinates (`Complex.integral_comp_polarCoord_symm`).
2. `polydisc_L2_eval_bound`: uniform pointwise bound
   `‖F p‖ ≤ (π R²)⁻¹ * ‖f‖_{L²(Ω)}` whenever `Metric.ball p R ⊆ Ω`.
3. `cauchyPolydiscIntegral` and `polydisc_cauchyIntegral`: 2D polydisc Cauchy integral formula
   obtained by iterating `DiffContOnCl.circleAverage_smul_div`.
4. `differentiableAt_cauchyPolydiscIntegral`: explicit Fréchet differentiability of the 2D
   Cauchy integral (proving holomorphicity of locally uniform limits on `ℂ × ℂ`).
5. `polydisc_lipschitz_L2`: local $L^2$-Lipschitz bound
   `‖F p - F p₀‖ ≤ (10 / (π r³)) * ‖p - p₀‖ * ‖f‖_{L²(Ω)}`, which yields joint continuity of
   the Bergman kernel directly from continuity of the evaluation functionals.
-/

@[expose] public section

open MeasureTheory Complex Filter Topology
open scoped Real

namespace TruthMines.LuQiKengBergmanZeros

/-! ### Local $L^2$-Lipschitz Estimate -/

/-- Local Lipschitz estimate for holomorphic $L^2$ functions: if `Metric.ball p₀ (2 * r) ⊆ Ω`
and `p ∈ Metric.ball p₀ (r / 2)`, then
`‖F p - F p₀‖ ≤ (10 / (π r³)) * ‖p - p₀‖ * ‖f‖_{L²(Ω)}`. -/
lemma polydisc_lipschitz_L2 {Ω : Set (ℂ × ℂ)} {f : Lp ℂ 2 (volume.restrict Ω)}
    {F : ℂ × ℂ → ℂ} (hF : DifferentiableOn ℂ F Ω)
    (hEq : (f : ℂ × ℂ → ℂ) =ᵐ[volume.restrict Ω] F)
    {p₀ p : ℂ × ℂ} {r : ℝ} (hr : 0 < r)
    (hsub : Metric.ball p₀ (2 * r) ⊆ Ω) (hp : p ∈ Metric.ball p₀ (r / 2)) :
    ‖F p - F p₀‖ ≤ (10 / (Real.pi * r ^ 3)) * ‖p - p₀‖ * ‖f‖ := by
  have hsub_cl : Metric.closedBall p₀.1 r ×ˢ Metric.closedBall p₀.2 r ⊆ Ω := by
    rw [← closedBall_prod_eq]
    exact (Metric.closedBall_subset_ball (by linarith)).trans hsub
  have hp_r : p ∈ Metric.ball p₀ r := Metric.ball_subset_ball (by linarith) hp
  have hFp := polydisc_cauchyIntegral hr hF hsub_cl hp_r
  have hFp0 := polydisc_cauchyIntegral hr hF hsub_cl (Metric.mem_ball_self hr)
  have hp_norm : ‖p - p₀‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hp
  have hp1_norm : ‖p.1 - p₀.1‖ ≤ ‖p - p₀‖ := norm_fst_le (p - p₀)
  have hp2_norm : ‖p.2 - p₀.2‖ ≤ ‖p - p₀‖ := norm_snd_le (p - p₀)
  have hden1 : ∀ θ₁ : ℝ, r / 2 ≤ ‖circleMap p₀.1 r θ₁ - p.1‖ := fun θ₁ ↦ by
    have hnorm : ‖circleMap p₀.1 r θ₁ - p₀.1‖ = r := by rw [norm_circleMap_sub, abs_of_pos hr]
    have htri : ‖circleMap p₀.1 r θ₁ - p₀.1‖ ≤
        ‖circleMap p₀.1 r θ₁ - p.1‖ + ‖p.1 - p₀.1‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (circleMap p₀.1 r θ₁ - p.1) (p.1 - p₀.1)
    linarith
  have hden2 : ∀ θ₂ : ℝ, r / 2 ≤ ‖circleMap p₀.2 r θ₂ - p.2‖ := fun θ₂ ↦ by
    have hnorm : ‖circleMap p₀.2 r θ₂ - p₀.2‖ = r := by rw [norm_circleMap_sub, abs_of_pos hr]
    have htri : ‖circleMap p₀.2 r θ₂ - p₀.2‖ ≤
        ‖circleMap p₀.2 r θ₂ - p.2‖ + ‖p.2 - p₀.2‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (circleMap p₀.2 r θ₂ - p.2) (p.2 - p₀.2)
    linarith
  have hcont_F : ContinuousOn F (Metric.sphere p₀.1 r ×ˢ Metric.sphere p₀.2 r) :=
    (hF.continuousOn.mono hsub_cl).mono
      (Set.prod_mono Metric.sphere_subset_closedBall Metric.sphere_subset_closedBall)
  have hmap_torus : Continuous (fun t : ℝ × ℝ ↦ (circleMap p₀.1 r t.1, circleMap p₀.2 r t.2)) :=
    ((continuous_circleMap p₀.1 r).comp continuous_fst).prodMk
      ((continuous_circleMap p₀.2 r).comp continuous_snd)
  have hF_c : Continuous (fun t : ℝ × ℝ ↦ F (circleMap p₀.1 r t.1, circleMap p₀.2 r t.2)) :=
    hcont_F.comp_continuous hmap_torus
      fun t ↦ ⟨circleMap_mem_sphere hr t.1, circleMap_mem_sphere hr t.2⟩
  have hkern_c : Continuous (fun t : ℝ × ℝ ↦
      ((circleMap p₀.1 r t.1 - p₀.1) / (circleMap p₀.1 r t.1 - p.1)) *
      ((circleMap p₀.2 r t.2 - p₀.2) / (circleMap p₀.2 r t.2 - p.2))) := by
    refine Continuous.mul ?_ ?_
    · exact ((continuous_circleMap p₀.1 r).comp continuous_fst |>.sub continuous_const).div
        (((continuous_circleMap p₀.1 r).comp continuous_fst).sub continuous_const)
        (fun t ↦ norm_pos_iff.mp (by linarith [hden1 t.1]))
    · exact ((continuous_circleMap p₀.2 r).comp continuous_snd |>.sub continuous_const).div
        (((continuous_circleMap p₀.2 r).comp continuous_snd).sub continuous_const)
        (fun t ↦ norm_pos_iff.mp (by linarith [hden2 t.2]))
  have hFp0_simp : F p₀ = Real.circleAverage
      (fun ζ₁ ↦ Real.circleAverage (fun ζ₂ ↦ F (ζ₁, ζ₂)) p₀.2 r) p₀.1 r := by
    rw [← hFp0]
    unfold cauchyPolydiscIntegral
    simp_rw [Real.circleAverage_def]
    congr 1
    refine intervalIntegral.integral_congr (fun θ₁ _ ↦ ?_)
    congr 1
    refine intervalIntegral.integral_congr (fun θ₂ _ ↦ ?_)
    have h1 : circleMap p₀.1 r θ₁ - p₀.1 ≠ 0 := by
      have : ‖circleMap p₀.1 r θ₁ - p₀.1‖ = r := by rw [norm_circleMap_sub, abs_of_pos hr]
      exact norm_pos_iff.mp (by linarith)
    have h2 : circleMap p₀.2 r θ₂ - p₀.2 ≠ 0 := by
      have : ‖circleMap p₀.2 r θ₂ - p₀.2‖ = r := by rw [norm_circleMap_sub, abs_of_pos hr]
      exact norm_pos_iff.mp (by linarith)
    rw [div_self h1, div_self h2, one_mul, one_mul]
  have hdiff : F p - F p₀ = Real.circleAverage
      (fun ζ₁ ↦ Real.circleAverage
        (fun ζ₂ ↦ ((((ζ₁ - p₀.1) / (ζ₁ - p.1)) * ((ζ₂ - p₀.2) / (ζ₂ - p.2))) - 1) * F (ζ₁, ζ₂))
        p₀.2 r)
      p₀.1 r := by
    rw [← hFp, hFp0_simp]
    unfold cauchyPolydiscIntegral
    rw [doubleCircleAverage_sub (hkern_c.mul hF_c) hF_c]
    simp_rw [sub_mul, one_mul]
  rw [hdiff]
  refine norm_circleAverage_le (fun θ₁ _ ↦ ?_)
  refine norm_circleAverage_le (fun θ₂ _ ↦ ?_)
  let ζ₁ := circleMap p₀.1 r θ₁
  let ζ₂ := circleMap p₀.2 r θ₂
  have hζ₁_norm : ‖ζ₁ - p₀.1‖ = r := by rw [norm_circleMap_sub, abs_of_pos hr]
  have hζ₂_norm : ‖ζ₂ - p₀.2‖ = r := by rw [norm_circleMap_sub, abs_of_pos hr]
  have hζ_ball : Metric.ball (ζ₁, ζ₂) r ⊆ Ω := by
    intro q hq
    apply hsub
    rw [Metric.mem_ball] at hq ⊢
    have hdist_ζ : dist (ζ₁, ζ₂) p₀ = r := by
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, hζ₁_norm, hζ₂_norm, max_self]
    calc dist q p₀ ≤ dist q (ζ₁, ζ₂) + dist (ζ₁, ζ₂) p₀ := dist_triangle _ _ _
      _ < r + r := by linarith
      _ = 2 * r := by ring
  have hF_bound : ‖F (ζ₁, ζ₂)‖ ≤ (Real.pi * r ^ 2)⁻¹ * ‖f‖ :=
    polydisc_L2_eval_bound hF hEq hr hζ_ball
  have hne1 : ζ₁ - p.1 ≠ 0 := norm_pos_iff.mp (by linarith [hden1 θ₁])
  have hne2 : ζ₂ - p.2 ≠ 0 := norm_pos_iff.mp (by linarith [hden2 θ₂])
  have hk_id : ((ζ₁ - p₀.1) / (ζ₁ - p.1)) * ((ζ₂ - p₀.2) / (ζ₂ - p.2)) - 1 =
      ((p.1 - p₀.1) * (ζ₂ - p₀.2) + (ζ₁ - p.1) * (p.2 - p₀.2)) /
        ((ζ₁ - p.1) * (ζ₂ - p.2)) := by
    field_simp [hne1, hne2]
    ring
  have hζ₁p_le : ‖ζ₁ - p.1‖ ≤ 3 / 2 * r := by
    have htri : ‖ζ₁ - p.1‖ ≤ ‖ζ₁ - p₀.1‖ + ‖p₀.1 - p.1‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (ζ₁ - p₀.1) (p₀.1 - p.1)
    rw [norm_sub_rev p₀.1 p.1] at htri
    linarith
  have hk_bound : ‖((ζ₁ - p₀.1) / (ζ₁ - p.1)) * ((ζ₂ - p₀.2) / (ζ₂ - p.2)) - 1‖ ≤
      (10 / r) * ‖p - p₀‖ := by
    rw [hk_id, norm_div, norm_mul]
    have hnum : ‖(p.1 - p₀.1) * (ζ₂ - p₀.2) + (ζ₁ - p.1) * (p.2 - p₀.2)‖ ≤
        5 / 2 * r * ‖p - p₀‖ := by
      have h1 := norm_add_le ((p.1 - p₀.1) * (ζ₂ - p₀.2)) ((ζ₁ - p.1) * (p.2 - p₀.2))
      rw [norm_mul, norm_mul, hζ₂_norm] at h1
      have ha : ‖p.1 - p₀.1‖ * r ≤ ‖p - p₀‖ * r := mul_le_mul_of_nonneg_right hp1_norm hr.le
      have hb : ‖ζ₁ - p.1‖ * ‖p.2 - p₀.2‖ ≤ (3 / 2 * r) * ‖p - p₀‖ :=
        mul_le_mul hζ₁p_le hp2_norm (norm_nonneg _) (by positivity)
      linarith
    have hden : (r / 2) * (r / 2) ≤ ‖ζ₁ - p.1‖ * ‖ζ₂ - p.2‖ :=
      mul_le_mul (hden1 θ₁) (hden2 θ₂) (by positivity) (by positivity)
    calc
      ‖(p.1 - p₀.1) * (ζ₂ - p₀.2) + (ζ₁ - p.1) * (p.2 - p₀.2)‖ /
          (‖ζ₁ - p.1‖ * ‖ζ₂ - p.2‖)
        ≤ (5 / 2 * r * ‖p - p₀‖) / ((r / 2) * (r / 2)) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = (10 / r) * ‖p - p₀‖ := by field_simp [hr.ne']; ring
  rw [norm_mul]
  calc
    ‖((ζ₁ - p₀.1) / (ζ₁ - p.1)) * ((ζ₂ - p₀.2) / (ζ₂ - p.2)) - 1‖ * ‖F (ζ₁, ζ₂)‖
      ≤ ((10 / r) * ‖p - p₀‖) * ((Real.pi * r ^ 2)⁻¹ * ‖f‖) :=
        mul_le_mul hk_bound hF_bound (norm_nonneg _) (by positivity)
    _ = (10 / (Real.pi * r ^ 3)) * ‖p - p₀‖ * ‖f‖ := by
        field_simp [hr.ne', Real.pi_pos.ne']

end TruthMines.LuQiKengBergmanZeros
