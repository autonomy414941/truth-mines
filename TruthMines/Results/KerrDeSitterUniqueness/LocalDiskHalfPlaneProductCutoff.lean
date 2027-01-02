/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfPlaneRepresentation
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfPlaneCancellationKernel
import Mathlib.Tactic

/-! # The true product cutoff for half-plane cancellation

The cutoff is one near the evaluation window and zero outside
the larger disk. The normal cutoff derivative vanishes in the
thin collar, where only the tangential Green derivative has the
inward-height factor.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

def halfPlaneWindowRamp (R:ℝ)(t:ℝ):ℝ :=
  Real.smoothTransition (((R/3)^2-t^2)/((R/3)^2-(R/4)^2))

def halfPlaneWindowCutoff (R:ℝ)(y:Plane):ℝ :=
  halfPlaneWindowRamp R (y 0)*halfPlaneWindowRamp R (y 1)

private theorem ramp_denom_pos {R:ℝ}(hR:0<R):0<(R/3)^2-(R/4)^2:=by nlinarith

theorem halfPlaneWindowRamp_smooth (R:ℝ):ContDiff ℝ ∞ (halfPlaneWindowRamp R):=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)

theorem halfPlaneWindowRamp_range (R t:ℝ):
    0≤halfPlaneWindowRamp R t ∧ halfPlaneWindowRamp R t≤1:=
  ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem halfPlaneWindowRamp_one {R t:ℝ}(hR:0<R)(ht:|t|≤R/4):
    halfPlaneWindowRamp R t=1:=by
  unfold halfPlaneWindowRamp
  apply Real.smoothTransition.one_of_one_le
  apply (le_div_iff₀ (ramp_denom_pos hR)).mpr
  have H:=((sq_le_sq₀ (abs_nonneg t) (by positivity:R/4≥0)).mpr ht)
  rw [sq_abs] at H
  linarith

theorem halfPlaneWindowRamp_zero {R t:ℝ}(hR:0<R)(ht:R/3≤|t|):
    halfPlaneWindowRamp R t=0:=by
  unfold halfPlaneWindowRamp
  apply Real.smoothTransition.zero_of_nonpos
  have H:=((sq_le_sq₀ (by positivity:R/3≥0) (abs_nonneg t)).mpr ht)
  rw [sq_abs] at H
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (ramp_denom_pos hR).le

theorem halfPlaneWindowCutoff_smooth (R:ℝ):ContDiff ℝ ∞ (halfPlaneWindowCutoff R):=
  ((halfPlaneWindowRamp_smooth R).comp (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).contDiff).mul
    ((halfPlaneWindowRamp_smooth R).comp (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff)

theorem halfPlaneWindowCutoff_range (R:ℝ)(y:Plane):
    0≤halfPlaneWindowCutoff R y ∧ halfPlaneWindowCutoff R y≤1:=by
  unfold halfPlaneWindowCutoff
  obtain ⟨h0,h1⟩:=halfPlaneWindowRamp_range R (y 0)
  obtain ⟨h2,h3⟩:=halfPlaneWindowRamp_range R (y 1)
  exact ⟨mul_nonneg h0 h2,(mul_le_mul h1 h3 h2 zero_le_one).trans_eq (one_mul _)⟩

private theorem coord_abs_le (y:Plane)(i:Fin 2):|y i|≤‖y‖:=by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le y i

theorem halfPlaneWindowCutoff_one {R:ℝ}(hR:0<R){y:Plane}(hy:y∈ball 0 (R/4)):
    halfPlaneWindowCutoff R y=1:=by
  have hn:=mem_ball_zero_iff.mp hy
  unfold halfPlaneWindowCutoff
  rw [halfPlaneWindowRamp_one hR ((coord_abs_le y 0).trans hn.le),
    halfPlaneWindowRamp_one hR ((coord_abs_le y 1).trans hn.le),one_mul]

theorem halfPlaneWindowCutoff_support {R:ℝ}(hR:0<R):
    tsupport (halfPlaneWindowCutoff R)⊆ball 0 R:=by
  have H:tsupport (halfPlaneWindowCutoff R)⊆closedBall 0 (R/2):=by
    apply closure_minimal _ isClosed_closedBall
    intro y hy
    have hz:halfPlaneWindowCutoff R y≠0:=hy
    have h0:|y 0|<R/3:=by
      by_contra H
      exact hz (by unfold halfPlaneWindowCutoff;rw [halfPlaneWindowRamp_zero hR (le_of_not_gt H),zero_mul])
    have h1:|y 1|<R/3:=by
      by_contra H
      exact hz (by unfold halfPlaneWindowCutoff;rw [halfPlaneWindowRamp_zero hR (le_of_not_gt H),mul_zero])
    have h00:(y 0)^2≤(R/3)^2:=by
      have J:=(sq_le_sq₀ (abs_nonneg (y 0)) (by positivity:R/3≥0)).mpr h0.le
      simpa using J
    have h11:(y 1)^2≤(R/3)^2:=by
      have J:=(sq_le_sq₀ (abs_nonneg (y 1)) (by positivity:R/3≥0)).mpr h1.le
      simpa using J
    rw [mem_closedBall,dist_zero_right,←sq_le_sq₀ (norm_nonneg _) (by positivity:R/2≥0),
      EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    nlinarith only [h00,h11,sq_pos_of_pos hR]
  exact H.trans (closedBall_subset_ball (by linarith))

theorem halfPlaneWindowCutoff_derivatives_zero {R:ℝ}(hR:0<R){y:Plane}(hy:y∈ball 0 (R/4)):
    (∀i:Fin 2,partialDeriv i (halfPlaneWindowCutoff R) y=0) ∧
      Laplacian.laplacian (halfPlaneWindowCutoff R) y=0:=by
  have E:halfPlaneWindowCutoff R=ᶠ[𝓝 y]fun _=>1:=by
    filter_upwards [isOpen_ball.mem_nhds hy] with w hw
    exact halfPlaneWindowCutoff_one hR hw
  refine ⟨fun i=>?_,?_⟩
  · unfold partialDeriv
    rw [E.fderiv_eq]
    simp
  · rw [(InnerProductSpace.laplacian_congr_nhds E).eq_of_nhds,InnerProductSpace.laplacian_const]
    rfl

/-- No normal cutoff derivative reaches the axis. -/
theorem halfPlaneWindowCutoff_normal_zero {R:ℝ}(hR:0<R){y:Plane}(hy:|y 1|<R/4):
    partialDeriv 1 (halfPlaneWindowCutoff R) y=0:=by
  have hOpen:IsOpen {w : Plane | |w 1| < R/4}:=
    isOpen_lt ((EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).continuous.abs) continuous_const
  have E:halfPlaneWindowCutoff R=ᶠ[𝓝 y]fun w=>halfPlaneWindowRamp R (w 0):=by
    filter_upwards [hOpen.mem_nhds hy] with w hw
    unfold halfPlaneWindowCutoff
    rw [halfPlaneWindowRamp_one hR (show |w 1|≤R/4 from (show |w 1|<R/4 from hw).le),mul_one]
  unfold partialDeriv
  rw [E.fderiv_eq]
  have h:HasDerivAt (halfPlaneWindowRamp R) (deriv (halfPlaneWindowRamp R) (y 0)) (y 0):=
    ((halfPlaneWindowRamp_smooth R).differentiable (by simp) _).hasDerivAt
  change fderiv ℝ (halfPlaneWindowRamp R ∘ (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2))) y (stdBasis 1)=0
  rw [(h.comp_hasFDerivAt y (EuclideanSpace.proj (𝕜:=ℝ) (0:Fin 2)).hasFDerivAt).fderiv]
  simp [stdBasis]

def halfPlaneWindowCommutator (R:ℝ)(z y:Plane):ℝ :=
  flatHalfPlaneGreen z y*Laplacian.laplacian (halfPlaneWindowCutoff R) y+
    2*(partialDeriv 0 (flatHalfPlaneGreen z) y*partialDeriv 0 (halfPlaneWindowCutoff R) y+
       partialDeriv 1 (flatHalfPlaneGreen z) y*partialDeriv 1 (halfPlaneWindowCutoff R) y)

/-- All cutoff errors carry the source height, without a false
height bound for the full Green gradient. -/
theorem halfPlaneWindowCommutator_bound {R:ℝ}(hR:0<R):
    ∃A≥0,∀z∈flatUpperHalfDisk (R/8),∀y∈flatUpperHalfDisk R,
      |halfPlaneWindowCommutator R z y|≤A*y 1:=by
  let χ:=halfPlaneWindowCutoff R
  have hs:=halfPlaneWindowCutoff_smooth R
  obtain ⟨M0,hM0⟩:∃M:ℝ,∀y∈closedBall (0:Plane) R,‖partialDeriv 0 χ y‖≤M:=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn (partialDeriv_smooth hs 0).continuous.continuousOn
  obtain ⟨M1,hM1⟩:∃M:ℝ,∀y∈closedBall (0:Plane) R,‖partialDeriv 1 χ y‖≤M:=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn (partialDeriv_smooth hs 1).continuous.continuousOn
  obtain ⟨M2,hM2⟩:∃M:ℝ,∀y∈closedBall (0:Plane) R,‖Laplacian.laplacian χ y‖≤M:=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn (laplacian_continuous hs).continuousOn
  let C:=max 0 (max M0 (max M1 M2))
  let a:=R/8
  have ha:0<a:=by dsimp [a];positivity
  let A:=C*(1/(Real.pi*a)+2*(2*R/(Real.pi*a^3)+4/(Real.pi*a*R)))
  refine ⟨A,by dsimp [A,C];positivity,?_⟩
  intro z hz y hy
  have hzR:z 1≤R:=(le_abs_self _).trans ((coord_abs_le z 1).trans
    ((mem_ball_zero_iff.mp hz.1).le.trans (by linarith)))
  have hy0:0<y 1:=hy.2
  have hb0:|partialDeriv 0 χ y|≤C:=by
    rw [←Real.norm_eq_abs]
    exact (hM0 y (ball_subset_closedBall hy.1)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have hb1:|partialDeriv 1 χ y|≤C:=by
    rw [←Real.norm_eq_abs]
    exact (hM1 y (ball_subset_closedBall hy.1)).trans
      ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hb2:|Laplacian.laplacian χ y|≤C:=by
    rw [←Real.norm_eq_abs]
    exact (hM2 y (ball_subset_closedBall hy.1)).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  by_cases hsep:a≤‖z-y‖
  · obtain ⟨h0,h1⟩:=flatHalfPlaneGreen_partial_separated ha hR hz.2 hzR hy0.le hsep
    obtain ⟨hGn,hG⟩:=flatHalfPlaneGreen_height_bound hz.2.le hy0.le
    have gB:flatHalfPlaneGreen z y≤y 1/(Real.pi*a):=
      hG.trans (div_le_div_of_nonneg_left hy0.le (by positivity)
        (mul_le_mul_of_nonneg_left hsep Real.pi_pos.le))
    have H0:|partialDeriv 0 (flatHalfPlaneGreen z) y*partialDeriv 0 χ y|≤
        (2*R/(Real.pi*a^3))*y 1*C:=by
      rw [abs_mul]
      exact mul_le_mul h0 hb0 (abs_nonneg _) (by positivity)
    have H1:|partialDeriv 1 (flatHalfPlaneGreen z) y*partialDeriv 1 χ y|≤
        (4/(Real.pi*a*R))*y 1*C:=by
      by_cases h:|y 1|<R/4
      · rw [show partialDeriv 1 χ y=0 from halfPlaneWindowCutoff_normal_zero hR h,mul_zero,abs_zero]
        positivity
      · have hY:R/4≤y 1:=by simpa [abs_of_pos hy0] using le_of_not_gt h
        have hN:1/(Real.pi*a)≤(4/(Real.pi*a*R))*y 1:=by
          calc
            _=(4/(Real.pi*a*R))*(R/4):=by field_simp [Real.pi_ne_zero,ha.ne',hR.ne']
            _≤_:=mul_le_mul_of_nonneg_left hY (by positivity)
        rw [abs_mul]
        exact mul_le_mul (h1.trans hN) hb1 (abs_nonneg _) (by positivity)
    have H2:|flatHalfPlaneGreen z y*Laplacian.laplacian χ y|≤(y 1/(Real.pi*a))*C:=by
      rw [abs_mul,abs_of_nonneg hGn]
      exact mul_le_mul gB hb2 (abs_nonneg _) (by positivity)
    unfold halfPlaneWindowCommutator
    change |flatHalfPlaneGreen z y*Laplacian.laplacian χ y+
      2*(partialDeriv 0 (flatHalfPlaneGreen z) y*partialDeriv 0 χ y+
       partialDeriv 1 (flatHalfPlaneGreen z) y*partialDeriv 1 χ y)|≤_
    calc
      _≤|flatHalfPlaneGreen z y*Laplacian.laplacian χ y|+
          |2*(partialDeriv 0 (flatHalfPlaneGreen z) y*partialDeriv 0 χ y+
              partialDeriv 1 (flatHalfPlaneGreen z) y*partialDeriv 1 χ y)|:=abs_add_le _ _
      _≤(y 1/(Real.pi*a))*C+2*((2*R/(Real.pi*a^3))*y 1*C+(4/(Real.pi*a*R))*y 1*C):=by
        rw [abs_mul] at H2
        simp only [abs_mul,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
        exact add_le_add H2 (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add H0 H1)) (by norm_num))
      _=A*y 1:=by unfold A;ring
  · have hyn:y∈ball 0 (R/4):=by
      rw [mem_ball_zero_iff]
      have hd:‖y-z‖<a:=by rw [norm_sub_rev];exact lt_of_not_ge hsep
      have hn:=mem_ball_zero_iff.mp hz.1
      have H':‖y‖≤‖y-z‖+‖z‖:=by
        have HH:=norm_add_le (y-z) z
        simpa using HH
      dsimp [a] at hd
      linarith
    obtain ⟨hD,hL⟩:=halfPlaneWindowCutoff_derivatives_zero hR hyn
    simp only [halfPlaneWindowCommutator,hD,hL,mul_zero,add_zero,abs_zero]
    dsimp [A,C]
    positivity

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
