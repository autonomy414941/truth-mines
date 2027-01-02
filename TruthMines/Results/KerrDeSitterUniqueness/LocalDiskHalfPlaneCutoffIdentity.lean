/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfPlaneProductCutoff
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfPlaneCancellationKernel
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfPlaneRegularMassLimit
import Mathlib.Tactic

/-! # Green identity with the true window cutoff

Integration by parts moves the first derivative of the field
onto the separated Green kernel. The actual product cutoff
vanishes around both logarithmic poles in this commutator,
so the classical half-disk divergence theorem applies.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal Interval
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Topology.BrouwerDegree
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem green_smooth_outside_inner {R:ℝ}(hR:0<R){z y:Plane}
    (hz:z∈flatUpperHalfDisk (R/8))(hy:y∉ball 0 (R/4)):
    ContDiffAt ℝ ∞ (flatHalfPlaneGreen z) y:=by
  let z':Plane:=microscopicEuclidean (z 0,-z 1)
  have hz'n:‖z'‖=‖z‖:=by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two,Fin.sum_univ_two]
    change (z 0)^2+(-z 1)^2=(z 0)^2+(z 1)^2
    ring
  have hn:‖z‖<R/8:=mem_ball_zero_iff.mp hz.1
  have hzne:y≠z:=by
    intro e;subst y
    exact hy (mem_ball_zero_iff.mpr (by linarith))
  have hz'ne:y≠z':=by
    intro e;apply hy
    rw [e,mem_ball_zero_iff,hz'n]
    linarith
  have hd:=sq_dist_pos hzne
  have hr:0<halfGreenSq (z 0) (-z 1) y:=sq_dist_pos hz'ne
  apply ContDiffAt.congr_of_eventuallyEq ?_ (flatGreen_log_germ hd hr)
  exact contDiffAt_const.mul
    ((((halfGreenSq_smooth (z 0) (-z 1)).contDiffAt).log hr.ne').sub
      (((halfGreenSq_smooth (z 0) (z 1)).contDiffAt).log hd.ne'))

/-- Multiplying by a smooth factor vanishing in the inner disk
removes both singularities, for G and for each actual partial. -/
private theorem green_smooth_product {R:ℝ}(hR:0<R){z:Plane}
    (hz:z∈flatUpperHalfDisk (R/8)){v:Plane→ℝ}(hv:ContDiff ℝ ∞ v)
    (hzero:∀y∈ball 0 (R/4),v y=0):
    ContDiff ℝ ∞ (fun y=>flatHalfPlaneGreen z y*v y) ∧
       ∀i:Fin 2,ContDiff ℝ ∞ (fun y=>partialDeriv i (flatHalfPlaneGreen z) y*v y):=by
  constructor
  · rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy:y∈ball 0 (R/4)
    · refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hy] with w hw
      simp [hzero w hw]
    · exact (green_smooth_outside_inner hR hz hy).mul hv.contDiffAt
  · intro i
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy:y∈ball 0 (R/4)
    · refine (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hy] with w hw
      simp [hzero w hw]
    · exact (((green_smooth_outside_inner hR hz hy).fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).mul hv.contDiffAt

private theorem laplacian_sum_partial {f:Plane→ℝ}(hf:ContDiff ℝ ∞ f)(x:Plane):
    Laplacian.laplacian f x=∑i:Fin 2,partialDeriv i (partialDeriv i f) x:=by
  rw [←divergence_planarGradient hf x,
    coordDiv_eq_sum_partial ((planarGradient_smooth hf).differentiable (by simp) x)]
  rfl

private theorem planar_laplacian_product {f g:Plane→ℝ}(hf:ContDiff ℝ ∞ f)(hg:ContDiff ℝ ∞ g)(x:Plane):
    Laplacian.laplacian (fun y=>f y*g y) x=
      f x*Laplacian.laplacian g x+g x*Laplacian.laplacian f x+
        2*(partialDeriv 0 f x*partialDeriv 0 g x+partialDeriv 1 f x*partialDeriv 1 g x):=by
  have E(i:Fin 2):partialDeriv i (fun y=>f y*g y)=
      fun y=>partialDeriv i f y*g y+f y*partialDeriv i g y:=
    funext fun y=>partialDeriv_mul (hf.differentiable (by simp) y) (hg.differentiable (by simp) y)
  rw [laplacian_sum_partial (hf.mul hg),laplacian_sum_partial hf,laplacian_sum_partial hg]
  simp only [Fin.sum_univ_two]
  simp_rw [E,partialDeriv_add (((partialDeriv_smooth hf _).mul hg).differentiable (by simp) x)
      ((hf.mul (partialDeriv_smooth hg _)).differentiable (by simp) x),
    partialDeriv_mul ((partialDeriv_smooth hf _).differentiable (by simp) x) (hg.differentiable (by simp) x),
    partialDeriv_mul (hf.differentiable (by simp) x) ((partialDeriv_smooth hg _).differentiable (by simp) x)]
  ring

/-- Integrability of the genuine logarithmic kernel times a
continuous local source. -/
theorem flatHalfPlaneGreen_mul_continuous_integrableOn {R:ℝ}(hR:0<R)
    {z:Plane}(hz:z∈flatUpperHalfDisk R){f:Plane→ℝ}(hf:Continuous f):
    IntegrableOn (fun y=>flatHalfPlaneGreen z y*f y) (flatUpperHalfDisk R):=by
  let D:=flatUpperHalfDisk R
  have hm:MeasurableSet D:=flatUpperHalfDisk_measurable R
  obtain ⟨M,hM⟩:∃M:ℝ,∀y∈closedBall (0:Plane) R,‖f y‖≤M:=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn hf.continuousOn
  let C:=max M 0
  let F:Plane→ℝ:=fun y=>(C/(2*Real.pi))*(1+diskLog (2*R) (y-z))
  have hFi:IntegrableOn F (ball z (2*R)):=by
    have hi:IntegrableOn (fun y=>diskLog (2*R) (y-z)) (ball z (2*R)):=
      integrableOn_ball_translate (diskLog_integrableOn (by positivity))
    exact ((integrableOn_const (C:=(1:ℝ)) measure_ball_lt_top.ne).add hi).const_mul _
  apply (hFi.mono_set (upperHalfDisk_subset_center_ball hz)).mono' ?_ ?_
  · have hg:Measurable (flatHalfPlaneGreen z):=by unfold flatHalfPlaneGreen;fun_prop
    exact (hg.mul hf.measurable).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem hm] with y hy
    have h0:0≤flatHalfPlaneGreen z y:=(flatHalfPlaneGreen_height_bound hz.2.le hy.2.le).1
    rw [norm_mul,Real.norm_of_nonneg h0]
    calc
      _≤((1/(2*Real.pi))*(1+diskLog (2*R) (y-z)))*C:=
        mul_le_mul (flatHalfPlaneGreen_log_bound hR hz hy)
          ((hM y (ball_subset_closedBall hy.1)).trans (le_max_left _ _)) (norm_nonneg _)
          (h0.trans (flatHalfPlaneGreen_log_bound hR hz hy))
      _=F y:=by unfold F;ring

private theorem windowCutoff_higher_smooth_product {R:ℝ}(hR:0<R){z:Plane}
    (hz:z∈flatUpperHalfDisk (R/8)):
    Continuous (fun y=>flatHalfPlaneGreen z y*Laplacian.laplacian (halfPlaneWindowCutoff R) y) ∧
    ∀i:Fin 2,ContDiff ℝ ∞ (fun y=>flatHalfPlaneGreen z y*partialDeriv i (halfPlaneWindowCutoff R) y) ∧
        ContDiff ℝ ∞ (fun y=>partialDeriv i (flatHalfPlaneGreen z) y*partialDeriv i (halfPlaneWindowCutoff R) y):=by
  have hs:=halfPlaneWindowCutoff_smooth R
  have hl:ContDiff ℝ ∞ (Laplacian.laplacian (halfPlaneWindowCutoff R)):=by
    rw [show Laplacian.laplacian (halfPlaneWindowCutoff R)=fun y=>∑i:Fin 2,
      partialDeriv i (partialDeriv i (halfPlaneWindowCutoff R)) y from funext (laplacian_sum_partial hs)]
    simp only [Fin.sum_univ_two]
    exact (partialDeriv_smooth (partialDeriv_smooth hs 0) 0).add
      (partialDeriv_smooth (partialDeriv_smooth hs 1) 1)
  refine ⟨(green_smooth_product hR hz hl (fun y hy=>(halfPlaneWindowCutoff_derivatives_zero hR hy).2)).1.continuous,?_⟩
  intro i
  obtain ⟨h1,h2⟩:=green_smooth_product hR hz (partialDeriv_smooth hs i)
    (fun y hy=>(halfPlaneWindowCutoff_derivatives_zero hR hy).1 i)
  exact ⟨h1,h2 i⟩

/-- The classical compact cutoff identity after moving the derivative
of the field by an actual divergence theorem. -/
theorem halfPlaneWindowCutoff_identity {R:ℝ}(hR:0<R)
    {u:Plane→ℝ}(hu:ContDiff ℝ ∞ u){z:Plane}(hz:z∈flatUpperHalfDisk (R/8)):
    u z=(∫t in -R..R,halfPlaneWindowCutoff R (microscopicEuclidean (t,0))*
          u (microscopicEuclidean (t,0))*flatBoundaryGreen z t)-
      (∫y in flatUpperHalfDisk R,halfPlaneWindowCutoff R y*flatHalfPlaneGreen z y*Laplacian.laplacian u y)+
      ∫y in flatUpperHalfDisk R,u y*halfPlaneWindowCommutator R z y:=by
  let χ:=halfPlaneWindowCutoff R
  let G:=flatHalfPlaneGreen z
  let D:=flatUpperHalfDisk R
  let U:Plane→ℝ:=fun y=>χ y*u y
  have hc:=halfPlaneWindowCutoff_smooth R
  have hU:ContDiff ℝ ∞ U:=hc.mul hu
  have hUs:tsupport U⊆ball 0 R:=by
    apply Subset.trans _ (halfPlaneWindowCutoff_support hR)
    apply closure_minimal _ isClosed_closure
    intro y hy
    exact subset_tsupport χ (by
      intro h0
      apply hy
      simp [U,h0])
  have hzD:z∈D:=⟨mem_ball.mpr ((mem_ball.mp hz.1).trans (by linarith)),hz.2⟩
  have hzI:z∈ball 0 (R/4):=mem_ball.mpr ((mem_ball.mp hz.1).trans (by linarith))
  have hrep:=flatHalfPlaneGreen_representation hR hU hUs hzD
  have hχz:χ z=1:=halfPlaneWindowCutoff_one hR hzI
  change χ z*u z=_ at hrep
  rw [hχz,one_mul] at hrep
  obtain ⟨hGL,hGD⟩:=windowCutoff_higher_smooth_product hR hz
  let A:Plane→ℝ:=fun y=>u y*(G y*Laplacian.laplacian χ y)
  let B:Plane→ℝ:=fun y=>u y*(partialDeriv 0 G y*partialDeriv 0 χ y+
                          partialDeriv 1 G y*partialDeriv 1 χ y)
  let C:Plane→ℝ:=fun y=>partialDeriv 0 u y*(G y*partialDeriv 0 χ y)+
                          partialDeriv 1 u y*(G y*partialDeriv 1 χ y)
  let E:Plane→ℝ:=fun y=>χ y*G y*Laplacian.laplacian u y
  have hAc:Continuous A:=hu.continuous.mul hGL
  have hBc:Continuous B:=hu.continuous.mul ((hGD 0).2.continuous.add (hGD 1).2.continuous)
  have hCc:Continuous C:=((partialDeriv_smooth hu 0).continuous.mul (hGD 0).1.continuous).add
    ((partialDeriv_smooth hu 1).continuous.mul (hGD 1).1.continuous)
  have intCont {f:Plane→ℝ}(hf:Continuous f):IntegrableOn f D:=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      (fun _ hy=>ball_subset_closedBall hy.1)
  have hAi:=intCont hAc
  have hBi:=intCont hBc
  have hCi:=intCont hCc
  have hEi:IntegrableOn E D:=by
    have H:=flatHalfPlaneGreen_mul_continuous_integrableOn hR hzD
      (hc.continuous.mul (laplacian_continuous hu))
    refine H.congr ?_
    filter_upwards with y
    change G y*(χ y*Laplacian.laplacian u y)=χ y*G y*Laplacian.laplacian u y
    ring
  let W:Plane→Plane:=fun y=>(G y*u y) • planarGradient χ y
  have hW:ContDiff ℝ ∞ W:=by
    have H:(fun y=>WithLp.toLp 2 (fun i:Fin 2=>u y*(G y*partialDeriv i χ y)))=W:=by
      funext y;ext i;change u y*(G y*partialDeriv i χ y)=G y*u y*partialDeriv i χ y;ring
    rw [←H]
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2=>ℝ)).symm.contDiff.comp
    exact contDiff_pi.mpr fun i=>hu.mul (hGD i).1
  have hdiv:divergence W=fun y=>A y+B y+C y:=by
    funext y
    by_cases hy:y∈ball 0 (R/4)
    · have Ew:W=ᶠ[𝓝 y]fun _=>0:=by
        filter_upwards [isOpen_ball.mem_nhds hy] with w hw
        ext i
        change G w*u w*partialDeriv i χ w=_
        rw [show partialDeriv i χ w=0 from (halfPlaneWindowCutoff_derivatives_zero hR hw).1 i]
        simp
      have H:coordDiv W y=0:=by
        rw [coordDiv_eq_sum_partial (hW.differentiable (by simp) y)]
        apply Finset.sum_eq_zero
        intro i _
        have E:(fun w=>W w i)=ᶠ[𝓝 y]fun _=>0:=Ew.mono fun w hw=>by simp [hw]
        unfold partialDeriv
        rw [E.fderiv_eq]
        simp
      obtain ⟨hD,hL⟩:=halfPlaneWindowCutoff_derivatives_zero hR hy
      change coordDiv W y=_
      simp [H,A,B,C,χ,hD,hL]
    · have hG:=green_smooth_outside_inner hR hz hy
      change coordDiv W y=_
      rw [coordDiv_eq_sum_partial (hW.differentiable (by simp) y)]
      have J(i:Fin 2):partialDeriv i (fun w=>W w i) y=
          (G y*u y)*partialDeriv i (partialDeriv i χ) y+
            (partialDeriv i G y*u y+G y*partialDeriv i u y)*partialDeriv i χ y:=by
        change partialDeriv i (fun w=>(G w*u w)*partialDeriv i χ w) y=_
        have hg':DifferentiableAt ℝ G y:=hG.differentiableAt (by simp)
        have hgu:DifferentiableAt ℝ (fun w=>G w*u w) y:=hg'.mul (hu.differentiable (by simp) y)
        have hχi:DifferentiableAt ℝ (partialDeriv i χ) y:=(partialDeriv_smooth hc i).differentiable (by simp) y
        rw [partialDeriv_mul hgu hχi,partialDeriv_mul hg' (hu.differentiable (by simp) y)]
        ring
      rw [Fin.sum_univ_two,J,J]
      unfold A B C
      rw [laplacian_sum_partial hc,Fin.sum_univ_two]
      ring
  have hFlux:=integral_halfDisk_div_eq_flux W hW hR
  change (∫y in D,divergence W y)=_ at hFlux
  rw [hdiv] at hFlux
  have hAB:IntegrableOn (fun y=>A y+B y) D:=hAi.add hBi
  rw [integral_add hAB hCi,integral_add hAi hBi] at hFlux
  have hArc:(fun w:UnitSphere 2=>∑i:Fin 2,W (R•(w:Plane)) i*w.val i)=fun _=>0:=by
    funext w
    have hn:‖R•(w:Plane)‖=R:=by rw [norm_smul,unitSphere_norm,Real.norm_eq_abs,abs_of_pos hR,mul_one]
    have hnot:R•(w:Plane)∉tsupport χ:=by
      intro h
      have H:=mem_ball_zero_iff.mp (halfPlaneWindowCutoff_support hR h)
      rw [hn] at H
      exact lt_irrefl _ H
    have hD:planarGradient χ (R•(w:Plane))=0:=by
      ext i
      change partialDeriv i χ (R•(w:Plane))=_
      unfold partialDeriv
      rw [fderiv_of_notMem_tsupport ℝ hnot]
      rfl
    simp [W,hD]
  have hDiam:(fun t:ℝ=>W (microscopicEuclidean (t,0)) 1)=fun _=>0:=by
    funext t
    have H:G (microscopicEuclidean (t,0))=0:=
      (flatHalfPlaneGreen_boundary_partial hz.2 (y:=microscopicEuclidean (t,0)) rfl).1
    simp [W,H]
  rw [hArc,hDiam] at hFlux
  simp only [integral_zero,mul_zero,intervalIntegral.integral_zero,sub_zero] at hFlux
  have hLap(y:Plane):G y*Laplacian.laplacian U y=E y+A y+2*C y:=by
    rw [planar_laplacian_product hc hu]
    unfold E A C
    ring
  have Hcomm(y:Plane):u y*halfPlaneWindowCommutator R z y=A y+2*B y:=by
    unfold halfPlaneWindowCommutator A B G χ
    ring
  change u z=(∫t in -R..R,χ (microscopicEuclidean (t,0))*u (microscopicEuclidean (t,0))*flatBoundaryGreen z t)-
    (∫y in D,G y*Laplacian.laplacian U y) at hrep
  simp_rw [hLap] at hrep
  simp_rw [Hcomm]
  have hEA:IntegrableOn (fun y=>E y+A y) D:=hEi.add hAi
  have hC2:IntegrableOn (fun y=>2*C y) D:=hCi.const_mul _
  have hB2:IntegrableOn (fun y=>2*B y) D:=hBi.const_mul _
  rw [integral_add hEA hC2,integral_add hEi hAi,integral_const_mul] at hrep
  rw [integral_add hAi hB2,integral_const_mul]
  change u z=(∫t in -R..R,χ (microscopicEuclidean (t,0))*u (microscopicEuclidean (t,0))*flatBoundaryGreen z t)-
    (∫y in D,E y)+((∫y in D,A y)+2*∫y in D,B y)
  change u z=(∫t in -R..R,χ (microscopicEuclidean (t,0))*u (microscopicEuclidean (t,0))*flatBoundaryGreen z t)-
    (((∫y in D,E y)+(∫y in D,A y))+2*∫y in D,C y) at hrep
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
