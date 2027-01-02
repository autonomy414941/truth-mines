/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfPlaneRegularMassLimit
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMicroscopicQPeriodizationGeometry
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfPlaneCancellationKernel
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHalfPlaneRegularMassLimit
import Mathlib.Tactic

/-! # Actual compact half-plane Green identity with boundary data

The smooth reflected logarithms satisfy the half-disk divergence
identity. Their true approximate masses and dominated convergence
give the classical Green formula, including the nonzero Poisson
boundary term. No Green representation is an input.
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

def regularBoundaryGreen (e:ℝ)(z:Plane)(t:ℝ):ℝ :=
  z 1/(Real.pi*((t-z 0)^2+(z 1)^2+e^2))

def flatBoundaryGreen (z:Plane)(t:ℝ):ℝ := regularBoundaryGreen 0 z t

private theorem regularGreen_boundary_line {e:ℝ}(he:0<e)(z:Plane)(t:ℝ):
    regularHalfPlaneGreen e z (microscopicEuclidean (t,0))=0 ∧
    partialDeriv 1 (regularHalfPlaneGreen e z) (microscopicEuclidean (t,0))=
      regularBoundaryGreen e z t:=by
  exact regularHalfPlaneGreen_boundary he z (y:=microscopicEuclidean (t,0)) rfl

private theorem greenFlux_divergence {u g:Plane→ℝ}(hu:ContDiff ℝ ∞ u)(hg:ContDiff ℝ ∞ g)(y:Plane):
    divergence (fun w=>u w • planarGradient g w-g w • planarGradient u w) y=
      u y*Laplacian.laplacian g y-g y*Laplacian.laplacian u y:=by
  let V:Plane→Plane:=fun w=>u w • planarGradient g w-g w • planarGradient u w
  have hV:ContDiff ℝ ∞ V:=(hu.smul (planarGradient_smooth hg)).sub (hg.smul (planarGradient_smooth hu))
  change coordDiv V y=_
  rw [coordDiv_eq_sum_partial (hV.differentiable (by simp) y),
    ←divergence_planarGradient hg y,←divergence_planarGradient hu y,
    coordDiv_eq_sum_partial ((planarGradient_smooth hg).differentiable (by simp) y),
    coordDiv_eq_sum_partial ((planarGradient_smooth hu).differentiable (by simp) y)]
  have E(i:Fin 2):partialDeriv i (fun w=>V w i) y=
      u y*partialDeriv i (partialDeriv i g) y-g y*partialDeriv i (partialDeriv i u) y:=by
    have H:(fun w=>V w i)=fun w=>u w*partialDeriv i g w-g w*partialDeriv i u w:=by
      funext w
      rfl
    rw [H,partialDeriv_sub ((hu.mul (partialDeriv_smooth hg i)).differentiable (by simp) y)
      ((hg.mul (partialDeriv_smooth hu i)).differentiable (by simp) y),
      partialDeriv_mul (hu.differentiable (by simp) y) ((partialDeriv_smooth hg i).differentiable (by simp) y),
      partialDeriv_mul (hg.differentiable (by simp) y) ((partialDeriv_smooth hu i).differentiable (by simp) y)]
    ring
  simp_rw [E]
  rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum]
  rfl

/-- Green's identity on the true upper half-disk, at a positive
regularization radius. The semicircle contributes zero because the
actual cutoff function has support strictly inside the disk. -/
theorem regularHalfPlaneGreen_identity {R e:ℝ}(hR:0<R)(he:0<e)
    {u:Plane→ℝ}(hu:ContDiff ℝ ∞ u)(hsupp:tsupport u⊆ball 0 R)(z:Plane):
    (∫ y in flatUpperHalfDisk R,u y*Laplacian.laplacian (regularHalfPlaneGreen e z) y)-
      (∫ y in flatUpperHalfDisk R,regularHalfPlaneGreen e z y*Laplacian.laplacian u y)=
      -(∫ t in -R..R,u (microscopicEuclidean (t,0))*regularBoundaryGreen e z t):=by
  let g:=regularHalfPlaneGreen e z
  have hg:ContDiff ℝ ∞ g:=regularHalfPlaneGreen_smooth he z
  let V:Plane→Plane:=fun w=>u w • planarGradient g w-g w • planarGradient u w
  have hV:ContDiff ℝ ∞ V:=(hu.smul (planarGradient_smooth hg)).sub (hg.smul (planarGradient_smooth hu))
  have hdiv:divergence V=fun y=>u y*Laplacian.laplacian g y-g y*Laplacian.laplacian u y:=
    funext (greenFlux_divergence hu hg)
  have hI₁:IntegrableOn (fun y=>u y*Laplacian.laplacian g y) (flatUpperHalfDisk R):=
    ((hu.continuous.mul (laplacian_continuous hg)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set (fun _ hy=>ball_subset_closedBall hy.1)
  have hI₂:IntegrableOn (fun y=>g y*Laplacian.laplacian u y) (flatUpperHalfDisk R):=
    ((hg.continuous.mul (laplacian_continuous hu)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set (fun _ hy=>ball_subset_closedBall hy.1)
  have H:=integral_halfDisk_div_eq_flux V hV hR
  change (∫ y in flatUpperHalfDisk R,divergence V y)=_ at H
  rw [hdiv,integral_sub hI₁ hI₂] at H
  have hs: (fun w:UnitSphere 2=>∑i:Fin 2,V (R•(w:Plane)) i*w.val i)=fun _=>0:=by
    funext w
    have hn:‖R•(w:Plane)‖=R:=by rw [norm_smul,unitSphere_norm,Real.norm_eq_abs,abs_of_pos hR,mul_one]
    have hnot:R•(w:Plane)∉tsupport u:=by
      intro h
      have H:=mem_ball_zero_iff.mp (hsupp h)
      rw [hn] at H
      exact lt_irrefl _ H
    have h0:u (R•(w:Plane))=0:=image_eq_zero_of_notMem_tsupport hnot
    have hd:planarGradient u (R•(w:Plane))=0:=by
      ext i
      change partialDeriv i u (R•(w:Plane))=_
      unfold partialDeriv
      rw [fderiv_of_notMem_tsupport ℝ hnot]
      rfl
    simp [V,h0,hd]
  have hb:(fun t:ℝ=>V (microscopicEuclidean (t,0)) 1)=
      fun t=>u (microscopicEuclidean (t,0))*regularBoundaryGreen e z t:=by
    funext t
    obtain ⟨h0,h1⟩:=regularGreen_boundary_line he z t
    change u (microscopicEuclidean (t,0))*partialDeriv 1 g (microscopicEuclidean (t,0))-
      g (microscopicEuclidean (t,0))*partialDeriv 1 u (microscopicEuclidean (t,0))=_
    rw [show g (microscopicEuclidean (t,0))=0 from h0,
      show partialDeriv 1 g (microscopicEuclidean (t,0))=regularBoundaryGreen e z t from h1]
    ring
  rw [hs,hb] at H
  simpa [g] using H

private theorem regularGreen_pointwise_limit {z y:Plane}(hz:0<z 1)(hy:0≤y 1)(hne:y≠z):
    Tendsto (fun n=>regularHalfPlaneGreen (greenRegularScale n) z y) atTop
      (𝓝 (flatHalfPlaneGreen z y)):=by
  have hd:=sq_dist_pos hne
  have hr:=sq_reflect_pos hz hy
  let d:=halfGreenSq (z 0) (z 1) y
  let D:=halfGreenSq (z 0) (-z 1) y
  have L(a:ℝ)(ha:0<a):Tendsto (fun n=>Real.log (a+(greenRegularScale n)^2)) atTop (𝓝 (Real.log a)):=by
    apply (Real.continuousAt_log ha.ne').tendsto.comp
    simpa using (tendsto_const_nhds (x:=a) : Tendsto (fun _:ℕ=>a) atTop (𝓝 a)).add (greenRegularScale_tendsto.pow 2)
  have H:=((L D hr).const_mul (1/(4*Real.pi))).sub ((L d hd).const_mul (1/(4*Real.pi)))
  rw [flatGreen_log_difference hd hr]
  convert H using 1
  · rfl
  · congr 1
    dsimp [D,d]
    ring

private theorem regularGreen_source_limit {R:ℝ}(hR:0<R){z:Plane}(hz:z∈flatUpperHalfDisk R)
    {f:Plane→ℝ}(hf:Continuous f):
    Tendsto (fun n=>∫ y in flatUpperHalfDisk R,regularHalfPlaneGreen (greenRegularScale n) z y*f y)
      atTop (𝓝 (∫ y in flatUpperHalfDisk R,flatHalfPlaneGreen z y*f y)):=by
  let D:=flatUpperHalfDisk R
  let μ:=volume.restrict D
  have hm:MeasurableSet D:=flatUpperHalfDisk_measurable R
  obtain ⟨M,hM⟩:∃M:ℝ,∀y∈closedBall (0:Plane) R,‖f y‖≤M:=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn hf.continuousOn
  let C:=max M 0
  let B:Plane→ℝ:=fun y=>(C/(2*Real.pi))*(1+diskLog (2*R) (y-z))
  have hsub:=upperHalfDisk_subset_center_ball hz
  have hBi:Integrable B μ:=by
    have hi:IntegrableOn (fun y=>diskLog (2*R) (y-z)) (ball z (2*R)):=
      integrableOn_ball_translate (diskLog_integrableOn (by positivity))
    have H:IntegrableOn B (ball z (2*R)):=
      ((integrableOn_const (C:=(1:ℝ)) measure_ball_lt_top.ne).add hi).const_mul _
    exact H.mono_set hsub
  apply tendsto_integral_of_dominated_convergence B
  · intro n
    exact (((regularHalfPlaneGreen_smooth (greenRegularScale_pos n) z).continuous.mul hf).measurable).aestronglyMeasurable
  · exact hBi
  · intro n
    filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae ((volume:Measure Plane).ae_ne z)] with y hy hne
    obtain ⟨h0,h1⟩:=regularHalfPlaneGreen_nonneg_le (greenRegularScale_pos n) hz.2.le hy.2.le hne
    rw [norm_mul,Real.norm_of_nonneg h0]
    have hfy:‖f y‖≤C:=(hM y (ball_subset_closedBall hy.1)).trans (le_max_left _ _)
    calc
      _≤((1/(2*Real.pi))*(1+diskLog (2*R) (y-z)))*C:=
        mul_le_mul (h1.trans (flatHalfPlaneGreen_log_bound hR hz hy)) hfy (norm_nonneg _) (h0.trans (h1.trans (flatHalfPlaneGreen_log_bound hR hz hy)))
      _=B y:=by unfold B;ring
  · filter_upwards [ae_restrict_mem hm,ae_restrict_of_ae ((volume:Measure Plane).ae_ne z)] with y hy hne
    exact (regularGreen_pointwise_limit hz.2 hy.2.le hne).mul tendsto_const_nhds

private theorem regularBoundary_limit {R:ℝ}(hR:0<R){z:Plane}(hz:0<z 1)
    {u:Plane→ℝ}(hu:Continuous u):
    Tendsto (fun n=>∫ t in -R..R,u (microscopicEuclidean (t,0))*regularBoundaryGreen (greenRegularScale n) z t)
      atTop (𝓝 (∫ t in -R..R,u (microscopicEuclidean (t,0))*flatBoundaryGreen z t)):=by
  let f:ℝ→ℝ:=fun t=>u (microscopicEuclidean (t,0))
  have hc:Continuous f:=hu.comp (microscopicEuclidean_smooth.continuous.comp (continuous_id.prodMk continuous_const))
  let D:=Ioc (-R) R
  let μ:=volume.restrict D
  have hle:-R≤R:=by linarith
  simp_rw [intervalIntegral.integral_of_le hle]
  obtain ⟨M,hM⟩:∃M:ℝ,∀t∈Icc (-R) R,‖f t‖≤M:=
    isCompact_Icc.exists_bound_of_continuousOn hc.continuousOn
  let C:=max M 0
  have H(e t:ℝ):0<((t-z 0)^2+(z 1)^2+e^2):=by positivity
  have hb(e:ℝ):Continuous (regularBoundaryGreen e z):=by
    unfold regularBoundaryGreen
    exact continuous_const.div (by fun_prop) (fun t=>mul_ne_zero Real.pi_ne_zero (H e t).ne')
  apply tendsto_integral_of_dominated_convergence (fun _:ℝ=>C/(Real.pi*z 1))
  · intro n
    exact (hc.mul (hb _)).measurable.aestronglyMeasurable
  · exact integrableOn_const measure_Ioc_lt_top.ne
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have h0:0≤regularBoundaryGreen (greenRegularScale n) z t:=by unfold regularBoundaryGreen;positivity
    have h1:regularBoundaryGreen (greenRegularScale n) z t≤1/(Real.pi*z 1):=by
      unfold regularBoundaryGreen
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      have J:(z 1)^2≤(t-z 0)^2+(z 1)^2+(greenRegularScale n)^2:=by
        nlinarith [sq_nonneg (t-z 0),sq_nonneg (greenRegularScale n)]
      nlinarith only [mul_le_mul_of_nonneg_left J Real.pi_pos.le]
    change ‖f t*regularBoundaryGreen (greenRegularScale n) z t‖≤_
    rw [norm_mul,Real.norm_of_nonneg h0]
    exact (mul_le_mul ((hM t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _)) h1 h0
      (show 0≤C from le_max_right _ _)).trans_eq (by ring)
  · filter_upwards with t
    have Hlim:Tendsto (fun n=>z 1/(Real.pi*((t-z 0)^2+(z 1)^2+(greenRegularScale n)^2))) atTop
        (𝓝 (z 1/(Real.pi*((t-z 0)^2+(z 1)^2+(0:ℝ)^2)))):=
      tendsto_const_nhds.div (tendsto_const_nhds.mul (tendsto_const_nhds.add (greenRegularScale_tendsto.pow 2)))
        (mul_ne_zero Real.pi_ne_zero (H 0 t).ne')
    exact tendsto_const_nhds.mul (by simpa [regularBoundaryGreen,flatBoundaryGreen] using Hlim)

/-- The genuine half-plane Green formula with compact cutoff and
nonzero trace. The value of the real kernel at its one diagonal
point is irrelevant to the area integral. -/
theorem flatHalfPlaneGreen_representation {R:ℝ}(hR:0<R)
    {u:Plane→ℝ}(hu:ContDiff ℝ ∞ u)(hsupp:tsupport u⊆ball 0 R)
    {z:Plane}(hz:z∈flatUpperHalfDisk R):
    u z=(∫ t in -R..R,u (microscopicEuclidean (t,0))*flatBoundaryGreen z t)-
      ∫ y in flatUpperHalfDisk R,flatHalfPlaneGreen z y*Laplacian.laplacian u y:=by
  let D:=flatUpperHalfDisk R
  let A : ℕ→ℝ := fun n=>(∫ y in D,u y*regularGreenMass (greenRegularScale n) (z 0) (-z 1) y)
  let B : ℕ→ℝ := fun n=>(∫ y in D,u y*regularGreenMass (greenRegularScale n) (z 0) (z 1) y)
  let C : ℕ→ℝ := fun n=>(∫ y in D,regularHalfPlaneGreen (greenRegularScale n) z y*Laplacian.laplacian u y)
  let P : ℕ→ℝ := fun n=>(∫ t in -R..R,u (microscopicEuclidean (t,0))*regularBoundaryGreen (greenRegularScale n) z t)
  have hA:Tendsto A atTop (𝓝 0):=regularGreenMass_reflected_pair_limit hz.2 hu.continuous
  have hB:Tendsto B atTop (𝓝 (u z)):=regularGreenMass_half_pair_limit hR hz hu.continuous
  have hC:=regularGreen_source_limit hR hz (laplacian_continuous hu)
  have hP:=regularBoundary_limit hR hz.2 hu.continuous
  have H(n:ℕ):B n=A n+P n-C n:=by
    have L:=regularHalfPlaneGreen_identity hR (greenRegularScale_pos n) hu hsupp z
    have I(a b:ℝ):IntegrableOn (fun y=>u y*regularGreenMass (greenRegularScale n) a b y) D:=
      ((hu.continuous.mul (regularGreenMass_continuous (greenRegularScale_pos n) a b)).continuousOn.integrableOn_compact
        (isCompact_closedBall _ _)).mono_set (fun _ hy=>ball_subset_closedBall hy.1)
    simp_rw [regularHalfPlaneGreen_laplacian (greenRegularScale_pos n),mul_sub] at L
    rw [integral_sub (I _ _) (I _ _)] at L
    change A n-B n-C n= -P n at L
    linarith
  have HL:Tendsto (fun n=>A n+P n-C n) atTop
      (𝓝 (0+(∫ t in -R..R,u (microscopicEuclidean (t,0))*flatBoundaryGreen z t)-
       (∫ y in D,flatHalfPlaneGreen z y*Laplacian.laplacian u y))):=
    (hA.add hP).sub hC
  simpa only [zero_add] using tendsto_nhds_unique hB (HL.congr' (Filter.Eventually.of_forall fun n=>(H n).symm))

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
