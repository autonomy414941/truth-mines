/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativePlanarProductWeakPoisson
import all TruthMines.Results.KerrDeSitterUniqueness.NativeQuantitativeWeakPoissonHolder
import all TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanLocalWeakSchauder
import Mathlib.Tactic

/-! # Quantitative planar signed Poisson estimate

A smooth signed planar field with a bounded value and a genuine
ordinary L^(9/2) source majorant has a uniform C¹,1/3 bound on a
smaller disk. The existing planar weak estimate uses the actual
constant-extra-coordinate Euclidean three-dimensional product.
No additional regularity or boundedness of the derivative is
assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory
open scoped ENNReal NNReal ContDiff Laplacian Topology
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

private theorem planar_source_le_one_add_nineHalves {x:ℝ}(hx:0≤x):
    x≤1+x^(9/2:ℝ):=by
  by_cases h:x≤1
  · exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg hx _))
  · exact (Real.self_le_rpow_of_one_le (le_of_not_ge h) (by norm_num)).trans
      (le_add_of_nonneg_left zero_le_one)

/-- An actual smooth planar solution, with only its value and an
ordinary ninth-halves moment of its Laplacian source controlled,
has a uniform actual derivative and 1/3-Hölder bound on the smaller
closed disk. The source majorization need only hold almost
everywhere on the physical disk, as for smooth signed reflections
whose pointwise equation is first proved off a null axis. -/
theorem planar_smooth_poisson_C1_holder_of_nineHalves {R M P:ℝ}
    (hR:0<R)(hM:0≤M)(hP:0≤P):
    ∃C:ℝ≥0,∀(c:E₂)(u f:E₂→ℝ),
      ContDiff ℝ ∞ u →
      (∀z∈closedBall c R,|u z|≤M) →
      IntegrableOn (fun z=>|f z|^(9/2:ℝ)) (ball c R) →
      (∫z in ball c R,|f z|^(9/2:ℝ))≤P →
      (∀ᵐ z ∂volume.restrict (ball c R),|Δ u z|≤|f z|) →
      (∀z∈closedBall c (R/32),|u z|≤(C:ℝ)∧‖fderiv ℝ u z‖≤(C:ℝ))∧
      HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ u) (closedBall c (R/32)):=by
  let r:=R/8
  have hr:0<r:=by dsimp [r];positivity
  have hRr:8*r=R:=by dsimp [r];ring
  let V:=volume.real (ball (0:E₂) R)
  have hV:0≤V:=measureReal_nonneg
  have hpq:(9/2:ℝ).HolderConjugate (9/7:ℝ):=⟨by norm_num,by norm_num,by norm_num⟩
  obtain ⟨C,HC⟩:=planar_weak_poisson_C1_holder_uniform
    (p:=9/2) (q:=9/7) (R:=r) (M:=M*V) (P:=P^(1/(9/2):ℝ)) (J:=V+P)
    (by norm_num) hpq hr (by positivity) (by positivity) (by positivity)
  rw [hRr] at HC
  refine ⟨C,?_⟩
  intro c u f hu huM hfI hfM hEq
  let D:=ball c R
  let g:=Δ u
  have hVeq:volume.real D=V:=euclidean_ball_volume_center c _
  have hg:Continuous g:=(euclidean_laplacian_smooth hu).continuous
  have hgI:IntegrableOn g D:=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  have hgPow:IntegrableOn (fun z=>|g z|^(9/2:ℝ)) D:=
    ((hg.abs.rpow_const (fun _=>Or.inr (by norm_num))).continuousOn.integrableOn_compact
      (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  have hgM:(∫z in D,|g z|^(9/2:ℝ))≤P:=by
    have H:∀ᵐ z ∂volume.restrict D,|g z|^(9/2:ℝ)≤|f z|^(9/2:ℝ):=
      hEq.mono (fun z hz=>Real.rpow_le_rpow (abs_nonneg _) hz (by norm_num))
    exact (integral_mono_ae hgPow hfI H).trans hfM
  have hgLp:MemLp g (ENNReal.ofReal (9/2:ℝ)) (volume.restrict D):=by
    apply (integrable_norm_rpow_iff hg.aestronglyMeasurable (by norm_num) ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by norm_num:0≤(9/2:ℝ))]
    change Integrable (fun z=>|g z|^(9/2:ℝ)) (volume.restrict D) at hgPow
    simpa only [Real.norm_eq_abs] using hgPow
  have hgL1:(∫z in D,|g z|)≤V+P:=by
    have hconst:IntegrableOn (fun _ :E₂=>(1:ℝ)) D:=integrableOn_const measure_ball_lt_top.ne
    have H:=setIntegral_mono_on hgI.abs (hconst.add hgPow) measurableSet_ball
      (fun z _=>planar_source_le_one_add_nineHalves (abs_nonneg (g z)))
    change (∫z in D,|g z|)≤∫z in D,1+|g z|^(9/2:ℝ) at H
    rw [integral_add hconst hgPow,setIntegral_const,smul_eq_mul,hVeq,mul_one] at H
    exact H.trans (add_le_add le_rfl hgM)
  have huI:IntegrableOn u D:=
    (hu.continuous.continuousOn.integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall
  have huL1:(∫z in D,|u z|)≤M*V:=by
    have H:=setIntegral_mono_on huI.abs (integrableOn_const (measure_ball_lt_top.ne))
      measurableSet_ball (fun z hz=>huM z (ball_subset_closedBall hz))
    rw [setIntegral_const,smul_eq_mul,hVeq,mul_comm] at H
    exact H
  have hgRoot:(∫z in D,|g z|^(9/2:ℝ))^(1/(9/2):ℝ)≤P^(1/(9/2):ℝ):=
    Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball
      (fun z _=>Real.rpow_nonneg (abs_nonneg (g z)) _)) hgM (by norm_num)
  obtain ⟨v,hv,hAE,hBd,hH,hmatch⟩:=HC c u g huI hgI hgLp huL1 hgRoot hgL1
    (fun φ hφ=>euclideanWeakSchauder_integral_green_second (hu.of_le (by simp))
      (hφ.1.of_le (by simp)) hφ.2.1)
  have hsmall:R/32<3*r/4:=by dsimp [r];linarith
  have hOsub:closedBall c (R/32)⊆ball c (3*r/4):=closedBall_subset_ball hsmall
  have hsub:closedBall c (R/32)⊆closedBall c (r/2):=closedBall_subset_closedBall
    (by dsimp [r];linarith)
  obtain ⟨he,_,hde⟩:=hmatch (ball c (3*r/4)) isOpen_ball subset_rfl hu.continuous.continuousOn
  refine ⟨?_,?_⟩
  · intro z hz
    rw [he (hOsub hz),hde z (hOsub hz),←Real.norm_eq_abs]
    exact hBd z (hsub hz)
  · have hH':HolderOnWith C (1/3:ℝ≥0) (fderiv ℝ v) (closedBall c (r/2)):=by
      simpa only [show Real.toNNReal (1-3/(9/2:ℝ))=(1/3:ℝ≥0) by ext;norm_num] using hH
    intro x hx y hy
    rw [hde x (hOsub hx),hde y (hOsub hy)]
    exact hH' x (hsub hx) y (hsub hy)

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
end
