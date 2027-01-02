/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCoupledLocalGradientBound
public import TruthMines.Results.KerrDeSitterUniqueness.NativePlanarCenterGradient
import Mathlib.Tactic

/-! # The coupled gradient estimate after an explicit Newton split

Write w=w₀+u, where w₀ is the separated potential contribution.
Only its first derivative enters the nonlinear estimates. A common
flat L5 majorant for the drift and that derivative supplies all
the small-ball source masses. The small amplitude of the angular
field is a genuine separate hypothesis.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ENNReal ContDiff Topology Laplacian

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

theorem euclidean_global_center_gradient (p:ℕ):
    ∃C≥0,∀(u:Euclidean (p+2)→ℝ)(c:Euclidean (p+2))(r:ℝ),0<r→
      ContDiff ℝ ∞ u→∀M≥0,(∀x∈ball c r,|u x-u c|≤M)→
      ‖fderiv ℝ u c‖≤C*(M/r+∫ x in ball c r,inverseGradientKernel c x*|Δ u x|):=by
  cases p with
  | zero=>exact planar_global_center_gradient_estimate
  | succ p=>
    obtain ⟨C,hC,H⟩:=euclidean_local_center_gradient_estimate (n:=p.succ+2) (by omega)
    refine ⟨C,hC,?_⟩
    intro u c r hr hu M hM hb
    have h:=H u c r (r+1) hr (by linarith) hu.contDiffOn M hM hb
    have E:(∫ x in ball c r,‖x-c‖^((1:ℝ)-(p.succ+2:ℕ))*|Δ u x|)=
        ∫ x in ball c r,inverseGradientKernel c x*|Δ u x|:=by
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      change ‖x-c‖^((1:ℝ)-(p.succ+2:ℕ))*|Δ u x|=inverseGradientKernel c x*|Δ u x|
      rw [show (1:ℝ)-(p.succ+2:ℕ)=-((p.succ+1:ℕ):ℝ) by push_cast;ring,
        Real.rpow_neg (norm_nonneg _),Real.rpow_natCast,inverseGradientKernel,norm_sub_rev]
    rwa [E] at h

/-- The flat identity projection has the same literal inverse-kernel
bound as the coarea projections, including the null center. -/
theorem planar_inverse_kernel_projection (c:Euclidean 2)(r:ℝ)(f:Euclidean 2→ℝ≥0∞):
    (∫⁻ y in ball c r,ENNReal.ofReal (inverseGradientKernel (p:=0) c y)*f y)=
      positiveEuclideanConvolution f
        (fun y=>ENNReal.ofReal (radialPower (Ioo 0 r) (-1) y)) c:=by
  unfold positiveEuclideanConvolution
  rw [←lintegral_indicator measurableSet_ball]
  apply lintegral_congr
  intro y
  by_cases hy:y∈ball c r
  · rw [indicator_of_mem hy]
    by_cases hc:y=c
    · subst y;simp [inverseGradientKernel,radialPower]
    · change ENNReal.ofReal (inverseGradientKernel (p:=0) c y)*f y=f y*ENNReal.ofReal (radialPower (Ioo 0 r) (-1) (c-y))
      have he:‖c-y‖∈Ioo 0 r:=⟨norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hc)),
        by simpa [norm_sub_rev,mem_ball,dist_eq_norm] using hy⟩
      rw [radialPower,indicator_of_mem he,Real.rpow_neg_one]
      simp [inverseGradientKernel,mul_comm]
  · rw [indicator_of_notMem hy]
    change 0=f y*ENNReal.ofReal (radialPower (Ioo 0 r) (-1) (c-y))
    rw [radialPower,indicator_of_notMem (fun h=>hy
      (by simpa [mem_ball,dist_eq_norm,norm_sub_rev] using h.2))]
    simp

theorem euclidean_coupled_newton_split_bound {p:ℕ}{projection:Euclidean (p+2)→Euclidean 2}
    (hproj:Measurable projection){C N M T:ℝ}(hC:0≤C)(hN:0≤N)(hM:0≤M)(hT:0≤T)
    (hker:∀(c:Euclidean (p+2))(r:ℝ)(f:Euclidean 2→ℝ≥0∞),Measurable f→
      (∫⁻ y in ball c r,ENNReal.ofReal (inverseGradientKernel c y)*f (projection y))≤
        ENNReal.ofReal C * positiveEuclideanConvolution f
          (fun y=>ENNReal.ofReal (radialPower (Ioo 0 r) (-1) y)) (projection c)):
    ∃εcap>0,∃L≥0,∀(ε:ℝ)(c:Euclidean (p+2))
      (w w₀ ψ:Euclidean (p+2)→ℝ)(b:Euclidean (p+2)→Euclidean (p+2))(F:Euclidean 2→ℝ),
      0≤ε→ε≤εcap→ContDiff ℝ ∞ (w-w₀)→ContDiff ℝ ∞ ψ→
      Measurable F→(∀x,0≤F x)→flatPotentialMomentFive F≤ENNReal.ofReal N→
      (∀x∈ball c 1,|w x-w₀ x|≤M)→(∀x∈ball c 1,|ψ x|≤ε)→
      (∀x∈ball c 1,‖b x‖+4*‖fderiv ℝ w₀ x‖≤F (projection x))→
      (∀x∈ball c 1,|Δ (w-w₀) x|≤‖b x‖*‖fderiv ℝ (w-w₀) x‖+
        ‖b x‖*‖fderiv ℝ w₀ x‖+T*‖fderiv ℝ ψ x‖^2)→
      (∀x∈ball c 1,|Δ ψ x|≤(‖b x‖+4*‖fderiv ℝ w₀ x‖)*‖fderiv ℝ ψ x‖+
        4*‖fderiv ℝ (w-w₀) x‖*‖fderiv ℝ ψ x‖)→
      ∀x∈closedBall c (1/2),‖fderiv ℝ (w-w₀) x‖≤L ∧ ‖fderiv ℝ ψ x‖≤L*ε:=by
  obtain ⟨K,hK,hMass⟩:=flatLift_coupled_masses hproj hC hN hker
  obtain ⟨C₀,hC₀,hcenter⟩:=euclidean_global_center_gradient p
  obtain ⟨εcap,hεcap,L,hL,H⟩:=euclidean_coupled_gradient_bound_of_center hC₀ hM hK hT hcenter
  refine ⟨εcap,hεcap,L,hL,?_⟩
  intro ε c w w₀ ψ b F hε hε' hu hψ hF hF0 hF5 huB hψB hdr huP hψP
  let V:=F∘projection
  have hV:∀x,0≤V x:=fun x=>hF0 _
  have hb(x:Euclidean (p+2))(hx:x∈ball c 1):‖b x‖≤V x:=by
    have hd:=hdr x hx
    change _≤V x at hd
    linarith only [hd,norm_nonneg (fderiv ℝ w₀ x)]
  have hw₀(x:Euclidean (p+2))(hx:x∈ball c 1):‖fderiv ℝ w₀ x‖≤V x:=by
    have hd:=hdr x hx
    change _≤V x at hd
    linarith only [hd,norm_nonneg (b x),norm_nonneg (fderiv ℝ w₀ x)]
  apply H ε c (w-w₀) ψ V hε hε' hu hψ hV huB hψB
  · intro x hx
    refine (huP x hx).trans ?_
    have H1:=mul_le_mul_of_nonneg_right (hb x hx) (norm_nonneg (fderiv ℝ (w-w₀) x))
    have H2:=mul_le_mul (hb x hx) (hw₀ x hx) (norm_nonneg _) (hV x)
    nlinarith only [H1,H2]
  · intro x hx
    exact (hψP x hx).trans (add_le_add
      (mul_le_mul_of_nonneg_right (hdr x hx) (norm_nonneg _)) (le_refl _))
  · intro z hz r hr hrhalf
    have hr1:r≤1:=by linarith [dist_nonneg (x:=z) (y:=c)]
    exact hMass F hF hF0 hF5 z r hr hr1

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
