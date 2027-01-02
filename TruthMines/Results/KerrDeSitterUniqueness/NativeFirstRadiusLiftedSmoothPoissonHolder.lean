/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLiftedSmoothPoissonHolder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFirstRadiusProjectedFarKernel
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLiftedNewtonPotentialHolder
import Mathlib.Tactic

/-! # Normal-first three-dimensional Hölder connector

The same actual projected inverse-radius argument is expressed at a
specified radial coordinate. Its normal-first instance uses the true
radial/signed three-dimensional projection and its first-radius
near/far estimates. The existing second-radius types are unchanged.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Laplacian ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

def UniformProjectedInverseRadiusPotentialAt {p:ℕ}(j:Fin 2)(projection:Euclidean (p+2)→Euclidean 2)(R N:ℝ):Prop:=
  ∃W≥0,∃H≥0,∀(c:Euclidean (p+2))(k:Euclidean (p+2)→ℝ),Measurable k→
    ∀kbar:Euclidean 2→ℝ,FlatLpMomentBound kbar 5 N→
    (∀ᵐ y ∂volume.restrict (ball c R),|k y|≤|kbar (projection y)|)→
    FixedBallPotentialEstimate c R (fun x y=>gamma (p+2) (x-y)*(k y/(projection y j))) (3/5) W H

theorem projected_fixedBall_newton_inverseRadius_uniform_at {m:ℕ}(j:Fin 2)
    {projection:Euclidean ((m+1)+2)→Euclidean 2}{C R N:ℝ}
    (hC:0≤C)(hR:0<R)(hN:0≤N)
    (hP:Measurable projection)(hnormal:∀y,0≤projection y j)
    (hKer:HasProjectedWeightedKernelBounds projection
      (fun z=>ENNReal.ofReal ((projection z j)⁻¹)) m C):
    UniformProjectedInverseRadiusPotentialAt j projection R N:=by
  obtain ⟨A,hA,hMass⟩:=projected_inverse_source_power_mass hC hN hKer
  obtain ⟨W,hW,H,hH,hK⟩:=fixedBall_newton_value_holder (p:=m+1) (by omega)
    (by norm_num : (0:ℝ)<3/5) hA hR
  refine ⟨W,hW,H,hH,?_⟩
  intro c k hk kbar hkbar hDom
  let q:=fun y=>k y/(projection y j)
  have hq:Measurable q:=hk.div ((EuclideanSpace.proj (𝕜:=ℝ) j).continuous.measurable.comp hP)
  have hM:=hMass (volume.restrict (ball c R)) Measure.restrict_le_self (fun y=>|q y|)
    (measurable_abs_source hq) (fun _=>abs_nonneg _) (fun y=>ENNReal.ofReal |kbar y|) (measurable_abs_source hkbar.1).ennreal_ofReal
    (hkbar.extended (by norm_num))
    (by
      filter_upwards [hDom] with y hy
      have h0:0≤(projection y j)⁻¹:=inv_nonneg.mpr (hnormal y)
      change ENNReal.ofReal |q y|≤ENNReal.ofReal ((projection y j)⁻¹)*ENNReal.ofReal |kbar (projection y)|
      rw [←ENNReal.ofReal_mul h0]
      apply ENNReal.ofReal_le_ofReal
      rw [show |q y|=(projection y j)⁻¹*|k y| by unfold q;rw [abs_div,abs_of_nonneg (hnormal y),div_eq_mul_inv,mul_comm]]
      exact mul_le_mul_of_nonneg_left hy h0)
  exact hK c q hq hM

def UniformProjectedSmoothPoissonHolderAt {p:ℕ}(j:Fin 2)
    (projection:Euclidean (p+2)→Euclidean 2)(R M Ng Nk NF:ℝ):Prop:=
  ∃H≥0,∀(c:Euclidean (p+2))(w g k:Euclidean (p+2)→ℝ)
    (F:Euclidean (p+2)→Euclidean (p+2)),
    ContDiffOn ℝ ∞ w (ball c R)→ContDiffOn ℝ ∞ F (ball c R)→
    (∀x∈ball c (R/2),|w x|≤M)→
    Measurable g→Measurable k→Measurable F→
    IntegrableOn g (ball c R)→IntegrableOn (fun y=>k y/(projection y j)) (ball c R)→
    IntegrableOn F (ball c R)→
    (∀ᵐ x ∂volume.restrict (ball c (R/2)),Δ w x=g x+k x/(projection x j)+coordDiv F x)→
    ∀(gbar kbar Fbar:Euclidean 2→ℝ),
      FlatLpMomentBound gbar (3/2) Ng→FlatLpMomentBound kbar 5 Nk→FlatLpMomentBound Fbar 5 NF→
      (∀ᵐ y ∂volume.restrict (ball c R),|g y|≤|gbar (projection y)|)→
      (∀ᵐ y ∂volume.restrict (ball c R),|k y|≤|kbar (projection y)|)→
      (∀ᵐ y ∂volume.restrict (ball c R),‖F y‖≤|Fbar (projection y)|)→
      ∀x∈ball c (R/16),∀y∈ball c (R/16),|w x-w y|≤H*‖x-y‖^(3/5:ℝ)

theorem projected_smooth_poisson_holder_of_potentials_at {p:ℕ}(j:Fin 2)(hp:0<p)
    {projection:Euclidean (p+2)→Euclidean 2}{R M Ng Nk NF:ℝ}(hR:0<R)(hM:0≤M)
    (hv:UniformProjectedValuePotential projection R Ng)
    (hi:UniformProjectedInverseRadiusPotentialAt j projection R Nk)
    (hd:UniformProjectedDivergencePotential projection R NF):
    UniformProjectedSmoothPoissonHolderAt j projection R M Ng Nk NF:=by
  obtain ⟨Wg,hWg,Hg,hHg,hValue⟩:=hv
  obtain ⟨Wk,hWk,Hk,hHk,hInverse⟩:=hi
  obtain ⟨Wf,hWf,Hf,hHf,hDiv⟩:=hd
  obtain ⟨H,hH,hRemainder⟩:=fixedBall_poisson_divergence_holder
    (n:=p+2) (by omega) hR hM hWg hWk hWf hHg hHk hHf
  refine ⟨H,hH,?_⟩
  intro c w g k F hw hF hwB hgm hkm hFm hgi hki hFi hEq gbar kbar Fbar hgbar hkbar hFbar hgd hkd hFd
  let q:=fun y=>k y/(projection y j)
  have hwc:ContinuousOn w (ball c (R/2)):=hw.continuousOn.mono (ball_subset_ball (by linarith))
  have hWeak:=local_smooth_poisson_divergence_compact_test hR c w g q F hw hF hgi hki hEq
  exact (hRemainder c w g q F hwc hwB hgi hki hFm hFi hWeak
    (hValue c g hgm gbar hgbar hgd) (hInverse c k hkm kbar hkbar hkd)
    (hDiv c F hFm Fbar hFbar hFd)).2


/-- The actual normal-first open-axis lift used by the physical chart. -/
theorem radialSigned3_inverseFirst_smooth_poisson_holder {R M Ng Nk NF:ℝ}
    (hR:0<R)(hM:0≤M)(hg:0≤Ng)(hk:0≤Nk)(hF:0≤NF):
    UniformProjectedSmoothPoissonHolderAt (p:=1) 0 (radialSignedFlatProjection 0) R M Ng Nk NF:=by
  obtain ⟨C,hC,hnear⟩:=radialSignedFlatProjection_kernel_bounds 0
  obtain ⟨D,hD,hfar⟩:=radialSignedFlatProjection_weighted_kernel_bounds 0
  obtain ⟨B,hB,hweight⟩:=radialSignedFlatProjection_inverse_first_kernel_bounds 0
  have hV:=projected_fixedBall_newton_value_uniform (by norm_num : 0<(1:ℕ)) hC.le hD.le hR hg hnear hfar
  have hD':=projected_fixedBall_newton_divergence_uniform (by norm_num : 0<(1:ℕ)) hD.le hR hF hfar
  have hI:=projected_fixedBall_newton_inverseRadius_uniform_at (m:=0) (j:=0) hB.le hR hk
    (radialSignedFlatProjection_measurable 0)
    (fun y=>by unfold radialSignedFlatProjection microscopicEuclidean;exact norm_nonneg _) hweight
  exact projected_smooth_poisson_holder_of_potentials_at (p:=1) (j:=0) (by decide) hR hM hV hI hD'

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
