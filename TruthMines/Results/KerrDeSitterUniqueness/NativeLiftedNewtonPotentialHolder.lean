/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFixedBallNewtonHolder
import Mathlib.Tactic

/-! # Lifted Hölder potentials with ordinary two-dimensional data

The scalar source has exponent 3/2, the inverse-normal-radius and
divergence sources exponent 5. The exact three-dimensional signed/radial
charts and four-dimensional double-radial chart discharge the kernel
hypotheses. Each potential has a fixed ball cutoff, genuine absolute
fiber integrability and quantitative Hölder bounds.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter Metric
open scoped ENNReal Topology
open TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

private theorem measurable_abs_source {X:Type*}[MeasurableSpace X]{g:X→ℝ}(hg:Measurable g):
    Measurable (fun y=>|g y|):=by simpa only [Real.norm_eq_abs] using hg.norm

/-- Finite ordinary flat moment, not a weighted moment of the lift. -/
def FlatLpMomentBound (f:Euclidean 2→ℝ)(q N:ℝ):Prop:=
  Measurable f ∧ MemLp f (ENNReal.ofReal q) volume ∧ (∫ y,|f y|^q)≤N

theorem FlatLpMomentBound.extended {f:Euclidean 2→ℝ}{q N:ℝ}(hq:0<q)
    (h:FlatLpMomentBound f q N):
    (∫⁻ y,(ENNReal.ofReal |f y|)^q)≤ENNReal.ofReal N:=by
  have hI:Integrable (fun y=>|f y|^q):=by
    have H:Integrable (fun y=>‖f y‖^(ENNReal.ofReal q).toReal):=
      (integrable_norm_rpow_iff h.1.aestronglyMeasurable
        (ENNReal.ofReal_pos.mpr hq).ne' ENNReal.ofReal_ne_top).2 h.2.1
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofReal hq.le] using H
  have E(y:Euclidean 2):(ENNReal.ofReal |f y|)^q=ENNReal.ofReal (|f y|^q):=ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le
  simp_rw [E]
  rw [←ofReal_integral_eq_lintegral_ofReal hI
    (Eventually.of_forall fun y=>Real.rpow_nonneg (abs_nonneg _) _)]
  exact ENNReal.ofReal_le_ofReal h.2.2

/-- The output refers to the literal integral over a single fixed ball. -/
def FixedBallPotentialEstimate {n:ℕ}(c:Euclidean n)(R:ℝ)
    (K:Euclidean n→Euclidean n→ℝ)(α W H:ℝ):Prop:=
  let U:=fun x=>∫ y in ball c R,K x y
  (∀x∈ball c (R/2),IntegrableOn (K x) (ball c R)∧|U x|≤W)∧
    ∀x∈ball c (R/2),∀x'∈ball c (R/2),|U x-U x'|≤H*‖x-x'‖^α

/-- Uniform scalar Newton estimate with actual flat L^(3/2) input. -/
def UniformProjectedValuePotential {p:ℕ}(projection:Euclidean (p+2)→Euclidean 2)(R N:ℝ):Prop:=
  ∃W≥0,∃H≥0,∀(c:Euclidean (p+2))(g:Euclidean (p+2)→ℝ),Measurable g→
    ∀gbar:Euclidean 2→ℝ,FlatLpMomentBound gbar (3/2) N→
    (∀ᵐ y ∂volume.restrict (ball c R),|g y|≤|gbar (projection y)|)→
    FixedBallPotentialEstimate c R (fun x y=>gamma (p+2) (x-y)*g y) (2/3) W H

/-- Uniform divergence potential with actual flat L5 input. -/
def UniformProjectedDivergencePotential {p:ℕ}(projection:Euclidean (p+2)→Euclidean 2)(R N:ℝ):Prop:=
  ∃W≥0,∃H≥0,∀(c:Euclidean (p+2))(F:Euclidean (p+2)→Euclidean (p+2)),Measurable F→
    ∀Fbar:Euclidean 2→ℝ,FlatLpMomentBound Fbar 5 N→
    (∀ᵐ y ∂volume.restrict (ball c R),‖F y‖≤|Fbar (projection y)|)→
    FixedBallPotentialEstimate c R (fun x y=>fderiv ℝ (gamma (p+2)) (x-y) (F y)) (3/5) W H

/-- Uniform inverse-normal-radius Newton potential. Its source is the
actual quotient by the second *radial* coordinate of the lift. -/
def UniformProjectedInverseRadiusPotential {p:ℕ}(projection:Euclidean (p+2)→Euclidean 2)(R N:ℝ):Prop:=
  ∃W≥0,∃H≥0,∀(c:Euclidean (p+2))(k:Euclidean (p+2)→ℝ),Measurable k→
    ∀kbar:Euclidean 2→ℝ,FlatLpMomentBound kbar 5 N→
    (∀ᵐ y ∂volume.restrict (ball c R),|k y|≤|kbar (projection y)|)→
    FixedBallPotentialEstimate c R (fun x y=>gamma (p+2) (x-y)*(k y/(projection y 1))) (3/5) W H

theorem projected_fixedBall_newton_value_uniform {p:ℕ}(hp:0<p)
    {projection:Euclidean (p+2)→Euclidean 2}{C D R N:ℝ}
    (hC:0≤C)(hD:0≤D)(hR:0<R)(hN:0≤N)
    (hNear:HasFlatLiftKernelBounds projection p C)
    (hFar:HasProjectedWeightedKernelBounds projection (fun _=>1) p D):
    UniformProjectedValuePotential projection R N:=by
  obtain ⟨A,hA,hmass⟩:=projected_log_source_power_mass hC hD hN hNear hFar
  obtain ⟨W,hW,H,hH,hK⟩:=fixedBall_newton_value_holder hp (by norm_num : (0:ℝ)<2/3) hA hR
  refine ⟨W,hW,H,hH,?_⟩
  intro c g hg gbar hgbar hdom
  have hM:=hmass (volume.restrict (ball c R)) Measure.restrict_le_self (fun y=>|g y|)
    (measurable_abs_source hg) (fun _=>abs_nonneg _) (fun y=>ENNReal.ofReal |gbar y|) (measurable_abs_source hgbar.1).ennreal_ofReal
    (hgbar.extended (by norm_num))
    (by filter_upwards [hdom] with y hy;exact ENNReal.ofReal_le_ofReal hy)
  exact hK c g hg hM

theorem projected_fixedBall_newton_divergence_uniform {p:ℕ}(hp:0<p)
    {projection:Euclidean (p+2)→Euclidean 2}{C R N:ℝ}(hC:0≤C)(hR:0<R)(hN:0≤N)
    (hKer:HasProjectedWeightedKernelBounds projection (fun _=>1) p C):
    UniformProjectedDivergencePotential projection R N:=by
  obtain ⟨A,hA,hMass⟩:=projected_inverse_source_power_mass hC hN hKer
  obtain ⟨W,hW,H,hH,hK⟩:=fixedBall_newton_divergence_holder hp (by norm_num : (0:ℝ)<3/5) hA hR
  refine ⟨W,hW,H,hH,?_⟩
  intro c F hF Fbar hFbar hDom
  have hM:=hMass (volume.restrict (ball c R)) Measure.restrict_le_self (fun y=>‖F y‖)
    hF.norm (fun _=>norm_nonneg _) (fun y=>ENNReal.ofReal |Fbar y|) (measurable_abs_source hFbar.1).ennreal_ofReal
    (hFbar.extended (by norm_num))
    (by filter_upwards [hDom] with y hy;simpa only [one_mul] using ENNReal.ofReal_le_ofReal hy)
  exact hK c F hF hM

theorem projected_fixedBall_newton_inverseRadius_uniform {m:ℕ}
    {projection:Euclidean ((m+1)+2)→Euclidean 2}{C R N:ℝ}
    (hC:0≤C)(hR:0<R)(hN:0≤N)
    (hP:Measurable projection)(hnormal:∀y,0≤projection y 1)
    (hKer:HasProjectedWeightedKernelBounds projection
      (fun z=>ENNReal.ofReal ((projection z 1)⁻¹)) m C):
    UniformProjectedInverseRadiusPotential projection R N:=by
  obtain ⟨A,hA,hMass⟩:=projected_inverse_source_power_mass hC hN hKer
  obtain ⟨W,hW,H,hH,hK⟩:=fixedBall_newton_value_holder (p:=m+1) (by omega)
    (by norm_num : (0:ℝ)<3/5) hA hR
  refine ⟨W,hW,H,hH,?_⟩
  intro c k hk kbar hkbar hDom
  let q:=fun y=>k y/(projection y 1)
  have hq:Measurable q:=hk.div ((EuclideanSpace.proj (𝕜:=ℝ) 1).continuous.measurable.comp hP)
  have hM:=hMass (volume.restrict (ball c R)) Measure.restrict_le_self (fun y=>|q y|)
    (measurable_abs_source hq) (fun _=>abs_nonneg _) (fun y=>ENNReal.ofReal |kbar y|) (measurable_abs_source hkbar.1).ennreal_ofReal
    (hkbar.extended (by norm_num))
    (by
      filter_upwards [hDom] with y hy
      have h0:0≤(projection y 1)⁻¹:=inv_nonneg.mpr (hnormal y)
      change ENNReal.ofReal |q y|≤ENNReal.ofReal ((projection y 1)⁻¹)*ENNReal.ofReal |kbar (projection y)|
      rw [←ENNReal.ofReal_mul h0]
      apply ENNReal.ofReal_le_ofReal
      rw [show |q y|=(projection y 1)⁻¹*|k y| by unfold q;rw [abs_div,abs_of_nonneg (hnormal y),div_eq_mul_inv,mul_comm]]
      exact mul_le_mul_of_nonneg_left hy h0)
  exact hK c q hq hM

/-- Actual open-axis three-dimensional lift. -/
theorem signedRadial3_fixedBall_potential_bounds {R Ng Nk NF:ℝ}
    (hR:0<R)(hg:0≤Ng)(hk:0≤Nk)(hF:0≤NF):
    UniformProjectedValuePotential (p:=1) (signedRadialFlatProjection 0) R Ng ∧
    UniformProjectedInverseRadiusPotential (p:=1) (signedRadialFlatProjection 0) R Nk ∧
    UniformProjectedDivergencePotential (p:=1) (signedRadialFlatProjection 0) R NF:=by
  obtain ⟨C,hC,hnear⟩:=signedRadialFlatProjection_kernel_bounds 0
  obtain ⟨D,hD,hfar⟩:=signedRadialFlatProjection_weighted_kernel_bounds 0
  obtain ⟨B,hB,hweight⟩:=signedRadialFlatProjection_inverse_weight_kernel_bounds 0
  refine ⟨projected_fixedBall_newton_value_uniform (by norm_num : 0<(1:ℕ)) hC.le hD.le hR hg hnear hfar,
    ?_,projected_fixedBall_newton_divergence_uniform (by norm_num : 0<(1:ℕ)) hD.le hR hF hfar⟩
  exact projected_fixedBall_newton_inverseRadius_uniform hB.le hR hk
    (signedRadialFlatProjection_measurable 0)
    (fun y=>by unfold signedRadialFlatProjection microscopicEuclidean;exact norm_nonneg _) hweight

/-- Actual open-horizon three-dimensional lift, without an inverse
second radius (the second coordinate is signed). -/
theorem radialSigned3_fixedBall_potential_bounds {R Ng NF:ℝ}
    (hR:0<R)(hg:0≤Ng)(hF:0≤NF):
    UniformProjectedValuePotential (p:=1) (radialSignedFlatProjection 0) R Ng ∧
    UniformProjectedDivergencePotential (p:=1) (radialSignedFlatProjection 0) R NF:=by
  obtain ⟨C,hC,hnear⟩:=radialSignedFlatProjection_kernel_bounds 0
  obtain ⟨D,hD,hfar⟩:=radialSignedFlatProjection_weighted_kernel_bounds 0
  exact ⟨projected_fixedBall_newton_value_uniform (by norm_num : 0<(1:ℕ)) hC.le hD.le hR hg hnear hfar,
    projected_fixedBall_newton_divergence_uniform (by norm_num : 0<(1:ℕ)) hD.le hR hF hfar⟩

/-- Actual four-dimensional corner lift with two radial planes. -/
theorem doubleRadial4_fixedBall_potential_bounds {R Ng Nk NF:ℝ}
    (hR:0<R)(hg:0≤Ng)(hk:0≤Nk)(hF:0≤NF):
    UniformProjectedValuePotential (p:=2) (doubleRadialFlatProjection 0 0) R Ng ∧
    UniformProjectedInverseRadiusPotential (p:=2) (doubleRadialFlatProjection 0 0) R Nk ∧
    UniformProjectedDivergencePotential (p:=2) (doubleRadialFlatProjection 0 0) R NF:=by
  obtain ⟨C,hC,hnear⟩:=doubleRadialFlatProjection_kernel_bounds 0 0
  obtain ⟨D,hD,hfar⟩:=doubleRadialFlatProjection_weighted_kernel_bounds 0 0
  obtain ⟨B,hB,hweight⟩:=doubleRadialFlatProjection_inverse_weight_kernel_bounds 0 0
  refine ⟨projected_fixedBall_newton_value_uniform (by norm_num : 0<(2:ℕ)) hC.le hD.le hR hg hnear hfar,
    ?_,projected_fixedBall_newton_divergence_uniform (by norm_num : 0<(2:ℕ)) hD.le hR hF hfar⟩
  exact projected_fixedBall_newton_inverseRadius_uniform hB.le hR hk
    (doubleRadialFlatProjection_measurable 0 0)
    (fun y=>by unfold doubleRadialFlatProjection microscopicEuclidean;exact norm_nonneg _) hweight

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
