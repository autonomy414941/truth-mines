/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLocalDivergenceCompactTest

/-! # Quantitative Hölder connector for the actual smooth radial lifts

Composes the fixed-ball actual potential estimates with the pointwise
smooth-to-compact-test identity and the pointwise harmonic remainder.
The source moments and all original field bounds are explicit inputs.
No estimate for particular physical sources is assumed proved here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.NewtonFundamental
namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

/-- True uniform local Hölder conclusion for projected scalar, inverse
radial coordinate, and divergence data. All L1 cutoff and ordinary flat
Lp inputs are literal. -/
def UniformProjectedSmoothPoissonHolder {p:ℕ}
    (projection:Euclidean (p+2)→Euclidean 2)(R M Ng Nk NF:ℝ):Prop:=
  ∃H≥0,∀(c:Euclidean (p+2))(w g k:Euclidean (p+2)→ℝ)
    (F:Euclidean (p+2)→Euclidean (p+2)),
    ContDiffOn ℝ ∞ w (ball c R)→ContDiffOn ℝ ∞ F (ball c R)→
    (∀x∈ball c (R/2),|w x|≤M)→
    Measurable g→Measurable k→Measurable F→
    IntegrableOn g (ball c R)→IntegrableOn (fun y=>k y/(projection y 1)) (ball c R)→
    IntegrableOn F (ball c R)→
    (∀ᵐ x ∂volume.restrict (ball c (R/2)),Δ w x=g x+k x/(projection x 1)+coordDiv F x)→
    ∀(gbar kbar Fbar:Euclidean 2→ℝ),
      FlatLpMomentBound gbar (3/2) Ng→FlatLpMomentBound kbar 5 Nk→FlatLpMomentBound Fbar 5 NF→
      (∀ᵐ y ∂volume.restrict (ball c R),|g y|≤|gbar (projection y)|)→
      (∀ᵐ y ∂volume.restrict (ball c R),|k y|≤|kbar (projection y)|)→
      (∀ᵐ y ∂volume.restrict (ball c R),‖F y‖≤|Fbar (projection y)|)→
      ∀x∈ball c (R/16),∀y∈ball c (R/16),|w x-w y|≤H*‖x-y‖^(3/5:ℝ)

/-- The signed-coordinate case has no inverse radial source. -/
def UniformProjectedSmoothPoissonHolderUnweighted {p:ℕ}
    (projection:Euclidean (p+2)→Euclidean 2)(R M Ng NF:ℝ):Prop:=
  ∃H≥0,∀(c:Euclidean (p+2))(w g:Euclidean (p+2)→ℝ)
    (F:Euclidean (p+2)→Euclidean (p+2)),
    ContDiffOn ℝ ∞ w (ball c R)→ContDiffOn ℝ ∞ F (ball c R)→
    (∀x∈ball c (R/2),|w x|≤M)→Measurable g→Measurable F→
    IntegrableOn g (ball c R)→IntegrableOn F (ball c R)→
    (∀ᵐ x ∂volume.restrict (ball c (R/2)),Δ w x=g x+coordDiv F x)→
    ∀(gbar Fbar:Euclidean 2→ℝ),
      FlatLpMomentBound gbar (3/2) Ng→FlatLpMomentBound Fbar 5 NF→
      (∀ᵐ y ∂volume.restrict (ball c R),|g y|≤|gbar (projection y)|)→
      (∀ᵐ y ∂volume.restrict (ball c R),‖F y‖≤|Fbar (projection y)|)→
      ∀x∈ball c (R/16),∀y∈ball c (R/16),|w x-w y|≤H*‖x-y‖^(3/5:ℝ)

theorem projected_smooth_poisson_holder_of_potentials {p:ℕ}(hp:0<p)
    {projection:Euclidean (p+2)→Euclidean 2}{R M Ng Nk NF:ℝ}(hR:0<R)(hM:0≤M)
    (hv:UniformProjectedValuePotential projection R Ng)
    (hi:UniformProjectedInverseRadiusPotential projection R Nk)
    (hd:UniformProjectedDivergencePotential projection R NF):
    UniformProjectedSmoothPoissonHolder projection R M Ng Nk NF:=by
  obtain ⟨Wg,hWg,Hg,hHg,hValue⟩:=hv
  obtain ⟨Wk,hWk,Hk,hHk,hInverse⟩:=hi
  obtain ⟨Wf,hWf,Hf,hHf,hDiv⟩:=hd
  obtain ⟨H,hH,hRemainder⟩:=fixedBall_poisson_divergence_holder
    (n:=p+2) (by omega) hR hM hWg hWk hWf hHg hHk hHf
  refine ⟨H,hH,?_⟩
  intro c w g k F hw hF hwB hgm hkm hFm hgi hki hFi hEq gbar kbar Fbar hgbar hkbar hFbar hgd hkd hFd
  let q:=fun y=>k y/(projection y 1)
  have hwc:ContinuousOn w (ball c (R/2)):=hw.continuousOn.mono (ball_subset_ball (by linarith))
  have hWeak:=local_smooth_poisson_divergence_compact_test hR c w g q F hw hF hgi hki hEq
  exact (hRemainder c w g q F hwc hwB hgi hki hFm hFi hWeak
    (hValue c g hgm gbar hgbar hgd) (hInverse c k hkm kbar hkbar hkd)
    (hDiv c F hFm Fbar hFbar hFd)).2

theorem projected_smooth_poisson_holder_unweighted_of_potentials {p:ℕ}(hp:0<p)
    {projection:Euclidean (p+2)→Euclidean 2}{R M Ng NF:ℝ}(hR:0<R)(hM:0≤M)
    (hv:UniformProjectedValuePotential projection R Ng)
    (hd:UniformProjectedDivergencePotential projection R NF):
    UniformProjectedSmoothPoissonHolderUnweighted projection R M Ng NF:=by
  obtain ⟨Wg,hWg,Hg,hHg,hValue⟩:=hv
  obtain ⟨Wf,hWf,Hf,hHf,hDiv⟩:=hd
  obtain ⟨H,hH,hRemainder⟩:=fixedBall_poisson_divergence_holder
    (n:=p+2) (by omega) hR hM hWg (show (0:ℝ)≤0 from le_rfl) hWf hHg
      (show (0:ℝ)≤0 from le_rfl) hHf
  refine ⟨H,hH,?_⟩
  intro c w g F hw hF hwB hgm hFm hgi hFi hEq gbar Fbar hgbar hFbar hgd hFd
  have hwc:ContinuousOn w (ball c (R/2)):=hw.continuousOn.mono (ball_subset_ball (by linarith))
  have hqI:IntegrableOn (fun _ : Euclidean (p+2)=> (0:ℝ)) (ball c R):=by simp
  have hEq':∀ᵐ x ∂volume.restrict (ball c (R/2)),Δ w x=g x+0+coordDiv F x:=by simpa using hEq
  have hWeak:=local_smooth_poisson_divergence_compact_test hR c w g (fun _=>0) F hw hF hgi hqI hEq'
  have hZero:FixedBallPotentialEstimate c R (fun x y=>gamma (p+2) (x-y)*0) (3/5) 0 0:=by
    unfold FixedBallPotentialEstimate
    simp
  exact (hRemainder c w g (fun _=>0) F hwc hwB hgi hqI hFm hFi hWeak
    (hValue c g hgm gbar hgbar hgd) hZero (hDiv c F hFm Fbar hFbar hFd)).2

/-- True three-dimensional signed/radial open-axis lift. -/
theorem signedRadial3_smooth_poisson_holder {R M Ng Nk NF:ℝ}
    (hR:0<R)(hM:0≤M)(hg:0≤Ng)(hk:0≤Nk)(hF:0≤NF):
    UniformProjectedSmoothPoissonHolder (p:=1) (signedRadialFlatProjection 0) R M Ng Nk NF:=by
  obtain ⟨hV,hI,hD⟩:=signedRadial3_fixedBall_potential_bounds hR hg hk hF
  exact projected_smooth_poisson_holder_of_potentials (by decide : 0<(1:ℕ)) hR hM hV hI hD

/-- True three-dimensional radial/signed open-horizon lift. -/
theorem radialSigned3_smooth_poisson_holder {R M Ng NF:ℝ}
    (hR:0<R)(hM:0≤M)(hg:0≤Ng)(hF:0≤NF):
    UniformProjectedSmoothPoissonHolderUnweighted (p:=1) (radialSignedFlatProjection 0) R M Ng NF:=by
  obtain ⟨hV,hD⟩:=radialSigned3_fixedBall_potential_bounds hR hg hF
  exact projected_smooth_poisson_holder_unweighted_of_potentials (by decide : 0<(1:ℕ)) hR hM hV hD

/-- True four-dimensional double-radial corner lift. -/
theorem doubleRadial4_smooth_poisson_holder {R M Ng Nk NF:ℝ}
    (hR:0<R)(hM:0≤M)(hg:0≤Ng)(hk:0≤Nk)(hF:0≤NF):
    UniformProjectedSmoothPoissonHolder (p:=2) (doubleRadialFlatProjection 0 0) R M Ng Nk NF:=by
  obtain ⟨hV,hI,hD⟩:=doubleRadial4_fixedBall_potential_bounds hR hg hk hF
  exact projected_smooth_poisson_holder_of_potentials (by decide : 0<(2:ℕ)) hR hM hV hI hD

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
