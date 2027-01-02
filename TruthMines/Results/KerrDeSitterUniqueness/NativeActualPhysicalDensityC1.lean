/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalSigmaUniform
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualDensityC1OfSigmaCap
public import TruthMines.Results.KerrDeSitterUniqueness.NativeInteriorDensityC1OfSigmaCap

/-! The actual global conformal bound G discharges the sole
explicit conformal input to the first H step. The genuine
normalized density and logarithm have uniform C1,15/16 bounds
on the actual four physical chart types, with their original margins. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric MeasureTheory
open scoped NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem fixedSpin_corner_physical_density_C1_p96 {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃R>0,R≤1∧∃C L:ℝ≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀right north:Bool,
      let q:=cornerPhysicalDensityLift6 S right north
      let p:=fun z:E₂=>cornerPhysicalDensityProfile S right north (z 0,z 1)
      let K:=euclideanNewtonHarnackConstant 4
      ball (0:Euclidean 6) (4*R)⊆cornerPhysicalDensityDomain6 S∧
      0<q 0∧0<p 0∧
      NormalizedDensityC1DataAt (densityNormalizedAt q 0) 0 (R/32) K C L (15/16)∧
      NormalizedDensityC1DataAt (densityNormalizedAt p 0) 0 (R/32) K C L (15/16):=by
  obtain ⟨M,_hM,Hσ⟩:=fixedSpin_physical_sigma_uniform (A:=A) hΛ hJ hδ hδπ
  obtain ⟨R,hR,hR1,C,L,H⟩:=fixedSpin_corner_physical_density_C1_of_sigma_cap_p96 (A:=A) (M:=M) hΛ hJ hδ hδπ
  refine ⟨R,hR,hR1,C,L,?_⟩
  intro S T hS hT hAl hAr
  exact H S T hS hT hAl hAr (Hσ S T hS hT hAl hAr)

theorem fixedSpin_axis_physical_density_C1_p96 {Λ J A δ Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap):
    ∃R>0,R≤Rcap∧R≤1∧∃C L:ℝ≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀(north:Bool)(c:ℝ),4*R≤c→c+4*R≤S.μ*Real.pi→
      let q:=axisPhysicalDensityLift4 S north c
      let p:=fun z:E₂=>axisPhysicalDensityProfile S north c (z 0,z 1)
      let K:=euclideanNewtonHarnackConstant 2
      ball (0:E₄) (4*R)⊆axisPhysicalDensityDomain4 S c∧
      0<q 0∧0<p 0∧
      NormalizedDensityC1DataAt (densityNormalizedAt q 0) 0 (R/32) K C L (15/16)∧
      NormalizedDensityC1DataAt (densityNormalizedAt p 0) 0 (R/32) K C L (15/16):=by
  obtain ⟨M,_hM,Hσ⟩:=fixedSpin_physical_sigma_uniform (A:=A) hΛ hJ hδ hδπ
  obtain ⟨R,hR,hRcap,hR1,C,L,H⟩:=fixedSpin_axis_physical_density_C1_of_sigma_cap_p96 (A:=A) (M:=M) hΛ hJ hδ hδπ hcap
  refine ⟨R,hR,hRcap,hR1,C,L,?_⟩
  intro S T hS hT hAl hAr
  exact H S T hS hT hAl hAr (Hσ S T hS hT hAl hAr)

theorem fixedSpin_horizon_physical_density_C1_p96_with_margin_cap {Λ J A δ Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap):
    ∃margin>0,margin≤Rcap∧∃R>0,R≤margin∧R≤1∧∃C L:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀(right:Bool)(c:ℝ),4*margin≤c→c+4*margin≤Real.pi→
      let q:=horizonDensityLift4 S right
      let p:=fun z:E₂=>horizonDensityProfile S right (z 0,z 1)
      let c4:=nativeOpenHorizonCenter4 c
      let c2:=microscopicEuclidean (0,c)
      let K:=euclideanNewtonHarnackConstant 2
      ball c4 (4*R)⊆horizonDensityDomain4 S∧
      0<q c4∧0<p c2∧
      NormalizedDensityC1DataAt (densityNormalizedAt q c4) c4 (R/32) K C L (15/16)∧
      NormalizedDensityC1DataAt (densityNormalizedAt p c2) c2 (R/32) K C L (15/16):=by
  obtain ⟨M,_hM,Hσ⟩:=fixedSpin_physical_sigma_uniform (A:=A) hΛ hJ hδ hδπ
  obtain ⟨margin,hm,hmc,R,hR,hRm,hR1,C,L,H⟩:=fixedSpin_horizon_physical_density_C1_of_sigma_cap_p96_with_margin_cap (A:=A) (M:=M) hΛ hJ hcap
  refine ⟨margin,hm,hmc,R,hR,hRm,hR1,C,L,?_⟩
  intro S T hS hT hAl hAr
  exact H S T hS hT hAl hAr (Hσ S T hS hT hAl hAr)

theorem fixedSpin_horizon_physical_density_C1_p96 {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃margin>0,∃R>0,R≤margin∧R≤1∧∃C L:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀(right:Bool)(c:ℝ),4*margin≤c→c+4*margin≤Real.pi→
      let q:=horizonDensityLift4 S right
      let p:=fun z:E₂=>horizonDensityProfile S right (z 0,z 1)
      let c4:=nativeOpenHorizonCenter4 c
      let c2:=microscopicEuclidean (0,c)
      let K:=euclideanNewtonHarnackConstant 2
      ball c4 (4*R)⊆horizonDensityDomain4 S∧
      0<q c4∧0<p c2∧
      NormalizedDensityC1DataAt (densityNormalizedAt q c4) c4 (R/32) K C L (15/16)∧
      NormalizedDensityC1DataAt (densityNormalizedAt p c2) c2 (R/32) K C L (15/16):=by
  obtain ⟨M,_hM,Hσ⟩:=fixedSpin_physical_sigma_uniform (A:=A) hΛ hJ hδ hδπ
  obtain ⟨margin,hm,R,hR,hRm,hR1,C,L,H⟩:=fixedSpin_horizon_physical_density_C1_of_sigma_cap_p96 (A:=A) (M:=M) hΛ hJ
  refine ⟨margin,hm,R,hR,hRm,hR1,C,L,?_⟩
  intro S T hS hT hAl hAr
  exact H S T hS hT hAl hAr (Hσ S T hS hT hAl hAr)

theorem fixedSpin_interior_physical_density_C1_p96_with_margin_cap {Λ J A δ Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap):
    ∃margin>0,margin≤Rcap∧∃R>0,R≤margin∧R≤δ/2∧R≤1∧∃K≥1,∃C L:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀c:E₂,c 0∈Icc δ (Real.pi-δ)→2*margin≤c 1→c 1+2*margin≤S.μ*Real.pi→
      let q:=nativeOpenAxisNormalDensity S true 0
      let q3:=q∘radialProj
      let c3:=planarDensitySection3 c
      (∀z∈closedBall c R,nativeOpenAxisNormalChart S true 0 z∈Exterior)∧
      0<q c∧0<q3 c3∧
      NormalizedDensityC1DataAt (densityNormalizedAt q3 c3) c3 (R/32) K C L (15/16)∧
      NormalizedDensityC1DataAt (densityNormalizedAt q c) c (R/32) K C L (15/16):=by
  obtain ⟨M,_hM,Hσ⟩:=fixedSpin_physical_sigma_uniform (A:=A) hΛ hJ hδ hδπ
  obtain ⟨margin,hm,hmc,R,hR,hRm,hRδ,hR1,K,hK,C,L,H⟩:=fixedSpin_interior_physical_density_C1_of_sigma_cap_p96_with_margin_cap (A:=A) (M:=M) hΛ hJ hδ hδπ hcap
  refine ⟨margin,hm,hmc,R,hR,hRm,hRδ,hR1,K,hK,C,L,?_⟩
  intro S T hS hT hAl hAr
  exact H S T hS hT hAl hAr (Hσ S T hS hT hAl hAr)

theorem fixedSpin_interior_physical_density_C1_p96 {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃margin>0,∃R>0,R≤margin∧R≤δ/2∧R≤1∧∃K≥1,∃C L:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
      ∀c:E₂,c 0∈Icc δ (Real.pi-δ)→2*margin≤c 1→c 1+2*margin≤S.μ*Real.pi→
      let q:=nativeOpenAxisNormalDensity S true 0
      let q3:=q∘radialProj
      let c3:=planarDensitySection3 c
      (∀z∈closedBall c R,nativeOpenAxisNormalChart S true 0 z∈Exterior)∧
      0<q c∧0<q3 c3∧
      NormalizedDensityC1DataAt (densityNormalizedAt q3 c3) c3 (R/32) K C L (15/16)∧
      NormalizedDensityC1DataAt (densityNormalizedAt q c) c (R/32) K C L (15/16):=by
  obtain ⟨M,_hM,Hσ⟩:=fixedSpin_physical_sigma_uniform (A:=A) hΛ hJ hδ hδπ
  obtain ⟨margin,hm,R,hR,hRm,hRδ,hR1,K,hK,C,L,H⟩:=fixedSpin_interior_physical_density_C1_of_sigma_cap_p96 (A:=A) (M:=M) hΛ hJ hδ hδπ
  refine ⟨margin,hm,R,hR,hRm,hRδ,hR1,K,hK,C,L,?_⟩
  intro S T hS hT hAl hAr
  exact H S T hS hT hAl hAr (Hσ S T hS hT hAl hAr)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
