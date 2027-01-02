/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeNormalizedDensityC1Holder
public import TruthMines.Results.KerrDeSitterUniqueness.NativePhysicalDensityMeridians
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonInteriorDensityHarnack
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerAxisDensityHarnack
import Mathlib.Tactic

/-! # Conditional physical high-Hölder density inputs

The actual corner, open-axis and open-horizon density lifts have
their verified positive Harnack ratios on the larger physical
balls. A two-sided conformal cap is an explicit new premise, not
a result of this chapter. It bounds the actual potential on those
domains and permits the genuine normalized L48 source estimate.
The signed meridian uses the exact section of each lift.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped ENNReal NNReal Topology ContDiff Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- This is the conditional conformal bound required in the higher
regularity step. It is never inferred from the Harnack theorem. -/
def PhysicalSigmaCap (S:Space)(M:ℝ):Prop:=
  ∀p∈closedOrbitRect2,|S.a p|≤M

private theorem exponential_physical_cap (S:Space){Λ M:ℝ}
    (hΛ:0<Λ)(hS:S.Λ=Λ)(hσ:PhysicalSigmaCap S M){p:OrbitPlane}(hp:p∈closedOrbitRect2):
    0≤2*S.Λ*Real.exp (2*S.a p) ∧ 2*S.Λ*Real.exp (2*S.a p)≤2*Λ*Real.exp (2*M):=by
  rw [hS]
  refine ⟨by positivity,?_⟩
  have H: S.a p≤M:=(le_abs_self _).trans (hσ p hp)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)

theorem cornerPhysicalDensityPotential6_cap (S:Space)(right north:Bool){Λ M:ℝ}
    (hΛ:0<Λ)(hS:S.Λ=Λ)(hσ:PhysicalSigmaCap S M){z:Euclidean 6}
    (hz:z∈cornerPhysicalDensityDomain6 S):
    0≤cornerPhysicalDensityPotential6 S right north z∧
      cornerPhysicalDensityPotential6 S right north z≤2*Λ*Real.exp (2*M):=by
  have hp:cornerPhysicalOrbit S right north (radialPoint6 z)∈closedOrbitRect2:=by
    apply horizonOrbit_closed
    · exact ⟨norm_nonneg _,hz.1.le⟩
    · change (if north then ‖radialProj6Right z‖ else Real.pi-‖radialProj6Right z‖)∈Icc 0 Real.pi
      have H:0≤‖radialProj6Right z‖:=norm_nonneg _
      have H':‖radialProj6Right z‖≤Real.pi:=hz.2.le
      cases north <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
        constructor <;> linarith
  exact exponential_physical_cap S hΛ hS hσ hp

theorem axisPhysicalDensityPotential4_cap (S:Space)(north:Bool)(c:ℝ){Λ M:ℝ}
    (hΛ:0<Λ)(hS:S.Λ=Λ)(hσ:PhysicalSigmaCap S M){z:E₄}
    (hz:z∈axisPhysicalDensityDomain4 S c):
    0≤axisPhysicalDensityPotential4 S north c z∧
      axisPhysicalDensityPotential4 S north c z≤2*Λ*Real.exp (2*M):=by
  have hp:nativeOpenAxisNormalChart S north c (microscopicEuclidean (radialPoint4 z))∈closedOrbitRect2:=by
    rw [nativeOpenAxisNormalChart_coords]
    change ((c+z 3)/S.μ,if north then ‖radialProj4 z‖ else Real.pi-‖radialProj4 z‖)∈_
    refine ⟨⟨div_nonneg hz.2.1.le S.μ_pos.le,
      (div_le_iff₀ S.μ_pos).2 (by simpa [mul_comm] using hz.2.2.le)⟩,?_⟩
    have H:0≤‖radialProj4 z‖:=norm_nonneg _
    have H':‖radialProj4 z‖≤Real.pi:=hz.1.le
    cases north <;> simp only [Bool.false_eq_true,ite_false,ite_true] <;>
      constructor <;> linarith
  exact exponential_physical_cap S hΛ hS hσ hp

theorem horizonDensityPotential4_cap (S:Space)(right:Bool){Λ M:ℝ}
    (hΛ:0<Λ)(hS:S.Λ=Λ)(hσ:PhysicalSigmaCap S M){z:E₄}
    (hz:z∈horizonDensityDomain4 S):
    0≤horizonDensityPotential4 S right z∧
      horizonDensityPotential4 S right z≤2*Λ*Real.exp (2*M):=by
  have hp:horizonOrbit S right (radialPoint4 z)∈closedOrbitRect2:=
    horizonOrbit_closed S right ⟨norm_nonneg _,hz.1.le⟩ ⟨hz.2.1.le,hz.2.2.le⟩
  exact exponential_physical_cap S hΛ hS hσ hp

/-- Actual corner lift and signed quarter meridian. -/
theorem fixedSpin_corner_physical_density_C1_of_sigma_cap_at {Λ J A δ M:ℝ}
    {pExp qExp:ℝ}(hpExp:6<pExp)(hpq:pExp.HolderConjugate qExp)
    {α:ℝ≥0}(hα0:0<α)(hα1:α≤1)(hαp:α≤Real.toNNReal (1-6/pExp))
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃R>0,R≤1∧∃C L:ℝ≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→PhysicalSigmaCap S M→
      ∀right north:Bool,
      let q:=cornerPhysicalDensityLift6 S right north
      let p:=fun z:E₂=>cornerPhysicalDensityProfile S right north (z 0,z 1)
      let K:=euclideanNewtonHarnackConstant 4
      ball (0:Euclidean 6) (4*R)⊆cornerPhysicalDensityDomain6 S∧
      0<q 0∧0<p 0∧
      NormalizedDensityC1DataAt (densityNormalizedAt q 0) 0 (R/32) K C L α∧
      NormalizedDensityC1DataAt (densityNormalizedAt p 0) 0 (R/32) K C L α:=by
  obtain ⟨R0,hR0,_,_,H⟩:=fixedSpin_corner_physical_density_harnack (A:=A) hΛ hJ hδ hδπ
  let R:=min R0 1
  let K:=euclideanNewtonHarnackConstant 4
  have hK:1≤K:=by norm_num [K,euclideanNewtonHarnackConstant]
  have hR:0<R:=by dsimp[R];positivity
  have hR1:R≤1:=min_le_right _ _
  have hRR:R≤R0:=min_le_left _ _
  obtain ⟨C,L,HC⟩:=normalizedDensity_C1_of_bounded_potential_at (n:=6) (by norm_num)
    (by linarith : (6:ℝ)<pExp) hpq hα0 hα1
    (hαp.trans (Real.toNNReal_mono (by
      have H:0<pExp:=hpq.pos
      gcongr; norm_num))) hR hR1 hK (U:=2*Λ*Real.exp (2*M)) (by positivity)
  refine ⟨R,hR,hR1,C,L,?_⟩
  intro S T hS hT hAl hAr hσ right north q p K'
  obtain ⟨hsub,_,_,_,_,_,hcmp⟩:=H S T hS hT hAl hAr right north
  have hsubR:ball (0:Euclidean 6) (4*R)⊆cornerPhysicalDensityDomain6 S:=
    (ball_subset_ball (by linarith)).trans hsub
  have hq:0<q 0:=cornerPhysicalDensityLift6_pos S right north (hsubR (mem_ball_self (by positivity)))
  have hs:=cornerPhysicalDensityLift6_smooth S right north
  have HCq:=HC 0 q (cornerPhysicalDensityPotential6 S right north) hs
    (cornerPhysicalDensityPotential6_smooth S right north) hq
    (fun z hz=>hcmp z (closedBall_subset_closedBall hRR hz))
    (fun z hz=>by
      have H:=hsubR (ball_subset_ball (by linarith) hz)
      exact ⟨(cornerPhysicalDensityPotential6_cap S right north hΛ hS hσ H).1,
        (cornerPhysicalDensityPotential6_cap S right north hΛ hS hσ H).2,
        cornerPhysicalDensityLift6_equation S T right north H⟩)
  have E: q∘densityMeridianSection6=p:=funext (cornerPhysicalDensityMeridian_eq S right north)
  have hq0:q 0=p 0:=by have H:=congrFun E (0:E₂);simpa [Function.comp_def] using H
  have HH:NormalizedDensityC1DataAt (densityNormalizedAt q 0) (densityMeridianSection6 (0:E₂)) (R/32) K C L α:=by
    rw [map_zero];exact HCq
  have hu:ContDiff ℝ ∞ (densityNormalizedAt q 0):=hs.div_const _
  have HF:=NormalizedDensityC1DataAt.comp_section densityMeridianSection6 densityMeridianSection6_opNorm
    densityMeridianSection6_norm (u:=densityNormalizedAt q 0) (c:=0) (r:=R/32) (C:=C) (L:=L) (α:=α)
    (by linarith : 0<K) hu HH
  have Eq:densityNormalizedAt q 0∘densityMeridianSection6=densityNormalizedAt p 0:=by
    funext z
    change q (densityMeridianSection6 z)/q 0=p z/p 0
    rw [show q (densityMeridianSection6 z)=p z from congrFun E z,hq0]
  rw [Eq] at HF
  exact ⟨hsubR,hq,hq0 ▸ hq,HCq,HF⟩

theorem fixedSpin_corner_physical_density_C1_of_sigma_cap {Λ J A δ M:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃R>0,R≤1∧∃C L:ℝ≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→PhysicalSigmaCap S M→
      ∀right north:Bool,
      let q:=cornerPhysicalDensityLift6 S right north
      let p:=fun z:E₂=>cornerPhysicalDensityProfile S right north (z 0,z 1)
      let K:=euclideanNewtonHarnackConstant 4
      ball (0:Euclidean 6) (4*R)⊆cornerPhysicalDensityDomain6 S∧
      0<q 0∧0<p 0∧
      NormalizedDensityC1Data (densityNormalizedAt q 0) 0 (R/32) K C L∧
      NormalizedDensityC1Data (densityNormalizedAt p 0) 0 (R/32) K C L:=by
  obtain ⟨R,hR,hR1,C,L,H⟩:=fixedSpin_corner_physical_density_C1_of_sigma_cap_at (A:=A) (M:=M) (pExp:=48) (by norm_num)
    (Real.holderConjugate_iff.mpr (by norm_num) : (48:ℝ).HolderConjugate (48/47))
    (α:=7/8) (by norm_num) (by rw [←NNReal.coe_le_coe];norm_num)
    (by rw [←NNReal.coe_le_coe,Real.coe_toNNReal _ (by norm_num)];norm_num) hΛ hJ hδ hδπ
  refine ⟨R,hR,hR1,C,L,?_⟩
  intro S T hS hT hAl hAr hσ right north
  obtain ⟨hdom,hq,hp,HL,HM⟩:=H S T hS hT hAl hAr hσ right north
  exact ⟨hdom,hq,hp,NormalizedDensityC1Data.ofAt HL,NormalizedDensityC1Data.ofAt HM⟩

theorem fixedSpin_corner_physical_density_C1_of_sigma_cap_p96 {Λ J A δ M:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2):
    ∃R>0,R≤1∧∃C L:ℝ≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→PhysicalSigmaCap S M→
      ∀right north:Bool,
      let q:=cornerPhysicalDensityLift6 S right north
      let p:=fun z:E₂=>cornerPhysicalDensityProfile S right north (z 0,z 1)
      let K:=euclideanNewtonHarnackConstant 4
      ball (0:Euclidean 6) (4*R)⊆cornerPhysicalDensityDomain6 S∧
      0<q 0∧0<p 0∧
      NormalizedDensityC1DataAt (densityNormalizedAt q 0) 0 (R/32) K C L (15/16)∧
      NormalizedDensityC1DataAt (densityNormalizedAt p 0) 0 (R/32) K C L (15/16):=by
  exact fixedSpin_corner_physical_density_C1_of_sigma_cap_at (A:=A) (M:=M) (pExp:=96) (by norm_num)
    (Real.holderConjugate_iff.mpr (by norm_num) : (96:ℝ).HolderConjugate (96/95))
    (α:=15/16) (by norm_num) (by rw [←NNReal.coe_le_coe];norm_num)
    (by rw [←NNReal.coe_le_coe,Real.coe_toNNReal _ (by norm_num)];norm_num) hΛ hJ hδ hδπ

/-- Actual open-axis lift, with the radius cap supplied before the
fields. The margin conditions are the original chart conditions. -/
theorem fixedSpin_axis_physical_density_C1_of_sigma_cap_at {Λ J A δ M Rcap:ℝ}
    {pExp qExp:ℝ}(hpExp:6<pExp)(hpq:pExp.HolderConjugate qExp)
    {α:ℝ≥0}(hα0:0<α)(hα1:α≤1)(hαp:α≤Real.toNNReal (1-6/pExp))
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap):
    ∃R>0,R≤Rcap∧R≤1∧∃C L:ℝ≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→PhysicalSigmaCap S M→
      ∀(north:Bool)(c:ℝ),4*R≤c→c+4*R≤S.μ*Real.pi→
      let q:=axisPhysicalDensityLift4 S north c
      let p:=fun z:E₂=>axisPhysicalDensityProfile S north c (z 0,z 1)
      let K:=euclideanNewtonHarnackConstant 2
      ball (0:E₄) (4*R)⊆axisPhysicalDensityDomain4 S c∧
      0<q 0∧0<p 0∧
      NormalizedDensityC1DataAt (densityNormalizedAt q 0) 0 (R/32) K C L α∧
      NormalizedDensityC1DataAt (densityNormalizedAt p 0) 0 (R/32) K C L α:=by
  obtain ⟨R,hR,hRcap,_,_,H⟩:=fixedSpin_axis_physical_density_harnack_with_radius_cap (A:=A)
    hΛ hJ hδ hδπ (Rcap:=min Rcap 1) (lt_min hcap one_pos)
  let K:=euclideanNewtonHarnackConstant 2
  have hK:1≤K:=by norm_num [K,euclideanNewtonHarnackConstant]
  have hR1:R≤1:=hRcap.trans (min_le_right _ _)
  obtain ⟨C,L,HC⟩:=normalizedDensity_C1_of_bounded_potential_at (n:=4) (by norm_num)
    (by linarith : (4:ℝ)<pExp) hpq hα0 hα1
    (hαp.trans (Real.toNNReal_mono (by
      have H:0<pExp:=hpq.pos
      gcongr; norm_num))) hR hR1 hK (U:=2*Λ*Real.exp (2*M)) (by positivity)
  refine ⟨R,hR,hRcap.trans (min_le_left _ _),hR1,C,L,?_⟩
  intro S T hS hT hAl hAr hσ north c hc hc' q p K'
  obtain ⟨hsub,_,_,_,_,_,hcmp⟩:=H S T hS hT hAl hAr north c hc hc'
  have hq:0<q 0:=axisPhysicalDensityLift4_pos S north c (hsub (mem_ball_self (by positivity)))
  have hs:=axisPhysicalDensityLift4_smooth S north c
  have HCq:=HC 0 q (axisPhysicalDensityPotential4 S north c) hs
    (axisPhysicalDensityPotential4_smooth S north c) hq hcmp
    (fun z hz=>by
      have H:=hsub (ball_subset_ball (by linarith) hz)
      exact ⟨(axisPhysicalDensityPotential4_cap S north c hΛ hS hσ H).1,
        (axisPhysicalDensityPotential4_cap S north c hΛ hS hσ H).2,
        axisPhysicalDensityLift4_equation S T north c z⟩)
  have E:q∘densityMeridianSection4=p:=funext (axisPhysicalDensityMeridian_eq S north c)
  have hq0:q 0=p 0:=by have H:=congrFun E (0:E₂);simpa [Function.comp_def] using H
  have HH:NormalizedDensityC1DataAt (densityNormalizedAt q 0) (densityMeridianSection4 (0:E₂)) (R/32) K C L α:=by
    rw [map_zero];exact HCq
  have hu:ContDiff ℝ ∞ (densityNormalizedAt q 0):=hs.div_const _
  have HF:=NormalizedDensityC1DataAt.comp_section densityMeridianSection4 densityMeridianSection4_opNorm
    densityMeridianSection4_norm (u:=densityNormalizedAt q 0) (c:=0) (r:=R/32) (C:=C) (L:=L) (α:=α)
    (by linarith : 0<K) hu HH
  have Eq:densityNormalizedAt q 0∘densityMeridianSection4=densityNormalizedAt p 0:=by
    funext z
    change q (densityMeridianSection4 z)/q 0=p z/p 0
    rw [show q (densityMeridianSection4 z)=p z from congrFun E z,hq0]
  rw [Eq] at HF
  exact ⟨hsub,hq,hq0 ▸ hq,HCq,HF⟩

theorem fixedSpin_axis_physical_density_C1_of_sigma_cap {Λ J A δ M Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap):
    ∃R>0,R≤Rcap∧R≤1∧∃C L:ℝ≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→PhysicalSigmaCap S M→
      ∀(north:Bool)(c:ℝ),4*R≤c→c+4*R≤S.μ*Real.pi→
      let q:=axisPhysicalDensityLift4 S north c
      let p:=fun z:E₂=>axisPhysicalDensityProfile S north c (z 0,z 1)
      let K:=euclideanNewtonHarnackConstant 2
      ball (0:E₄) (4*R)⊆axisPhysicalDensityDomain4 S c∧
      0<q 0∧0<p 0∧
      NormalizedDensityC1Data (densityNormalizedAt q 0) 0 (R/32) K C L∧
      NormalizedDensityC1Data (densityNormalizedAt p 0) 0 (R/32) K C L:=by
  obtain ⟨R,hR,hRcap,hR1,C,L,H⟩:=fixedSpin_axis_physical_density_C1_of_sigma_cap_at (A:=A) (M:=M) (Rcap:=Rcap) (pExp:=48) (by norm_num)
    (Real.holderConjugate_iff.mpr (by norm_num) : (48:ℝ).HolderConjugate (48/47))
    (α:=7/8) (by norm_num) (by rw [←NNReal.coe_le_coe];norm_num)
    (by rw [←NNReal.coe_le_coe,Real.coe_toNNReal _ (by norm_num)];norm_num) hΛ hJ hδ hδπ hcap
  refine ⟨R,hR,hRcap,hR1,C,L,?_⟩
  intro S T hS hT hAl hAr hσ north c hc hc'
  obtain ⟨hdom,hq,hp,HL,HM⟩:=H S T hS hT hAl hAr hσ north c hc hc'
  exact ⟨hdom,hq,hp,NormalizedDensityC1Data.ofAt HL,NormalizedDensityC1Data.ofAt HM⟩

theorem fixedSpin_axis_physical_density_C1_of_sigma_cap_p96 {Λ J A δ M Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hcap:0<Rcap):
    ∃R>0,R≤Rcap∧R≤1∧∃C L:ℝ≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→PhysicalSigmaCap S M→
      ∀(north:Bool)(c:ℝ),4*R≤c→c+4*R≤S.μ*Real.pi→
      let q:=axisPhysicalDensityLift4 S north c
      let p:=fun z:E₂=>axisPhysicalDensityProfile S north c (z 0,z 1)
      let K:=euclideanNewtonHarnackConstant 2
      ball (0:E₄) (4*R)⊆axisPhysicalDensityDomain4 S c∧
      0<q 0∧0<p 0∧
      NormalizedDensityC1DataAt (densityNormalizedAt q 0) 0 (R/32) K C L (15/16)∧
      NormalizedDensityC1DataAt (densityNormalizedAt p 0) 0 (R/32) K C L (15/16):=by
  exact fixedSpin_axis_physical_density_C1_of_sigma_cap_at (A:=A) (M:=M) (Rcap:=Rcap) (pExp:=96) (by norm_num)
    (Real.holderConjugate_iff.mpr (by norm_num) : (96:ℝ).HolderConjugate (96/95))
    (α:=15/16) (by norm_num) (by rw [←NNReal.coe_le_coe];norm_num)
    (by rw [←NNReal.coe_le_coe,Real.coe_toNNReal _ (by norm_num)];norm_num) hΛ hJ hδ hδπ hcap

/-- Actual open horizons retain their original Harnack margin
even if the radius is reduced for the common Hölder exponent. -/
theorem fixedSpin_horizon_physical_density_C1_of_sigma_cap_at_with_margin_cap {Λ J A M Rcap:ℝ}
    {pExp qExp:ℝ}(hpExp:6<pExp)(hpq:pExp.HolderConjugate qExp)
    {α:ℝ≥0}(hα0:0<α)(hα1:α≤1)(hαp:α≤Real.toNNReal (1-6/pExp))
    (hΛ:0<Λ)(hJ:J≠0)(hcap:0<Rcap):
    ∃margin>0,margin≤Rcap∧∃R>0,R≤margin∧R≤1∧∃C L:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→PhysicalSigmaCap S M→
      ∀(right:Bool)(c:ℝ),4*margin≤c→c+4*margin≤Real.pi→
      let q:=horizonDensityLift4 S right
      let p:=fun z:E₂=>horizonDensityProfile S right (z 0,z 1)
      let c4:=nativeOpenHorizonCenter4 c
      let c2:=microscopicEuclidean (0,c)
      let K:=euclideanNewtonHarnackConstant 2
      ball c4 (4*R)⊆horizonDensityDomain4 S∧
      0<q c4∧0<p c2∧
      NormalizedDensityC1DataAt (densityNormalizedAt q c4) c4 (R/32) K C L α∧
      NormalizedDensityC1DataAt (densityNormalizedAt p c2) c2 (R/32) K C L α:=by
  obtain ⟨R0,hR0,hR0cap,_,_,H⟩:=fixedSpin_horizon_physical_density_harnack_with_radius_cap (A:=A) hΛ hJ hcap
  let R:=min R0 1
  let K:=euclideanNewtonHarnackConstant 2
  have hK:1≤K:=by norm_num [K,euclideanNewtonHarnackConstant]
  have hR:0<R:=by dsimp[R];positivity
  have hR1:R≤1:=min_le_right _ _
  have hRR:R≤R0:=min_le_left _ _
  obtain ⟨C,L,HC⟩:=normalizedDensity_C1_of_bounded_potential_at (n:=4) (by norm_num)
    (by linarith : (4:ℝ)<pExp) hpq hα0 hα1
    (hαp.trans (Real.toNNReal_mono (by
      have H:0<pExp:=hpq.pos
      gcongr; norm_num))) hR hR1 hK (U:=2*Λ*Real.exp (2*M)) (by positivity)
  refine ⟨R0,hR0,hR0cap,R,hR,hRR,hR1,C,L,?_⟩
  intro S T hS hT hAl hAr hσ right c hc hc' q p c4 c2 K'
  obtain ⟨hsub,_,_,_,_,_,hcmp⟩:=H S T hS hT hAl hAr right c hc hc'
  have hsubR:ball c4 (4*R)⊆horizonDensityDomain4 S:=
    (ball_subset_ball (by linarith)).trans hsub
  have hq:0<q c4:=horizonDensityLift4_pos S right (hsubR (mem_ball_self (by positivity)))
  have hs:=horizonDensityLift4_smooth S right
  have HCq:=HC c4 q (horizonDensityPotential4 S right) hs
    (horizonDensityPotential4_smooth S right) hq
    (fun z hz=>hcmp z (closedBall_subset_closedBall hRR hz))
    (fun z hz=>by
      have H:=hsubR (ball_subset_ball (by linarith) hz)
      exact ⟨(horizonDensityPotential4_cap S right hΛ hS hσ H).1,
        (horizonDensityPotential4_cap S right hΛ hS hσ H).2,
        horizonDensityLift4_equation S T right H⟩)
  have E:q∘densityMeridianSection4=p:=funext (horizonPhysicalDensityMeridian_eq S right)
  have hcEq:densityMeridianSection4 c2=c4:=densityMeridianSection4_horizonCenter c
  have hq0:q c4=p c2:=by rw [←hcEq];exact congrFun E _
  have HH:NormalizedDensityC1DataAt (densityNormalizedAt q c4) (densityMeridianSection4 c2) (R/32) K C L α:=hcEq.symm ▸ HCq
  have hu:ContDiff ℝ ∞ (densityNormalizedAt q c4):=hs.div_const _
  have HF:=NormalizedDensityC1DataAt.comp_section densityMeridianSection4 densityMeridianSection4_opNorm
    densityMeridianSection4_norm (u:=densityNormalizedAt q c4) (c:=c2) (r:=R/32) (C:=C) (L:=L) (α:=α)
    (by linarith : 0<K) hu HH
  have Eq:densityNormalizedAt q c4∘densityMeridianSection4=densityNormalizedAt p c2:=by
    funext z
    change q (densityMeridianSection4 z)/q c4=p z/p c2
    rw [show q (densityMeridianSection4 z)=p z from congrFun E z,hq0]
  rw [Eq] at HF
  exact ⟨hsubR,hq,hq0 ▸ hq,HCq,HF⟩

theorem fixedSpin_horizon_physical_density_C1_of_sigma_cap_at {Λ J A M:ℝ}
    {pExp qExp:ℝ}(hpExp:6<pExp)(hpq:pExp.HolderConjugate qExp)
    {α:ℝ≥0}(hα0:0<α)(hα1:α≤1)(hαp:α≤Real.toNNReal (1-6/pExp))
    (hΛ:0<Λ)(hJ:J≠0):
    ∃margin>0,∃R>0,R≤margin∧R≤1∧∃C L:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→PhysicalSigmaCap S M→
      ∀(right:Bool)(c:ℝ),4*margin≤c→c+4*margin≤Real.pi→
      let q:=horizonDensityLift4 S right
      let p:=fun z:E₂=>horizonDensityProfile S right (z 0,z 1)
      let c4:=nativeOpenHorizonCenter4 c
      let c2:=microscopicEuclidean (0,c)
      let K:=euclideanNewtonHarnackConstant 2
      ball c4 (4*R)⊆horizonDensityDomain4 S∧
      0<q c4∧0<p c2∧
      NormalizedDensityC1DataAt (densityNormalizedAt q c4) c4 (R/32) K C L α∧
      NormalizedDensityC1DataAt (densityNormalizedAt p c2) c2 (R/32) K C L α:=by
  obtain ⟨margin,hm,_,R,hR,hRm,hR1,C,L,H⟩:=
    fixedSpin_horizon_physical_density_C1_of_sigma_cap_at_with_margin_cap (A:=A) (M:=M)
      (Rcap:=1) hpExp hpq hα0 hα1 hαp hΛ hJ (by norm_num)
  exact ⟨margin,hm,R,hR,hRm,hR1,C,L,H⟩


theorem fixedSpin_horizon_physical_density_C1_of_sigma_cap {Λ J A M:ℝ}
    (hΛ:0<Λ)(hJ:J≠0):
    ∃margin>0,∃R>0,R≤margin∧R≤1∧∃C L:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→PhysicalSigmaCap S M→
      ∀(right:Bool)(c:ℝ),4*margin≤c→c+4*margin≤Real.pi→
      let q:=horizonDensityLift4 S right
      let p:=fun z:E₂=>horizonDensityProfile S right (z 0,z 1)
      let c4:=nativeOpenHorizonCenter4 c
      let c2:=microscopicEuclidean (0,c)
      let K:=euclideanNewtonHarnackConstant 2
      ball c4 (4*R)⊆horizonDensityDomain4 S∧
      0<q c4∧0<p c2∧
      NormalizedDensityC1Data (densityNormalizedAt q c4) c4 (R/32) K C L∧
      NormalizedDensityC1Data (densityNormalizedAt p c2) c2 (R/32) K C L:=by
  obtain ⟨margin,hm,R,hR,hRm,hR1,C,L,H⟩:=fixedSpin_horizon_physical_density_C1_of_sigma_cap_at (A:=A) (M:=M) (pExp:=48) (by norm_num)
    (Real.holderConjugate_iff.mpr (by norm_num) : (48:ℝ).HolderConjugate (48/47))
    (α:=7/8) (by norm_num) (by rw [←NNReal.coe_le_coe];norm_num)
    (by rw [←NNReal.coe_le_coe,Real.coe_toNNReal _ (by norm_num)];norm_num) hΛ hJ
  refine ⟨margin,hm,R,hR,hRm,hR1,C,L,?_⟩
  intro S T hS hT hAl hAr hσ right c hc hc'
  obtain ⟨hdom,hq,hp,HL,HM⟩:=H S T hS hT hAl hAr hσ right c hc hc'
  exact ⟨hdom,hq,hp,NormalizedDensityC1Data.ofAt HL,NormalizedDensityC1Data.ofAt HM⟩

theorem fixedSpin_horizon_physical_density_C1_of_sigma_cap_p96_with_margin_cap {Λ J A M Rcap:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hcap:0<Rcap):
    ∃margin>0,margin≤Rcap∧∃R>0,R≤margin∧R≤1∧∃C L:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→PhysicalSigmaCap S M→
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
  exact fixedSpin_horizon_physical_density_C1_of_sigma_cap_at_with_margin_cap (A:=A) (M:=M) (pExp:=96) (by norm_num)
    (Real.holderConjugate_iff.mpr (by norm_num) : (96:ℝ).HolderConjugate (96/95))
    (α:=15/16) (by norm_num) (by rw [←NNReal.coe_le_coe];norm_num)
    (by rw [←NNReal.coe_le_coe,Real.coe_toNNReal _ (by norm_num)];norm_num) hΛ hJ hcap

theorem fixedSpin_horizon_physical_density_C1_of_sigma_cap_p96 {Λ J A M:ℝ}
    (hΛ:0<Λ)(hJ:J≠0):
    ∃margin>0,∃R>0,R≤margin∧R≤1∧∃C L:ℝ≥0,
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→PhysicalSigmaCap S M→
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
  exact fixedSpin_horizon_physical_density_C1_of_sigma_cap_at (A:=A) (M:=M) (pExp:=96) (by norm_num)
    (Real.holderConjugate_iff.mpr (by norm_num) : (96:ℝ).HolderConjugate (96/95))
    (α:=15/16) (by norm_num) (by rw [←NNReal.coe_le_coe];norm_num)
    (by rw [←NNReal.coe_le_coe,Real.coe_toNNReal _ (by norm_num)];norm_num) hΛ hJ

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
