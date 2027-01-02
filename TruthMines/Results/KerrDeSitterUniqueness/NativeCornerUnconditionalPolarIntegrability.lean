/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveWindowExclusion
public import TruthMines.Results.KerrDeSitterUniqueness.NativeConditionalFullAxisCollar
public import TruthMines.Results.KerrDeSitterUniqueness.NativePolarNormalizationUpper
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisPhysicalExpThree
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarLimit
import Mathlib.Tactic

/-! # Actual uniformly short windows and physical cubic polar integrability

The verified filled Einstein contradiction excludes arbitrarily
long positive-density windows. Negating a short-window crossing
would give precisely that excluded class. The existing actual
first-crossing and exponential tail estimates thus have their
genuine missing hypothesis discharged. The fixed-spin polar
normalization supplies all original collar constants; the true
physical unit-window cubic integrability now holds unconditionally
within the fixed positive Λ, nonzero spin, bounded-area class.
No subsequent compactness equivalence is assumed or inferred. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- Original positive-density short-window crossing, obtained
without a positive-density limit or compactness premise. -/
theorem nativeCornerDensityMoment_uniform_short_windows
    {Λ r0 δ B d Mmax:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (left north:Bool)(e:ℝ)(he:0<e)(T₀:ℝ):
    ∃L≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ → r0≤S.μ*Real.pi/2 →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      ∃s∈Icc T₀ (T₀+L),nativeCornerDensityMoment S T left north r0 s<e:=by
  by_contra! H
  apply nativeCornerDensityMoment_no_long_positive_windows hΛ hr hry hrδ hδ hδπ hB hd hMmax
    he left north T₀
  intro L hL
  obtain ⟨S,T,hS,hrx,hB',hM,hD⟩:=H (2*L) (by positivity)
  exact ⟨S,T,T₀,le_rfl,hS,hrx,hB',hM,hD⟩

/-- Actual uniform exponential decay of the corner density moment
after the bounded initial interval, with no short-window premise. -/
theorem nativeCornerDensityMoment_uniform_decay
    {Λ J A r0 δ B d Mmax:ℝ}(hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (left north:Bool):
    ∃tmin≥2,∃C≥0,∀(S:Space)(T:GlobalTwist S)(t:ℝ),tmin≤t  →
      S.Λ=Λ → T.J=J → S.horizonAreaLeft≤A → S.horizonAreaRight≤A  →
      r0≤S.μ*Real.pi/2  →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B)  →
      nativePolarNormalization S T r0 δ B d≤Mmax  →
      deriv (nativeCornerDensityMoment S T left north r0) t≤
        -nativeCornerDensityMoment S T left north r0 t∧
      nativeCornerDensityMoment S T left north r0 t≤C*Real.exp (-t):=by
  apply nativeCornerDensityMoment_uniform_decay_of_short_windows hΛ hJ hr hry hrδ hδ hδπ hB hd hMmax left north
  intro e he T₀ _
  obtain ⟨L,hL,H⟩:=nativeCornerDensityMoment_uniform_short_windows hΛ hr hry hrδ hδ hδπ hB hd hMmax
    left north e he T₀
  exact ⟨L,hL,fun S T hS _ _ _ hrx hb hM=>H S T hS hrx hb hM⟩

/-- The full original-class near-axis physical unit-window bound,
now with the genuine four short-window hypotheses discharged. -/
theorem nativeOpenAxis_full_physical_clipped_unit_expThree_bound
    {Λ J A r0 δ B d Mmax:ℝ}(hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax):
    ∃δ'>0,δ'≤δ ∧ ∃C≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ → T.J=J → S.horizonAreaLeft≤A → S.horizonAreaRight≤A  →
      r0≤S.μ*Real.pi/2  →
      (∀north p,p∈relativeAxisCollar north δ → |nativeAxisNormalizedTwist S T north p|≤B) →
      nativePolarNormalization S T r0 δ B d≤Mmax →
      ∀(north:Bool)(x0:ℝ),
      let F:=fun z:E₂=>Real.exp (3*S.a (physicalTargetPoint S z))
      let P:=nativeOpenAxisPhysicalPackedRect north δ' (max x0 0) (min (x0+1) (S.μ*Real.pi))
      IntegrableOn F P volume ∧ (∫z in P,F z)≤C:=by
  apply nativeOpenAxis_full_physical_clipped_unit_expThree_bound_of_short_windows
    hΛ hJ hr hry hrδ hδ hδπ hB hd hMmax
  intro left north e he T₀ _
  obtain ⟨L,hL,H⟩:=nativeCornerDensityMoment_uniform_short_windows hΛ hr hry hrδ hδ hδπ hB hd hMmax
    left north e he T₀
  exact ⟨L,hL,fun S T hS _ _ _ hrx hb hM=>H S T hS hrx hb hM⟩

/-- The actual fixed-spin bounded-area physical polar integrability
estimate (P), first for either individual collar, and also for their
union. The original polar normalization and all collar constants
are supplied by the already verified uniform normalization theorem.
No extra physical class condition is required. -/
theorem fixedSpin_full_physical_clipped_unit_expThree_uniform
    {Λ J A δ:ℝ}(hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃δ'>0,δ'≤δ∧∃C≥0,∀(S:Space)(T:GlobalTwist S),
      S.Λ=Λ → T.J=J → S.horizonAreaLeft≤A → S.horizonAreaRight≤A →
      ∀x0:ℝ,
      let F:=fun z:E₂=>Real.exp (3*S.a (physicalTargetPoint S z))
      let P:=fun north:Bool=>nativeOpenAxisPhysicalPackedRect north δ' (max x0 0) (min (x0+1) (S.μ*Real.pi))
      (∀north:Bool,IntegrableOn F (P north) volume∧(∫z in P north,F z)≤C)∧
      IntegrableOn F (P false∪P true) volume∧(∫z in P false∪P true,F z)≤C:=by
  obtain ⟨r0,hr,B,hB,Mmax,hM,hrδ,hry,H⟩:=
    fixedSpin_polarNormalization_uniform (A:=A) hΛ hJ hδ hδ'
  obtain ⟨a,ha,haδ,C,hC,HC⟩:=nativeOpenAxis_full_physical_clipped_unit_expThree_bound
    (A:=A) (d:=r0/4) hΛ hJ hr (by linarith [Real.pi_pos]) (by linarith)
    hδ (by linarith [Real.pi_pos]) hB (by positivity) (by linarith)
  refine ⟨a,ha,haδ,2*C,by positivity,?_⟩
  intro S T hS hT hAl hAr x0 F P
  obtain ⟨hrx,hb,_,hM⟩:=H S T hS hT hAl hAr
  have HH(north:Bool):IntegrableOn F (P north) volume∧(∫z in P north,F z)≤C:=
    HC S T hS hT hAl hAr hrx hb hM north x0
  have hP(north:Bool):MeasurableSet (P north):=
    (axisPackedRect_compact north a (max x0 0) (min (x0+1) (S.μ*Real.pi))).measurableSet
  obtain ⟨hI,hUnion⟩:=nonneg_integral_union_bound (hP false) (hP true) (HH false).1 (HH true).1
    (fun z=>Real.exp_nonneg _)
  exact ⟨fun north=>⟨(HH north).1,(HH north).2.trans (by linarith)⟩,hI,
    hUnion.trans (by linarith [(HH false).2,(HH true).2])⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
