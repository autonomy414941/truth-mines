/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerMatchedEdgeSubcritical
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerAnnularTrace
import Mathlib.Tactic

/-! # Conditional boundary subcriticality from actual annular moments

The current theorem uses an inward normal coordinate on either edge.
The exponential theorem uses a reflected angular coordinate. Their
literal diameter traces agree, since both have the same matched
reference and angular edge. The real annular density ceiling and
energy bounds are retained as independent inputs; they are not
consequences of the compactness hypotheses proved here.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff BigOperators ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The fixed annulus used by the actual boundary exponential theorem. -/
def matchedAnnularRadius : ℝ := Real.pi/64

/-- The remaining actual, unweighted moment conditions on the genuine
inward annulus. The matched density and orbit fields use exactly the
reference chosen in the existing subcriticality theorem. -/
structure NativeCornerMatchedAnnularMoments (S:Space)(T:GlobalTwist S)
    (left north upper:Bool)(r0 t D M1 M2:ℝ) : Prop where
  smoothCurrent : ContDiffOn ℝ ∞
    (logCornerHalfDiskCurrent S T left north upper r0
      (nativeCornerRetainedReference S T left north r0 t) t)
    (ball 0 (3*matchedAnnularRadius))
  densityCeiling : ∀z∈cornerUpperAnnulus matchedAnnularRadius,
    logCornerMatchedR S T left north r0 (nativeCornerRetainedReference S T left north r0 t)
      (logCornerCurrentChart upper t z)≤D
  densityGradient :
    let f:=logCornerMatchedR S T left north r0 (nativeCornerRetainedReference S T left north r0 t)
    let g:=fun z:E₂=>currentNorm (fun i=>orbD i f) (logCornerCurrentChart upper t z)
    IntegrableOn g (cornerUpperAnnulus matchedAnnularRadius) volume ∧
      (∫z in cornerUpperAnnulus matchedAnnularRadius,g z)≤M1
  regularEnergy :
    let m:=nativeCornerRetainedReference S T left north r0 t
    let f:=if upper then logCornerMatchedP S T left north r0 m else logCornerMatchedA S left north r0 m
    let g:=fun z:E₂=>currentNorm (fun i=>orbD i f) (logCornerCurrentChart upper t z)^2
    IntegrableOn g (cornerUpperAnnulus matchedAnnularRadius) volume ∧
      (∫z in cornerUpperAnnulus matchedAnnularRadius,g z)≤M2
  twistEnergy :
    let g:=fun z:E₂=>logCornerTwistSource S T left north r0 (logCornerCurrentChart upper t z)
    IntegrableOn g (cornerUpperAnnulus matchedAnnularRadius) volume ∧
      (∫z in cornerUpperAnnulus matchedAnnularRadius,g z)≤M2

/-- The two actual charts have the same potential on the diameter,
despite their opposite angular signs at the horizon. -/
theorem nativeCornerMatchedEdgeQ_trace_eq (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    (r0 B t x:ℝ):
    nativeCornerMatchedEdgeQ S T left north upper r0 B t (x•stdBasis 0)=
      cornerRetainedOrbitW S T left north upper r0 B (t+x,cornerNormalOffset upper)-
        nativeCornerRetainedReference S T left north r0 t:=by
  unfold nativeCornerMatchedEdgeQ cornerMatchedEdgePull
  rw [Function.comp_apply,cornerMatchedEdgeEquiv_apply]
  simp [stdBasis]

private theorem matchedAnnulus_twist_bound (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    {r0 δ B t:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)(hrδ:r0≤δ)
    (ht:2≤t)(hb:∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)
    {z:E₂}(hz:z∈cornerUpperAnnulus matchedAnnularRadius):
    |logCornerB S T left north r0 (logCornerCurrentChart upper t z)|≤B:=by
  have hnorm:‖z‖<2*matchedAnnularRadius:=by
    simpa only [mem_ball,dist_zero_right] using hz.1.1
  have hx:=abs_lt.mp ((microscopic_coordinate_abs_le z 0).trans_lt hnorm)
  have hy:=abs_lt.mp ((microscopic_coordinate_abs_le z 1).trans_lt hnorm)
  have hpos:0<z 1:=hz.2
  have hθ:cornerNormalOffset upper+cornerNormalSign upper*z 1∈Ioo 0 (Real.pi/2):=by
    dsimp [matchedAnnularRadius] at hy
    cases upper <;> simp [cornerNormalOffset,cornerNormalSign] <;>
      constructor <;> linarith [Real.pi_pos]
  have htime:0≤t+z 0:=by dsimp [matchedAnnularRadius] at hx;linarith [Real.pi_lt_four]
  have h:=logCornerMap_mem_collar S left north hr hrx hry
    (z:=logCornerCurrentChart upper t z) htime hθ
  unfold logCornerB
  apply hb north
  cases north <;> simp [relativeAxisCollar,relativeAxisCollarLower,relativeAxisCollarUpper] at h ⊢
  · exact ⟨h.1,by linarith [h.2.1],h.2.2⟩
  · exact ⟨h.1,h.2.1,h.2.2.trans hrδ⟩

/-- Actual trace input for the strict mass threshold, derived directly
from the independent annular moments and the original geometric collar. -/
theorem nativeCornerMatchedEdge_trace_of_annularMoments
    (S:Space)(T:GlobalTwist S)(left north upper:Bool)
    {r0 δ B t D M1 M2:ℝ}(hr:0<r0)(hrx:r0<S.μ*Real.pi)(hry:r0<Real.pi)(hrδ:r0≤δ)
    (ht:2≤t)(hB:0≤B)(hD:0≤D)(hM1:0≤M1)(hM2:0≤M2)
    (hb:∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)
    (ha:NativeCornerMatchedAnnularMoments S T left north upper r0 t D M1 M2):
    let q:=nativeCornerMatchedEdgeQ S T left north upper r0 B t
    let R:=matchedAnnularRadius
    let H:=(M1+2*D*(1+B)*(Real.sqrt M2*Real.sqrt (volume.real (cornerUpperAnnulus R))))/R+1
    IntegrableOn (fun x:ℝ=>Real.exp (q (x•stdBasis 0))) (Ioo (-R) R) ∧
      (∫x in Ioo (-R) R,Real.exp (q (x•stdBasis 0)))≤H:=by
  let R:=matchedAnnularRadius
  let m:=nativeCornerRetainedReference S T left north r0 t
  have hR:0<R:=by unfold R matchedAnnularRadius;positivity
  have hRθ:2*R<Real.pi/2:=by unfold R matchedAnnularRadius;linarith [Real.pi_pos]
  have ht':2*R≤t:=by unfold R matchedAnnularRadius;linarith [Real.pi_lt_four]
  have htw:∀z∈cornerUpperAnnulus R,
      |logCornerB S T left north r0 (logCornerCurrentChart upper t z)|≤B:=
    fun z hz=>matchedAnnulus_twist_bound S T left north upper hr hrx hry hrδ ht hb hz
  have H:=logCorner_conditional_annular_trace S T left north upper hr hrx hry hR hRθ m t ht'
    hB hD hM1 hM2 ha.smoothCurrent htw ha.densityCeiling ha.densityGradient ha.regularEnergy ha.twistEnergy
  simp_rw [nativeCornerMatchedEdgeQ_trace_eq]
  exact H.2

/-- Conditional strict boundary threshold with the actual annular
moments in place of an assumed exponential edge trace.  The real
physical potential and the common matched reference are unchanged. -/
theorem nativeCornerMatchedEdge_subcritical_of_annularMoments {Λ r0 δ B d Mmax:ℝ}
    (hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)(hrδ:r0≤δ)(hδ:0<δ)
    (hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax):
    ∃tmin≥2,∀(S:ℕ→Space)(T:∀n,GlobalTwist (S n))(left north upper:Bool)(time:ℕ→ℝ)
      {D M1 M2:ℝ},0≤D→0≤M1→0≤M2→
      (∀ᶠ n in atTop,tmin≤time n∧(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
        (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
        nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax) →
      (∀ᶠ n in atTop,NativeCornerMatchedAnnularMoments (S n) (T n) left north upper r0 (time n) D M1 M2) →
      let R:=Real.pi/64
      let σ:=fun n=>nativeCornerMatchedEdgeSigma (S n) (T n) left north upper r0 (time n)
      let Q:=fun n=>cornerMatchedEdgePull upper (time n) (logCornerQ (S n) left north r0)
      ∃r∈Ioo (0:ℝ) R,∃s>2,∃C≥0,∀ᶠ n in atTop,
        IntegrableOn (fun z=>Real.exp (s*σ n z)) (ball 0 r) ∧
        (∫z in ball 0 r,Real.exp (s*σ n z))≤C ∧
        MemLp (Q n) (ENNReal.ofReal (s/2)) (volume.restrict (ball 0 r)) ∧
        IntegrableOn (fun z=>Q n z^(s/2)) (ball 0 r) ∧
        (∫z in ball 0 r,Q n z^(s/2))≤C:=by
  obtain ⟨tmin,htmin,H⟩:=nativeCornerMatchedEdge_subcritical hΛ hr hry hrδ hδ hδπ hB hd hMmax
  refine ⟨tmin,htmin,?_⟩
  intro S T left north upper time D M1 M2 hD hM1 hM2 hpar hann
  let R:=matchedAnnularRadius
  let Htrace:=(M1+2*D*(1+B)*(Real.sqrt M2*Real.sqrt (volume.real (cornerUpperAnnulus R))))/R+1
  apply H S T left north upper time Htrace hpar
  filter_upwards [hpar,hann] with n hp ha
  have hrx:r0<(S n).μ*Real.pi:=by linarith [hp.2.2.1,mul_pos (S n).μ_pos Real.pi_pos]
  have hry':r0<Real.pi:=by linarith [Real.pi_pos]
  exact nativeCornerMatchedEdge_trace_of_annularMoments (S n) (T n) left north upper hr hrx hry' hrδ
    (htmin.trans hp.1) hB hD hM1 hM2 hp.2.2.2.1 ha

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
