/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingContradiction
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBoundedCornerContradiction
public import TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisContradiction
public import TruthMines.Results.KerrDeSitterUniqueness.NativePolarWindowCaseSelection
import Mathlib.Tactic

/-! # Uniform unweighted polar-window energy

If the actual uniform window bound fails, the finite individual
supremum and the exact near-maximal selection give a diverging
normalization sequence. There are precisely three cases: a
bounded corner, an escaping corner, or a physical axis interval.
Each has been excluded on its genuine reflected chart.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Function
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

theorem fixedSpin_polarWindow_uniform_of_parameters {Λ J A r0 δ B:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hr:0<r0)(hry:r0≤Real.pi/3)(hrδ:(5/4)*r0≤δ)
    (hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)
    (hparam:∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→ r0≤S.μ*Real.pi/2∧
        ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B):
    ∃C≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→ ∀w:NativePolarWindow,w.Valid S (r0/4)→
        nativePolarWindowEnergy S T r0 δ B w≤C:=by
  by_contra hh
  have hrδ0:r0≤δ:=by linarith
  have hry0:r0≤Real.pi/2:=by linarith [Real.pi_pos]
  have hd:0<r0/4:=by positivity
  have hbad:∀K≥0,∃ (S:Space)(T:GlobalTwist S)(w:NativePolarWindow),
      S.Λ=Λ∧T.J=J∧S.horizonAreaLeft≤A∧S.horizonAreaRight≤A∧w.Valid S (r0/4)∧
      K<nativePolarWindowEnergy S T r0 δ B w:=by
    intro K hK
    by_contra H
    apply hh
    refine ⟨K,hK,?_⟩
    intro S T hS hT hLe hRi w hw
    by_contra hin
    exact H ⟨S,T,w,hS,hT,hLe,hRi,hw,lt_of_not_ge hin⟩
  obtain ⟨S,T,w,hfamily,hM,hE⟩:=exists_nativePolarWindow_failure_sequence hr hry0 hrδ0
    hδ hδπ hB hd hparam hbad
  obtain ⟨ψ,hψ,hfamily',hM',hE',hcase⟩:=nativePolarWindow_failure_case_subsequence S T w hfamily hM hE
  let S':=S∘ψ
  let T':∀n,GlobalTwist (S' n):=fun n=>T (ψ n)
  have hp(n:ℕ):r0≤(S' n).μ*Real.pi/2∧
      ∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S' n) (T' n) north p|≤B:=
    hparam (S' n) (T' n) (hfamily' n).1 (hfamily' n).2.1 (hfamily' n).2.2.1 (hfamily' n).2.2.2
  rcases hcase with ⟨north,a,b,ha⟩|⟨left,north,t,ht,hlim⟩
  · have hav(n:ℕ):r0/4≤a n∧a n≤b n∧b n≤(S' n).μ*Real.pi-r0/4∧b n-a n≤1:=(ha n).2
    have he(n:ℕ):nativeCornerSequenceNormalization S' T' r0 δ B (r0/4) n/4<
        nativePolarWindowEnergy (S' n) (T' n) r0 δ B (.axis north (a n) (b n)):=by
      have H:=hE' n
      rw [(ha n).1] at H
      exact H
    exact nativeOpenAxis_failure_impossible hΛ hJ hr hry0 hrδ0 hδ hδπ hB S' T' north hfamily' hp a b hav hM' he
  · have he(n:ℕ):nativeCornerSequenceNormalization S' T' r0 δ B (r0/4) n/4<
        nativePolarWindowEnergy (S' n) (T' n) r0 δ B (.corner left north (t n)):=by
      have H:=hE' n
      rw [(ht n).1] at H
      exact H
    rcases hlim with ⟨L,hL⟩|hlim
    · have hL0:0≤L:=(ht 0).2.trans (hL 0)
      exact nativeBoundedCorner_failure_impossible hΛ hJ hr hry hrδ hδ hδπ hB hd le_rfl hL0
        S' T' left north hfamily' hp t (fun n=>⟨(ht n).2,hL n⟩) hM' he
    · exact nativeCornerEscaping_failure_impossible S' T' left north hr hry0 hrδ0 hδ hδπ hB hd hp t hlim hM' he

/-- Common positive radii and an actual uniform bound for every
valid corner or ordinary-axis window of the fixed-spin bounded-area
family. The radius is chosen strictly smaller than the original
common collar and modulus radius, so that the genuine outer seam
lies within the enlarged reflected chart. -/
theorem fixedSpin_polarWindow_uniform {Λ J A δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃r0>0,∃B≥0,∃C≥0,(5/4)*r0≤δ∧r0≤Real.pi/3∧
      ∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→S.horizonAreaLeft≤A→S.horizonAreaRight≤A→
        r0≤S.μ*Real.pi/2∧
        (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B)∧
        (∀w:NativePolarWindow,w.Valid S (r0/4)→nativePolarWindowEnergy S T r0 δ B w≤C):=by
  obtain ⟨r,hr,d,hd,B,hB,hrδ,hry,he,hparam⟩:=exists_nativePolarWindow_parameters (A:=A) hΛ hJ hδ hδ'
  let r0:=r/2
  have hr0:0<r0:=by dsimp [r0];positivity
  have hrad:(5/4)*r0≤δ:=by dsimp [r0];linarith
  have htheta:r0≤Real.pi/3:=by dsimp [r0];linarith [Real.pi_pos]
  have hparam'(S:Space)(T:GlobalTwist S)(hS:S.Λ=Λ)(hT:T.J=J)
      (hLe:S.horizonAreaLeft≤A)(hRi:S.horizonAreaRight≤A):
      r0≤S.μ*Real.pi/2∧∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist S T north p|≤B:=by
    obtain ⟨H,hb⟩:=hparam S T hS hT hLe hRi
    exact ⟨by dsimp [r0];linarith,hb⟩
  obtain ⟨C,hC,H⟩:=fixedSpin_polarWindow_uniform_of_parameters hΛ hJ hr0 htheta hrad hδ
    (by linarith [Real.pi_pos]:δ<Real.pi) hB hparam'
  refine ⟨r0,hr0,B,hB,C,hC,hrad,htheta,?_⟩
  intro S T hS hT hLe hRi
  exact ⟨(hparam' S T hS hT hLe hRi).1,(hparam' S T hS hT hLe hRi).2,H S T hS hT hLe hRi⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
