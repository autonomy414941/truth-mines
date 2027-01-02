/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeUnitWindowHigherSourceAlgebra
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLocalWindowHolderAlgebra
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLocalWindowHolderAlgebra
import Mathlib.Tactic

/-! # Actual local source representatives

The existing quantitative algebra is applied to bounded Hölder
representatives of the original functions. On the strictly smaller
closed ball the actual first derivatives agree by equality of germs.
All source functions are the literal equations' constituent
expressions, with explicit lower-order normal quotient representatives.
No physical Poisson equation or bootstrap bound is inferred here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Topology ContDiff NNReal
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

variable {m:ℕ}{α:ℝ≥0}

/-- Equality of the literal planar first-jet products on the actual
open region of equality of the representatives. -/
private theorem matched_jetDot {k l:ℕ}{r:ℝ}{u v:E₂→ℝ}
    {U:BoundedHolder E₂ ℝ k α}{V:BoundedHolder E₂ ℝ l α}
    (hU:EqOn U u (closedBall 0 r))(hV:EqOn V v (closedBall 0 r))
    {x:E₂}(hx:x∈ball 0 r):
    unitWindowJetDot U V x=unitWindowJetDot u v x:=by
  unfold unitWindowJetDot
  apply Finset.sum_congr rfl
  intro i _
  rw [matched_partialDeriv hU i hx,matched_partialDeriv hV i hx]

/-- Uniform actual potential and negative potential times density.
No derivatives occur in these two expressions, so equality can
even be used on the original closed matching ball. -/
theorem unitWindow_local_potential_sources_uniform (hα:α≤1)(Λ:ℝ){N:ℝ}(hN:0≤N):
    ∃C≥0,∀(q σ:E₂→ℝ)(r r':ℝ),r' ≤ r →
      LocalWindowHolderRep (m+1) α q r N→LocalWindowHolderRep (m+1) α σ r N→
      LocalWindowHolderRep m α (fun x=>2*Λ*Real.exp (2*σ x)) r' C∧
      LocalWindowHolderRep m α (fun x=> -(2*Λ*Real.exp (2*σ x))*q x) r' C:=by
  obtain ⟨C,hC,HC⟩:=unitWindow_potential_sources_uniform (m:=m) hα Λ hN
  refine ⟨C,hC,?_⟩
  intro q σ r r' hr Hq Hσ
  obtain ⟨U,hU,hnU⟩:=Hq
  obtain ⟨V,hV,hnV⟩:=Hσ
  have hsub:closedBall (0:E₂) r'⊆closedBall 0 r:=closedBall_subset_closedBall hr
  obtain ⟨⟨Q,hQ,hnQ⟩,⟨F,hF,hnF⟩⟩:=HC U V hnU hnV (closedBall 0 r')
  refine ⟨⟨Q,?_,hnQ⟩,⟨F,?_,hnF⟩⟩
  · intro x hx
    simpa only [hV (hsub hx)] using hQ hx
  · intro x hx
    simpa only [hV (hsub hx),hU (hsub hx)] using hF hx

/-- Actual kinetic source in the original signed planar fields. The
coordinate weight is the true local coordinate, and the first-jet
polynomial is evaluated at the original field. -/
theorem unitWindow_local_kinetic_source_uniform (hα:α≤1)(axial:Bool)(i:Fin 2){N:ℝ}(hN:0≤N):
    ∃C≥0,∀(v z:E₂→ℝ)(r r':ℝ),r' < r → r' ≤ 1 →
      LocalWindowHolderRep (m+1) α v r N→LocalWindowHolderRep (m+1) α z r N→
      LocalWindowHolderRep m α (unitWindowKineticSource axial i v z) r' C:=by
  obtain ⟨C,hC,HC⟩:=unitWindow_kinetic_source_uniform (m:=m) hα axial i hN
  refine ⟨C,hC,?_⟩
  intro v z r r' hr hr1 Hv Hz
  obtain ⟨V,hV,hnV⟩:=Hv
  obtain ⟨Z,hZ,hnZ⟩:=Hz
  obtain ⟨T,hT,hnT⟩:=HC V Z hnV hnZ (closedBall 0 r') (closedBall_subset_closedBall hr1)
  refine ⟨T,?_,hnT⟩
  intro x hx
  have hxr:=closedBall_subset_closedBall hr.le hx
  have hx':x∈ball (0:E₂) r:=closedBall_subset_ball hr hx
  rw [hT hx]
  unfold unitWindowKineticSource
  rw [hV hxr,hZ hxr,matched_jetDot hZ hZ hx',matched_partialDeriv hZ i hx']

/-- Actual axial or lapse logarithm source. The already formed
lower-order potential, kinetic term and active normal quotient
need match only the smaller closed ball. The positive lower bound
is on the original density there. -/
theorem unitWindow_local_regular_log_source_uniform (hα:α≤1)(lapse:Bool){a N:ℝ}(ha:0<a)(hN:0≤N):
    ∃C≥0,∀(q f Q T hq:E₂→ℝ)(r r':ℝ),r' < r →
      LocalWindowHolderRep (m+1) α q r N→LocalWindowHolderRep (m+1) α f r N→
      LocalWindowHolderRep m α Q r' N→LocalWindowHolderRep m α T r' N→
      LocalWindowHolderRep m α hq r' N→(∀x∈closedBall 0 r',a≤q x)→
      LocalWindowHolderRep m α (unitWindowRegularLogSource lapse q f Q T hq) r' C:=by
  obtain ⟨C,hC,HC⟩:=unitWindow_regular_log_source_uniform (m:=m) hα lapse ha hN
  refine ⟨C,hC,?_⟩
  intro q f Q T hq r r' hr Hq Hf HQ HT Hh hpos
  obtain ⟨U,hU,hnU⟩:=Hq
  obtain ⟨V,hV,hnV⟩:=Hf
  obtain ⟨P,hP,hnP⟩:=HQ
  obtain ⟨W,hW,hnW⟩:=HT
  obtain ⟨D,hD,hnD⟩:=Hh
  have hsub:closedBall (0:E₂) r'⊆closedBall 0 r:=closedBall_subset_closedBall hr.le
  obtain ⟨F,hF,hnF⟩:=HC U V hnU hnV P W D hnP hnW hnD (closedBall 0 r')
    (fun x hx=>by rw [hU (hsub hx)];exact hpos x hx)
  refine ⟨F,?_,hnF⟩
  intro x hx
  have hx':x∈ball (0:E₂) r:=closedBall_subset_ball hr hx
  rw [hF hx]
  unfold unitWindowRegularLogSource
  rw [hP hx,hW hx,hD hx,hU (hsub hx),matched_jetDot hU hV hx']

/-- The actual fourth-order twist or unweighted twist source. Both
normal derivative quotients are explicit actual lower-order
representatives on the smaller ball. -/
theorem unitWindow_local_fourth_twist_source_uniform (hα:α≤1){a N:ℝ}(ha:0<a)(hN:0≤N):
    ∃C≥0,∀(q v z hq hv:E₂→ℝ)(r r':ℝ),r' < r →
      LocalWindowHolderRep (m+1) α q r N→LocalWindowHolderRep (m+1) α v r N→
      LocalWindowHolderRep (m+1) α z r N→
      LocalWindowHolderRep m α hq r' N→LocalWindowHolderRep m α hv r' N→
      (∀x∈closedBall 0 r',a≤q x)→
      LocalWindowHolderRep m α (unitWindowFourthTwistSource q v z hq hv) r' C:=by
  obtain ⟨C,hC,HC⟩:=unitWindow_fourth_twist_source_uniform (m:=m) hα ha hN
  refine ⟨C,hC,?_⟩
  intro q v z hq hv r r' hr Hq Hv Hz Hhq Hhv hpos
  obtain ⟨U,hU,hnU⟩:=Hq
  obtain ⟨V,hV,hnV⟩:=Hv
  obtain ⟨Z,hZ,hnZ⟩:=Hz
  obtain ⟨D,hD,hnD⟩:=Hhq
  obtain ⟨E,hE,hnE⟩:=Hhv
  have hsub:closedBall (0:E₂) r'⊆closedBall 0 r:=closedBall_subset_closedBall hr.le
  obtain ⟨F,hF,hnF⟩:=HC U V Z hnU hnV hnZ D E hnD hnE (closedBall 0 r')
    (fun x hx=>by rw [hU (hsub hx)];exact hpos x hx)
  refine ⟨F,?_,hnF⟩
  intro x hx
  have hx':x∈ball (0:E₂) r:=closedBall_subset_ball hr hx
  rw [hF hx]
  unfold unitWindowFourthTwistSource
  rw [hU (hsub hx),hZ (hsub hx),hD hx,hE hx,matched_jetDot hU hZ hx',matched_jetDot hV hZ hx']

/-- The actual signed conformal source. The lower-order kinetic
and the two true active normal quotient fields match the smaller
ball, while the actual derivative products are identified there
from the higher representative matches. -/
theorem unitWindow_local_conformal_source_uniform (hα:α≤1){N:ℝ}(hN:0≤N):
    ∃C≥0,∀(v l T hv hl:E₂→ℝ)(r r':ℝ),r' < r →
      LocalWindowHolderRep (m+1) α v r N→LocalWindowHolderRep (m+1) α l r N→
      LocalWindowHolderRep m α T r' N→LocalWindowHolderRep m α hv r' N→
      LocalWindowHolderRep m α hl r' N→
      LocalWindowHolderRep m α (unitWindowConformalSource v l T hv hl) r' C:=by
  obtain ⟨C,hC,HC⟩:=unitWindow_conformal_source_uniform (m:=m) hα hN
  refine ⟨C,hC,?_⟩
  intro v l T hv hl r r' hr Hv Hl HT Hhv Hhl
  obtain ⟨V,hV,hnV⟩:=Hv
  obtain ⟨L,hL,hnL⟩:=Hl
  obtain ⟨P,hP,hnP⟩:=HT
  obtain ⟨D,hD,hnD⟩:=Hhv
  obtain ⟨E,hE,hnE⟩:=Hhl
  obtain ⟨F,hF,hnF⟩:=HC V L hnV hnL P D E hnP hnD hnE (closedBall 0 r')
  refine ⟨F,?_,hnF⟩
  intro x hx
  have hx':x∈ball (0:E₂) r:=closedBall_subset_ball hr hx
  rw [hF hx]
  unfold unitWindowConformalSource
  rw [hP hx,hD hx,hE hx,matched_jetDot hL hV hx']

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
