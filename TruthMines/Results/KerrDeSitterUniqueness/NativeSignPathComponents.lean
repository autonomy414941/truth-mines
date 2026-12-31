/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # Path connectedness of strict level sets

On a compact convex rectangle, every strict superlevel path component
contains a local maximum relative to the rectangle, obtained by taking
the maximum on its compact closure. The maximizing point actually lies
in the component because a small ball intersected with the rectangle
is convex and still lies in the strict superlevel set. If all such
maxima lie on the prescribed connected high-value edge, the entire
strict superlevel set is path connected.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric
open scoped Topology

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem strictLevel_pathConnected {D A:Set E}(DC:IsCompact D)(DV:Convex ℝ D)
    {f:E→ℝ}(fc:Continuous f){τ:ℝ}
    (hA:IsPathConnected A)(hAs:A⊆D∩{x|τ<f x})
    (hmax:∀q∈D,τ<f q→IsLocalMaxOn f D q→q∈A):
    IsPathConnected (D∩{x|τ<f x}):=by
  let U:=D∩{x|τ<f x}
  have near(q:E)(hq:q∈U):∃ε>0,Metric.ball q ε∩D⊆U:=by
    have O:IsOpen {x:E|τ<f x}:=isOpen_lt continuous_const fc
    obtain ⟨ε,hε,hsub⟩:=Metric.mem_nhds_iff.mp (O.mem_nhds hq.2)
    exact ⟨ε,hε,fun z hz=>⟨hz.2,hsub hz.1⟩⟩
  have reach(x:E)(hx:x∈U):∃q∈A,JoinedIn U x q:=by
    let C:=pathComponentIn U x
    have xC:x∈C:=mem_pathComponentIn_self hx
    have CU:C⊆U:=pathComponentIn_subset
    have CD:C⊆D:=fun z hz=>(CU hz).1
    have clD:closure C⊆D:=closure_minimal CD DC.isClosed
    have clC:IsCompact (closure C):=DC.of_isClosed_subset isClosed_closure clD
    obtain ⟨q,hq,hqmax⟩:=clC.exists_isMaxOn ⟨x,subset_closure xC⟩ fc.continuousOn
    have fq:τ<f q:=lt_of_lt_of_le hx.2 (hqmax (subset_closure xC))
    have qU:q∈U:=⟨clD hq,fq⟩
    obtain ⟨ε,hε,εU⟩:=near q qU
    let B:=Metric.ball q ε∩D
    have qB:q∈B:=⟨mem_ball_self hε,qU.1⟩
    have BP:IsPathConnected B:=((convex_ball _ _).inter DV).isPathConnected ⟨q,qB⟩
    have N:(Metric.ball q ε∩C).Nonempty:=mem_closure_iff_nhds.mp hq _ (ball_mem_nhds q hε)
    obtain ⟨r,hr⟩:=N
    have rB:r∈B:=⟨hr.1,CD hr.2⟩
    have rq:JoinedIn U r q:=(BP.joinedIn r rB q qB).mono εU
    have xq:JoinedIn U x q:=(show JoinedIn U x r from hr.2).trans rq
    have BC:B⊆C:=fun y hy=>xq.trans ((BP.joinedIn q qB y hy).mono εU)
    have lmax:IsLocalMaxOn f D q:=by
      have Hb:∀ᶠ y in 𝓝[D] q,y∈Metric.ball q ε:=nhdsWithin_le_nhds (ball_mem_nhds q hε)
      have HD:∀ᶠ y in 𝓝[D] q,y∈D:=self_mem_nhdsWithin
      change ∀ᶠ y in 𝓝[D] q,f y≤f q
      filter_upwards [Hb,HD] with y hy hd
      exact hqmax (subset_closure (BC ⟨hy,hd⟩))
    exact ⟨q,hmax q qU.1 fq lmax,xq⟩
  obtain ⟨x₀,hx₀⟩:=hA.nonempty
  refine ⟨x₀,hAs hx₀,fun y hy=>?_⟩
  obtain ⟨q,hq,hyq⟩:=reach y hy
  exact ((hA.joinedIn x₀ hx₀ q hq).mono hAs).trans hyq.symm

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
