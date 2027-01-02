/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-! # From strict nodal rays to disjoint disk crosscuts

Two disjoint signed paths connect pairs of rays away from the center.
Compactness gives a common positive distance from the center. Extend
both paths inward along their true signed rays to a smaller circle,
then invert about that circle. The result consists of two genuine
paths in the unit disk, with strictly interior nonendpoint parameters
and disjoint images. The angular crossing theorem is independent.
-/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric
open scoped Topology unitInterval

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def circleInverse (ε:ℝ)(x:E):E:=
  (ε/max (ε^2) (‖x‖^2))•x

theorem circleInverse_continuous {ε:ℝ}(hε:0<ε):Continuous (circleInverse (E:=E) ε):=
  (continuous_const.div (continuous_const.max (continuous_norm.pow 2))
    (fun _=>(lt_of_lt_of_le (sq_pos_of_pos hε) (le_max_left _ _)).ne')).smul continuous_id

theorem circleInverse_norm {ε:ℝ}(hε:0<ε){x:E}(hx:ε≤‖x‖):
    ‖circleInverse ε x‖=ε/‖x‖:=by
  have r:0<‖x‖:=lt_of_lt_of_le hε hx
  unfold circleInverse
  rw [max_eq_right (by nlinarith),norm_smul,Real.norm_eq_abs,abs_of_pos (div_pos hε (sq_pos_of_pos r))]
  field_simp [r.ne']

theorem circleInverse_ray {ε:ℝ}(hε:0<ε){v:E}(hv:‖v‖=1):
    circleInverse ε (ε•v)=v:=by
  unfold circleInverse
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hε,hv,mul_one,max_self,smul_smul]
  have E:ε/ε^2*ε=1:=by field_simp [hε.ne']
  rw [E,one_smul]

theorem circleInverse_inj {ε:ℝ}(hε:0<ε){x y:E}(hx:ε≤‖x‖)(hy:ε≤‖y‖)
    (h:circleInverse ε x=circleInverse ε y):x=y:=by
  have xp:0<‖x‖:=lt_of_lt_of_le hε hx
  have yp:0<‖y‖:=lt_of_lt_of_le hε hy
  have N:=congrArg norm h
  rw [circleInverse_norm hε hx,circleInverse_norm hε hy] at N
  have R:‖x‖=‖y‖:=by
    have H:= (div_eq_div_iff xp.ne' yp.ne').mp N
    exact mul_left_cancel₀ hε.ne' H.symm
  unfold circleInverse at h
  rw [R] at h
  let c:ℝ:=ε/max (ε^2) (‖y‖^2)
  have hc:c≠0:=div_ne_zero hε.ne' (lt_of_lt_of_le (sq_pos_of_pos hε) (le_max_left _ _)).ne'
  have H:=congrArg (fun z:E=>c⁻¹•z) h
  change c⁻¹•(c•x)=c⁻¹•(c•y) at H
  simpa only [smul_smul,inv_mul_cancel₀ hc,one_smul] using H

theorem radialSegment_apply (ε R:ℝ)(v:E)(t:unitInterval):
    Path.segment (ε•v) (R•v) t=((1-(t:ℝ))*ε+(t:ℝ)*R)•v:=by
  rw [Path.segment_apply,AffineMap.lineMap_apply_module,smul_smul,smul_smul,add_smul]

theorem extendRadialPath {ε R:ℝ}(hε:0<ε)(hR:ε<R){v w:E}(hv:‖v‖=1)(hw:‖w‖=1)
    {U:Set E}(hV:∀r∈Ioc (0:ℝ) R,r•v∈U)(hW:∀r∈Ioc (0:ℝ) R,r•w∈U)
    (γ:Path (R•v) (R•w))(hγ:∀t,γ t∈U)(hn:∀t,ε<‖γ t‖):
    ∃δ:Path (ε•v) (ε•w),(∀t,δ t∈U)∧(∀t,ε≤‖δ t‖)∧
      ∀t:unitInterval,0<(t:ℝ)→(t:ℝ)<1→ε<‖δ t‖:=by
  let A:=Path.segment (ε•v) (R•v)
  let B:=Path.segment (R•w) (ε•w)
  have Adata(t:unitInterval):A t∈U∧ε≤‖A t‖∧(0<(t:ℝ)→ε<‖A t‖):=by
    let k:ℝ:=(1-(t:ℝ))*ε+(t:ℝ)*R
    have k0:ε≤k:=by dsimp [k];nlinarith [t.2.1]
    have k1:k≤R:=by dsimp [k];nlinarith [t.2.2]
    have kp:=lt_of_lt_of_le hε k0
    have E:A t=k•v:=radialSegment_apply ε R v t
    rw [E,norm_smul,Real.norm_eq_abs,abs_of_pos kp,hv,mul_one]
    exact ⟨hV k ⟨kp,k1⟩,k0,fun ht=>by dsimp [k];nlinarith⟩
  have Bdata(t:unitInterval):B t∈U∧ε≤‖B t‖∧((t:ℝ)<1→ε<‖B t‖):=by
    let k:ℝ:=(1-(t:ℝ))*R+(t:ℝ)*ε
    have k0:ε≤k:=by dsimp [k];nlinarith [t.2.2]
    have k1:k≤R:=by dsimp [k];nlinarith [t.2.1]
    have kp:=lt_of_lt_of_le hε k0
    have E:B t=k•w:=radialSegment_apply R ε w t
    rw [E,norm_smul,Real.norm_eq_abs,abs_of_pos kp,hw,mul_one]
    exact ⟨hW k ⟨kp,k1⟩,k0,fun ht=>by dsimp [k];nlinarith⟩
  let δ:=A.trans (γ.trans B)
  have H(t:unitInterval):δ t∈U∧ε≤‖δ t‖∧
      (0<(t:ℝ)→(t:ℝ)<1→ε<‖δ t‖):=by
    unfold δ
    rw [Path.trans_apply]
    split_ifs with ht
    · let s:unitInterval:=⟨2*(t:ℝ),by constructor <;> linarith [t.2.1]⟩
      exact ⟨(Adata s).1,(Adata s).2.1,fun h0 _=>(Adata s).2.2 (by change 0<2*(t:ℝ);linarith)⟩
    · rw [Path.trans_apply]
      split_ifs with ht'
      · let s:unitInterval:=⟨2*(2*(t:ℝ)-1),by constructor <;> linarith⟩
        exact ⟨hγ s,(hn s).le,fun _ _=>hn s⟩
      · let s:unitInterval:=⟨2*(2*(t:ℝ)-1)-1,by constructor <;> linarith [t.2.2]⟩
        exact ⟨(Bdata s).1,(Bdata s).2.1,fun _ h1=>(Bdata s).2.2 (by change 2*(2*(t:ℝ)-1)-1<1;linarith)⟩
  exact ⟨δ,fun t=>(H t).1,fun t=>(H t).2.1,fun t=>(H t).2.2⟩

omit [NormedSpace ℝ E] in
theorem path_min_norm_pos {x y:E}(γ:Path x y)(hn:∀t:unitInterval,γ t≠0):
    ∃m>0,∀t, m≤‖γ t‖:=by
  obtain ⟨t,_,H⟩:=isCompact_univ.exists_isMinOn (Set.univ_nonempty : (univ:Set unitInterval).Nonempty)
    γ.continuous.norm.continuousOn
  exact ⟨‖γ t‖,norm_pos_iff.mpr (hn t),fun s=>H (mem_univ s)⟩

theorem disjoint_disk_paths_of_rays {R:ℝ}(hR:0<R){v0 v1 v2 v3:E}
    (hv0:‖v0‖=1)(hv1:‖v1‖=1)(hv2:‖v2‖=1)(hv3:‖v3‖=1)
    {U V:Set E}(hd:Disjoint U V)(hU0:0∉U)(hV0:0∉V)
    (h0:∀r∈Ioc (0:ℝ) R,r•v0∈U)
    (h2:∀r∈Ioc (0:ℝ) R,r•v2∈U)
    (h1:∀r∈Ioc (0:ℝ) R,r•v1∈V)
    (h3:∀r∈Ioc (0:ℝ) R,r•v3∈V)
    (γ:Path (R•v0) (R•v2))(η:Path (R•v1) (R•v3))
    (hγ:∀t,γ t∈U)(hη:∀t,η t∈V):
    ∃α:Path v0 v2,∃β:Path v1 v3,
      (∀t:unitInterval,0<(t:ℝ)→(t:ℝ)<1→‖α t‖<1)∧
      (∀t:unitInterval,0<(t:ℝ)→(t:ℝ)<1→‖β t‖<1)∧
      Disjoint (Set.range α) (Set.range β):=by
  obtain ⟨a,ap,ha⟩:=path_min_norm_pos γ (fun t h=>hU0 (h ▸ hγ t))
  obtain ⟨b,bp,hb⟩:=path_min_norm_pos η (fun t h=>hV0 (h ▸ hη t))
  let ε:=min (min a b) R/2
  have e:0<ε:=half_pos (lt_min (lt_min ap bp) hR)
  have ea:ε<a:=lt_of_lt_of_le (half_lt_self (lt_min (lt_min ap bp) hR)) (min_le_left _ _ |>.trans (min_le_left _ _))
  have eb:ε<b:=lt_of_lt_of_le (half_lt_self (lt_min (lt_min ap bp) hR)) (min_le_left _ _ |>.trans (min_le_right _ _))
  have eR:ε<R:=lt_of_lt_of_le (half_lt_self (lt_min (lt_min ap bp) hR)) (min_le_right _ _)
  obtain ⟨γ',G,Gn,Gs⟩:=extendRadialPath e eR hv0 hv2 h0 h2 γ hγ (fun t=>lt_of_lt_of_le ea (ha t))
  obtain ⟨η',H,Hn,Hs⟩:=extendRadialPath e eR hv1 hv3 h1 h3 η hη (fun t=>lt_of_lt_of_le eb (hb t))
  let α:Path v0 v2:= (γ'.map (circleInverse_continuous e)).cast
    (circleInverse_ray e hv0).symm (circleInverse_ray e hv2).symm
  let β:Path v1 v3:= (η'.map (circleInverse_continuous e)).cast
    (circleInverse_ray e hv1).symm (circleInverse_ray e hv3).symm
  refine ⟨α,β,?_,?_,?_⟩
  · intro t h0 h1
    change ‖circleInverse ε (γ' t)‖<1
    rw [circleInverse_norm e (Gn t)]
    exact (div_lt_one (lt_of_lt_of_le e (Gn t))).mpr (Gs t h0 h1)
  · intro t h0 h1
    change ‖circleInverse ε (η' t)‖<1
    rw [circleInverse_norm e (Hn t)]
    exact (div_lt_one (lt_of_lt_of_le e (Hn t))).mpr (Hs t h0 h1)
  · refine Set.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨s,hs⟩:=hx
    obtain ⟨t,ht⟩:=hy
    change circleInverse ε (γ' s)=x at hs
    change circleInverse ε (η' t)=x at ht
    have eq:=circleInverse_inj e (Gn s) (Hn t) (hs.trans ht.symm)
    exact Set.disjoint_left.mp hd (G s) (eq.symm ▸ H t)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
