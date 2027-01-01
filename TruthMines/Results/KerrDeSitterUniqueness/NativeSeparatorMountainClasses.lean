/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSeparatorSpace
public import Mathlib.Topology.Path
public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-! # Strict path classes of a relaxed perimeter below a finite level

This is the compactness/interpolation portion of the planar min--max
argument. Every nonempty strict path class has a genuine local
minimum, by minimizing in a *fixed* compact sublevel. We make no
assertion here that ordinary metric closures of distinct strict
classes cannot meet below the level without such a uniform cost gap.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped ENNReal Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator

variable {X:Type*}[MetricSpace X]

/-- A real continuous path with supremum strictly below the level. -/
def JoinsBelow (P:X→ℝ≥0∞)(c:ℝ≥0∞)(x y:X):Prop:=
  ∃γ:Path x y,∃ b<c,∀t, P (γ t)≤b

def perimeterInterpolation (P:X→ℝ≥0∞):Prop:=
  ∀ b c:ℝ≥0∞,b<c→c<⊤→∃δ:ℝ,0<δ∧
    ∀x y:X,P x≤b→P y≤b→dist x y<δ→JoinsBelow P c x y

theorem joinsBelow_refl {P:X→ℝ≥0∞}{c:ℝ≥0∞}{x:X}(hx:P x<c):
    JoinsBelow P c x x:=⟨Path.refl x,P x,hx,fun _=>le_rfl⟩

theorem joinsBelow_symm {P:X→ℝ≥0∞}{c:ℝ≥0∞}{x y:X}(h:JoinsBelow P c x y):
    JoinsBelow P c y x:=by
  obtain ⟨γ,b,hb,hh⟩:=h
  exact ⟨γ.symm,b,hb,fun t=>hh _⟩

theorem joinsBelow_trans {P:X→ℝ≥0∞}{c:ℝ≥0∞}{x y z:X}
    (h:JoinsBelow P c x y)(h':JoinsBelow P c y z):JoinsBelow P c x z:=by
  obtain ⟨γ,b,hb,hh⟩:=h
  obtain ⟨η,d,hd,hi⟩:=h'
  refine ⟨γ.trans η,max b d,max_lt hb hd,?_⟩
  intro t
  rw [Path.trans_apply]
  split
  · exact (hh _).trans (le_max_left _ _)
  · exact (hi _).trans (le_max_right _ _)

theorem joinsBelow_lt {P:X→ℝ≥0∞}{c:ℝ≥0∞}{x y:X}(h:JoinsBelow P c x y):
    P x<c∧P y<c:=by
  obtain ⟨γ,b,hb,hh⟩:=h
  have hx:P x≤b:=by simpa using hh 0
  have hy:P y≤b:=by simpa using hh 1
  exact ⟨hx.trans_lt hb,hy.trans_lt hb⟩

theorem joinsBelow_of_uniform_cost_closure {P:X→ℝ≥0∞}{c b:ℝ≥0∞}
    (hI:perimeterInterpolation P)(hc:c<⊤)(hb:b<c){x z:X}
    (hz:P z≤b)(hcl:z∈closure {y|JoinsBelow P c x y∧P y≤b}):
    JoinsBelow P c x z:=by
  obtain ⟨δ,δp,HI⟩:=hI b c hb hc
  obtain ⟨y,hy,hd⟩:=Metric.mem_closure_iff.mp hcl δ δp
  exact joinsBelow_trans hy.1 (joinsBelow_symm (HI z y hz hy.2 hd))

theorem strictPathClass_has_localMinimum {P:X→ℝ≥0∞}{c:ℝ≥0∞}
    (hc:c<⊤)(hL:LowerSemicontinuous P)
    (hK:∀ b<⊤,IsCompact {x|P x≤b})(hI:perimeterInterpolation P)
    {x:X}(hx:P x<c):
    ∃y,JoinsBelow P c x y∧IsLocalMin P y∧P y≤P x:=by
  let A:={y|JoinsBelow P c x y∧P y≤P x}
  have xA:x∈A:=⟨joinsBelow_refl hx,le_rfl⟩
  have sub:closure A⊆{y|P y≤P x}:=
    closure_minimal (fun y hy=>hy.2) (hL.isClosed_preimage (P x))
  have C:IsCompact (closure A):=(hK (P x) (hx.trans hc)).of_isClosed_subset isClosed_closure sub
  obtain ⟨y,hy,hm⟩:=LowerSemicontinuousOn.exists_isMinOn
    ⟨x,subset_closure xA⟩ C (hL.lowerSemicontinuousOn (closure A))
  have yp:P y≤P x:=sub hy
  have xy:JoinsBelow P c x y:=joinsBelow_of_uniform_cost_closure hI hc hx yp hy
  refine ⟨y,xy,?_,yp⟩
  obtain ⟨δ,δp,HI⟩:=hI (P x) c hx hc
  filter_upwards [Metric.ball_mem_nhds y δp] with z hz
  by_contra! h
  have zp:P z≤P x:=h.le.trans yp
  have yz:JoinsBelow P c y z:=HI y z yp zp (by simpa [Metric.mem_ball,dist_comm] using hz)
  have zA:z∈A:=⟨joinsBelow_trans xy yz,zp⟩
  exact (not_lt.mpr (hm (subset_closure zA))) h

/-- Exactly the two minima give all strict classes. The conclusion is
about strict path classes, not their ordinary metric closures. -/
theorem strictPathClasses_two {P:X→ℝ≥0∞}{c:ℝ≥0∞}(hc:c<⊤)
    (hL:LowerSemicontinuous P)(hK:∀ b<⊤,IsCompact {x|P x≤b})
    (hI:perimeterInterpolation P){x₀ x₁:X}
    (h₀:P x₀<c)(h₁:P x₁<c)(hn:¬JoinsBelow P c x₀ x₁)
    (hmin:∀x,IsLocalMin P x→x=x₀∨x=x₁):
    ∀x,P x<c→
      (JoinsBelow P c x₀ x∧¬JoinsBelow P c x₁ x)∨
      (JoinsBelow P c x₁ x∧¬JoinsBelow P c x₀ x):=by
  intro x hx
  obtain ⟨y,xy,hm,_⟩:=strictPathClass_has_localMinimum hc hL hK hI hx
  rcases hmin y hm with rfl|rfl
  · exact Or.inl ⟨joinsBelow_symm xy,fun z=>hn (joinsBelow_trans (joinsBelow_symm xy) (joinsBelow_symm z))⟩
  · exact Or.inr ⟨joinsBelow_symm xy,fun z=>hn (joinsBelow_trans z xy)⟩

/-- The infimum of upper bounds of the actual continuous paths. -/
def separatorWidth (P:X→ℝ≥0∞)(x y:X):ℝ≥0∞:=
  sInf {b | ∃γ:Path x y, ∀t,P (γ t)≤b}

private theorem path_meets_middleSphere {x y:X}(γ:Path x y):
    ∃t:unitInterval,dist (γ t) x=dist x y/2:=by
  let f:=fun t:unitInterval=>dist (γ t) x
  have cf:Continuous f:=γ.continuous.dist continuous_const
  have C:IsPreconnected (range f):=isPreconnected_range cf
  have m₀:(0:ℝ)∈range f:=⟨0,by simp [f]⟩
  have m₁:dist x y∈range f:=⟨1,by simp [f,dist_comm]⟩
  have h:dist x y/2∈Icc (0:ℝ) (dist x y):=⟨by positivity,by linarith [dist_nonneg (x:=x) (y:=y)]⟩
  exact C.ordConnected.out m₀ m₁ h

theorem separatorWidth_strict_gap {P:X→ℝ≥0∞}(hL:LowerSemicontinuous P)
    (hK:∀ b<⊤,IsCompact {x|P x≤b})
    {x₀ x₁:X}(hne:x₀≠x₁){m B:ℝ≥0∞}(hB:B<⊤)
    (hglobal:∀x,m≤P x)(honly:∀x,P x=m→x=x₀∨x=x₁)
    (hpath:∃γ:Path x₀ x₁,∀t,P (γ t)≤B):
    m<separatorWidth P x₀ x₁∧separatorWidth P x₀ x₁≤B:=by
  let R:=dist x₀ x₁/2
  have rp:0<R:=half_pos (dist_pos.mpr hne)
  have rlt:R<dist x₀ x₁:=half_lt_self (dist_pos.mpr hne)
  let K:={x|P x≤B}∩{x|dist x x₀=R}
  have Kc:IsCompact K:=(hK B hB).inter_right (isClosed_eq (continuous_id.dist continuous_const) continuous_const)
  obtain ⟨γ,hγ⟩:=hpath
  obtain ⟨t,ht⟩:=path_meets_middleSphere γ
  obtain ⟨z,hz,hmin⟩:=LowerSemicontinuousOn.exists_isMinOn
    (show K.Nonempty from ⟨γ t,⟨hγ t,ht⟩⟩) Kc (hL.lowerSemicontinuousOn K)
  have mp:m<P z:=by
    refine lt_of_le_of_ne (hglobal z) (fun E=>?_ )
    have h:dist z x₀=R:=hz.2
    rcases honly z E.symm with H|H
    · rw [H,dist_self] at h
      linarith
    · rw [H,dist_comm x₁ x₀] at h
      linarith
  have bound:P z≤separatorWidth P x₀ x₁:=by
    apply le_sInf
    intro b hb
    rcases le_total B b with H|H
    · exact hz.1.trans H
    · obtain ⟨η,hη⟩:=hb
      obtain ⟨s,hs⟩:=path_meets_middleSphere η
      have ηK:η s∈K:=⟨(hη s).trans H,hs⟩
      exact (hmin ηK).trans (hη s)
  exact ⟨mp.trans_le bound,sInf_le ⟨γ,hγ⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.NativeSeparator
