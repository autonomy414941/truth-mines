/- SPDX-License-Identifier: MIT -/
module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic

/-! # Conditional continuation of a single anchored time interval

This is the interval argument of the local product continuation.
The predicate is evaluated on one fixed family; the bounded-window
estimate and restart with the original anchor are explicit inputs.
In particular, a missing finite affine endpoint with unbounded
product time is not required to admit a restart. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- An actual good interval includes the original time zero. The
predicate keeps the fixed original anchor, rather than choosing
a new family at each time. -/
structure AnchoredGoodInterval (P:ℝ→Prop)(I:Set ℝ):Prop where
  open_set:IsOpen I
  convex:Convex ℝ I
  anchor:(0:ℝ)∈I
  good:∀t∈I,P t

def anchoredGoodTimeSet (P:ℝ→Prop):Set ℝ:=
  ⋃₀ {I:Set ℝ | AnchoredGoodInterval P I}

theorem AnchoredGoodInterval.subset_max {P:ℝ→Prop}{I:Set ℝ}
    (h:AnchoredGoodInterval P I):I⊆anchoredGoodTimeSet P:=
  subset_sUnion_of_mem h

theorem anchoredGoodTimeSet_good {P:ℝ→Prop}(hinit:∃I,AnchoredGoodInterval P I):
    AnchoredGoodInterval P (anchoredGoodTimeSet P):=by
  let C: Set (Set ℝ):={I | AnchoredGoodInterval P I}
  have hp:IsPreconnected (⋃₀ C):=
    isPreconnected_sUnion (0:ℝ) C (fun I h=>h.anchor)
      (fun I h=>h.convex.ordConnected.isPreconnected)
  obtain ⟨I,hI⟩:=hinit
  refine ⟨isOpen_sUnion (fun I h=>h.open_set),hp.ordConnected.convex,
    hI.subset_max hI.anchor,?_⟩
  intro t ht
  obtain ⟨J,hJ,htJ⟩:=mem_sUnion.mp ht
  exact hJ.good t htJ

/-- A good neighborhood of a limiting time overlaps the original
interval and therefore belongs to the same anchored interval. -/
theorem anchoredGoodTimeSet_contains_of_neighborhood {P:ℝ→Prop}
    (hinit:∃I,AnchoredGoodInterval P I)
    {t ε:ℝ}(ht:t∈closure (anchoredGoodTimeSet P))(hε:0<ε)
    (hP:∀r∈Ioo (t-ε) (t+ε),P r):
    t∈anchoredGoodTimeSet P:=by
  let M:=anchoredGoodTimeSet P
  let J:=Ioo (t-ε) (t+ε)
  have hM:=anchoredGoodTimeSet_good hinit
  obtain ⟨x,hx,hd⟩:=Metric.mem_closure_iff.mp ht ε hε
  rw [Real.dist_eq,abs_lt] at hd
  have hJ:x∈J:=⟨by linarith [hd.2],by linarith [hd.1]⟩
  have hpre:IsPreconnected (M∪J):=
    IsPreconnected.union' ⟨x,hx,hJ⟩ hM.convex.ordConnected.isPreconnected
      isPreconnected_Ioo
  have hU:AnchoredGoodInterval P (M∪J):=
    ⟨hM.open_set.union isOpen_Ioo,hpre.ordConnected.convex,
      Or.inl hM.anchor,fun r hr=>hr.elim (hM.good r) (hP r)⟩
  exact hU.subset_max (Or.inr ⟨by linarith,by linarith⟩)

private theorem open_has_both_sides {I:Set ℝ}(hI:IsOpen I){t:ℝ}(ht:t∈I):
    (∃a∈I,a<t)∧(∃b∈I,t<b):=by
  obtain ⟨r,hr,hR⟩:=Metric.mem_nhds_iff.mp (hI.mem_nhds ht)
  refine ⟨⟨t-r/2,hR ?_,by linarith⟩,⟨t+r/2,hR ?_,by linarith⟩⟩
  · rw [mem_ball,Real.dist_eq]
    have he:t-r/2-t= -(r/2):=by ring
    rw [he,abs_neg,abs_of_pos (half_pos hr)]
    linarith
  · rw [mem_ball,Real.dist_eq]
    have he:t+r/2-t=r/2:=by ring
    rw [he,abs_of_pos (half_pos hr)]
    linarith

private theorem open_sSup_not_mem {I:Set ℝ}(hI:IsOpen I)(hB:BddAbove I):sSup I∉I:=by
  intro h
  obtain ⟨b,hb,hlt⟩:=(open_has_both_sides hI h).2
  exact (not_lt_of_ge (le_csSup hB hb)) hlt

private theorem open_sInf_not_mem {I:Set ℝ}(hI:IsOpen I)(hB:BddBelow I):sInf I∉I:=by
  intro h
  obtain ⟨a,ha,hlt⟩:=(open_has_both_sides hI h).1
  exact (not_lt_of_ge (csInf_le hB ha)) hlt

/-- The genuine bounded-product-time estimate, kept as an input:
when the signed product time is bounded on an anchored good
interval, its affine time is bounded. -/
def AnchoredBoundedWindow (P:ℝ→Prop)(χ:ℝ→ℝ):Prop:=
  ∀I,AnchoredGoodInterval P I→∀L≥0,
    (∀t∈I,|χ t-χ 0|≤L)→BddAbove I∧BddBelow I

/-- The restart must extend the *same* original good predicate
through the missing endpoint of a bounded-product-time window.
The bound is part of the hypothesis, not a global affine
completeness assumption. -/
def AnchoredWindowRestart (P:ℝ→Prop)(χ:ℝ→ℝ):Prop:=
  ∀I,AnchoredGoodInterval P I→∀L≥0,
    (∀t∈I,|χ t-χ 0|≤L)→
    ∀t∈closure I,t∉anchoredGoodTimeSet P→
      ∃ε>0,∀r∈Ioo (t-ε) (t+ε),P r

private theorem anchoredGoodTimeSet_not_bddAbove_image {P:ℝ→Prop}{χ:ℝ→ℝ}
    (hinit:∃I,AnchoredGoodInterval P I)
    (hmono:StrictMonoOn χ (anchoredGoodTimeSet P))
    (hbox:AnchoredBoundedWindow P χ)(hrestart:AnchoredWindowRestart P χ):
    ¬BddAbove (χ '' anchoredGoodTimeSet P):=by
  let M:=anchoredGoodTimeSet P
  have hM:=anchoredGoodTimeSet_good hinit
  rintro ⟨C,hC⟩
  obtain ⟨a,ha,ha0⟩:=(open_has_both_sides hM.open_set hM.anchor).1
  let I:=M∩Ioi a
  have hI:AnchoredGoodInterval P I:=
    ⟨hM.open_set.inter isOpen_Ioi,hM.convex.inter (convex_Ioi _),
      ⟨hM.anchor,ha0⟩,fun t ht=>hM.good t ht.1⟩
  let L:=max |χ a-χ 0| |C-χ 0|
  have hL:0≤L:=(abs_nonneg _).trans (le_max_left _ _)
  have hbound:∀t∈I,|χ t-χ 0|≤L:=by
    intro t ht
    have hlow:χ a≤χ t:=(hmono ha ht.1 ht.2).le
    have hhigh:χ t≤C:=hC (mem_image_of_mem χ ht.1)
    apply abs_le.mpr
    have h1:|χ a-χ 0|≤L:=le_max_left _ _
    have h2:|C-χ 0|≤L:=le_max_right _ _
    constructor
    · linarith only [(neg_abs_le (χ a-χ 0)),h1,hlow]
    · linarith only [(le_abs_self (C-χ 0)),h2,hhigh]
  have hB: BddAbove I:=(hbox I hI L hL hbound).1
  let tb:=sSup I
  have hcl:tb∈closure I:=csSup_mem_closure ⟨0,hI.anchor⟩ hB
  have hb0:0≤tb:=le_csSup hB hI.anchor
  have hnot:tb∉M:=by
    intro h
    exact open_sSup_not_mem hI.open_set hB ⟨h,ha0.trans_le hb0⟩
  obtain ⟨ε,hε,hP⟩:=hrestart I hI L hL hbound tb hcl hnot
  exact hnot (anchoredGoodTimeSet_contains_of_neighborhood hinit
    (closure_mono (show I⊆M from inter_subset_left) hcl) hε hP)

private theorem anchoredGoodTimeSet_not_bddBelow_image {P:ℝ→Prop}{χ:ℝ→ℝ}
    (hinit:∃I,AnchoredGoodInterval P I)
    (hmono:StrictMonoOn χ (anchoredGoodTimeSet P))
    (hbox:AnchoredBoundedWindow P χ)(hrestart:AnchoredWindowRestart P χ):
    ¬BddBelow (χ '' anchoredGoodTimeSet P):=by
  let M:=anchoredGoodTimeSet P
  have hM:=anchoredGoodTimeSet_good hinit
  rintro ⟨C,hC⟩
  obtain ⟨b,hb,hb0⟩:=(open_has_both_sides hM.open_set hM.anchor).2
  let I:=M∩Iio b
  have hI:AnchoredGoodInterval P I:=
    ⟨hM.open_set.inter isOpen_Iio,hM.convex.inter (convex_Iio _),
      ⟨hM.anchor,hb0⟩,fun t ht=>hM.good t ht.1⟩
  let L:=max |C-χ 0| |χ b-χ 0|
  have hL:0≤L:=(abs_nonneg _).trans (le_max_left _ _)
  have hbound:∀t∈I,|χ t-χ 0|≤L:=by
    intro t ht
    have hlow:C≤χ t:=hC (mem_image_of_mem χ ht.1)
    have hhigh:χ t≤χ b:=(hmono ht.1 hb ht.2).le
    apply abs_le.mpr
    have h1:|C-χ 0|≤L:=le_max_left _ _
    have h2:|χ b-χ 0|≤L:=le_max_right _ _
    constructor
    · linarith only [(neg_abs_le (C-χ 0)),h1,hlow]
    · linarith only [(le_abs_self (χ b-χ 0)),h2,hhigh]
  have hB:BddBelow I:=(hbox I hI L hL hbound).2
  let tb:=sInf I
  have hcl:tb∈closure I:=csInf_mem_closure ⟨0,hI.anchor⟩ hB
  have h0b:tb≤0:=csInf_le hB hI.anchor
  have hnot:tb∉M:=by
    intro h
    exact open_sInf_not_mem hI.open_set hB ⟨h,h0b.trans_lt hb0⟩
  obtain ⟨ε,hε,hP⟩:=hrestart I hI L hL hbound tb hcl hnot
  exact hnot (anchoredGoodTimeSet_contains_of_neighborhood hinit
    (closure_mono (show I⊆M from inter_subset_left) hcl) hε hP)

/-- On the maximal anchored good interval, bounded-window
confinement and actual same-anchor restarts exclude any finite
endpoint of the *product-time image*. Only one side is truncated
when applying the bounded-window hypothesis. -/
theorem anchoredGoodTimeSet_surjective_of_continuation {P:ℝ→Prop}{χ:ℝ→ℝ}
    (hinit:∃I,AnchoredGoodInterval P I)
    (hχ:ContinuousOn χ (anchoredGoodTimeSet P))
    (hmono:StrictMonoOn χ (anchoredGoodTimeSet P))
    (hbox:AnchoredBoundedWindow P χ)(hrestart:AnchoredWindowRestart P χ):
    AnchoredGoodInterval P (anchoredGoodTimeSet P)∧
      StrictMonoOn χ (anchoredGoodTimeSet P)∧χ '' anchoredGoodTimeSet P=univ:=by
  have hM:=anchoredGoodTimeSet_good hinit
  have him:IsPreconnected (χ '' anchoredGoodTimeSet P):=
    hM.convex.ordConnected.isPreconnected.image χ hχ
  exact ⟨hM,hmono,him.eq_univ_of_unbounded
    (anchoredGoodTimeSet_not_bddBelow_image hinit hmono hbox hrestart)
    (anchoredGoodTimeSet_not_bddAbove_image hinit hmono hbox hrestart)⟩

/-- The same conditional conclusion when the actual product time
has a strictly positive derivative on the admitted interval. -/
theorem anchoredGoodTimeSet_surjective_of_positive_derivative {P:ℝ→Prop}{χ f:ℝ→ℝ}
    (hinit:∃I,AnchoredGoodInterval P I)
    (hχ:∀t∈anchoredGoodTimeSet P,HasDerivAt χ (f t) t∧0<f t)
    (hbox:AnchoredBoundedWindow P χ)(hrestart:AnchoredWindowRestart P χ):
    AnchoredGoodInterval P (anchoredGoodTimeSet P)∧
      StrictMonoOn χ (anchoredGoodTimeSet P)∧χ '' anchoredGoodTimeSet P=univ:=by
  have hM:=anchoredGoodTimeSet_good hinit
  have hc:ContinuousOn χ (anchoredGoodTimeSet P):=
    fun t ht=>(hχ t ht).1.continuousAt.continuousWithinAt
  have hm:StrictMonoOn χ (anchoredGoodTimeSet P):=by
    apply strictMonoOn_of_deriv_pos hM.convex hc
    intro t ht
    have H:=hχ t (interior_subset ht)
    rw [H.1.deriv]
    exact H.2
  exact anchoredGoodTimeSet_surjective_of_continuation hinit hc hm hbox hrestart

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
