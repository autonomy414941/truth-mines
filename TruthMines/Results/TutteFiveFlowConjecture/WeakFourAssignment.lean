module

public import TruthMines.Results.TutteFiveFlowConjecture.HubClawBipartiteCut

/-!
# Signed cut reduction for weak oddness four

A `MarkedAssignment` is an integer edge function with values in `{-1, 0, 1}` together
with a sign on every vertex and four marks, two of each sign, whose divergence is the
sign at a mark and twice the sign at every other vertex. Such assignments arise as
follows. Orient the complement of an even factor together with a partial matching in the
factor, with divergence a sign at the four marks and zero elsewhere, and reverse just
the matching. This module works directly with the local conditions, allowing degree
three at an isolate of the even factor.

* `MarkedAssignment.exists_saturated_six_cut`: in a loopless cubic cyclically
  6-edge-connected graph without a nowhere-zero 5-flow, every marked signed assignment
  has a `BadShore`, that is a vertex set of imbalance four with exactly six boundary
  edges, all of value one outwards, whose marks are exactly the two positive marks.
* `MarkedAssignment.shore_size`: in a loopless cubic cyclically 6-edge-connected graph
  with a marked signed assignment, a vertex set of imbalance four in absolute value with
  exactly six boundary edges has exactly four or at least eight vertices.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture.WeakFour

open TruthMines.Results.TutteFiveFlowUnitVectors

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]

/-- Sum of the signs on a vertex set, with positive class `B`. -/
def balance (B X : Finset V) : ℤ := ∑ x ∈ X, if x ∈ B then (1 : ℤ) else -1

omit [Fintype V] in
lemma balance_eq (B X : Finset V) :
    balance B X = ((X ∩ B).card : ℤ) - ((X \ B).card : ℤ) := by
  rw [balance, Finset.sum_ite, Finset.filter_mem_eq_inter, ← Finset.sdiff_eq_filter]
  simp [sub_eq_add_neg]

/-- Signed value pointing out of the shore, evaluated on a crossing edge. -/
def outward (G : OrientedGraph V E) (f : E → ℤ) (X : Finset V) (e : E) : ℤ :=
  if G.src e ∈ X then f e else -f e

/-- A marked signed assignment: `f` has values in `{-1, 0, 1}`, exactly two of the marks
`Z` lie in the positive class `B` and exactly two outside, and the divergence of `f` is
the sign of the vertex at a mark and twice the sign of the vertex elsewhere. It arises
from an orientation of the complement of an even factor together with a partial matching
by reversing the matching. -/
structure MarkedAssignment (G : OrientedGraph V E) (B Z : Finset V) (f : E → ℤ) : Prop where
  positive : (Z ∩ B).card = 2
  negative : (Z \ B).card = 2
  unit : ∀ e, |f e| ≤ 1
  div : ∀ v, (∑ e ∈ Finset.univ.filter (fun e => G.src e = v), f e) -
    (∑ e ∈ Finset.univ.filter (fun e => G.dst e = v), f e) =
      (if v ∈ Z then 1 else 2) * (if v ∈ B then (1 : ℤ) else -1)

variable {G : OrientedGraph V E} {B Z : Finset V} {f : E → ℤ}

omit [Fintype V] in
theorem MarkedAssignment.cut_sum (h : MarkedAssignment G B Z f) (X : Finset V) :
    ∑ e ∈ cutEdges G X, outward G f X e = 2 * balance B X - balance B (X ∩ Z) := by
  have hout : ∑ e ∈ outCutEdges G X, outward G f X e = ∑ e ∈ outCutEdges G X, f e :=
    Finset.sum_congr rfl fun _ he => ite_eq_left (Finset.mem_filter.mp he).2.1
  have hin : ∑ e ∈ inCutEdges G X, outward G f X e = ∑ e ∈ inCutEdges G X, -f e :=
    Finset.sum_congr rfl fun _ he => ite_eq_right (Finset.mem_filter.mp he).2.1
  have hcut := sum_vertex_netFlow_eq_cut_diff G X f
  rw [cutEdges, Finset.sum_union (disjoint_outCutEdges_inCutEdges G X), hout, hin,
    Finset.sum_neg_distrib, ← sub_eq_add_neg, ← neg_sub, ← hcut, ← Finset.sum_neg_distrib]
  rw [balance, balance, ← Finset.filter_mem_eq_inter (s := X) (t := Z), Finset.sum_filter,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [neg_sub, h.div v]
  by_cases hv : v ∈ Z <;> by_cases hb : v ∈ B <;> simp [hv, hb]

omit [Fintype V] in
lemma MarkedAssignment.outward_le (h : MarkedAssignment G B Z f) (X : Finset V) :
    ∀ e ∈ cutEdges G X, outward G f X e ≤ (1 : ℤ) := by
  intro e _
  have ht := abs_le.mp (h.unit e)
  unfold outward
  split <;> omega

omit [Fintype V] in
theorem MarkedAssignment.cut_le (h : MarkedAssignment G B Z f) (X : Finset V) :
    2 * balance B X - balance B (X ∩ Z) ≤ (cutEdges G X).card := by
  rw [← h.cut_sum]
  simpa using Finset.sum_le_sum (h.outward_le X)

theorem MarkedAssignment.balanced (h : MarkedAssignment G B Z f) :
    balance B Finset.univ = 0 := by
  have hs := h.cut_sum Finset.univ
  have hu : cutEdges G Finset.univ = ∅ := by ext; simp [mem_cutEdges_iff, CrossesCut]
  rw [hu, Finset.sum_empty, Finset.univ_inter, balance_eq B Z, h.positive, h.negative] at hs
  omega

theorem MarkedAssignment.opposite (h : MarkedAssignment G B Z f) (X : Finset V) :
    balance B (Finset.univ \ X) = -balance B X := by
  unfold balance
  rw [Finset.sum_sdiff_eq_sub (Finset.subset_univ X)]
  exact (congrArg (fun t => t - balance B X) h.balanced).trans (zero_sub _)

omit [Fintype V] in
lemma balance_le (B X : Finset V) : |balance B X| ≤ (X.card : ℤ) := by
  rw [balance_eq, abs_le]
  have hs := Finset.card_inter_add_card_sdiff X B
  constructor <;> omega

/-- In a loopless cubic graph without a nowhere-zero 5-flow, a marked signed assignment
has a vertex set violating the balanced valuation inequality. Taking a complement makes
its imbalance positive. -/
private theorem MarkedAssignment.violator (h : MarkedAssignment G B Z f)
    (hc : IsLooplessCubic G) (hno : ¬ HasNowhereZeroIntFlow G 5) :
    ∃ X, 3 * ((cutEdges G X).card : ℤ) < 5 * balance B X := by
  by_contra hn
  push Not at hn
  apply hno
  refine (cubic_hasNowhereZeroIntFlow_five_iff_balancedSignPartition hc).mpr ⟨B, fun X => ?_⟩
  have hp := hn X
  have hm := hn (Finset.univ \ X)
  rw [cutEdges_compl_eq_hub, h.opposite] at hm
  rw [← balance_eq]
  rcases le_total 0 (balance B X) with hpos | hneg
  · rw [abs_of_nonneg hpos]; exact hp
  · rw [abs_of_nonpos hneg]; exact hm

/-- The positive shore of a violating cut: a vertex set of imbalance four with exactly six
boundary edges, all of value one outwards, whose marks are exactly the positive marks. -/
structure BadShore (G : OrientedGraph V E) (B Z : Finset V) (f : E → ℤ) (X : Finset V) : Prop where
  imbalance : balance B X = 4
  six : (cutEdges G X).card = 6
  marks : X ∩ Z = Z ∩ B
  saturated : ∀ e ∈ cutEdges G X, outward G f X e = 1

/-- In a loopless cubic cyclically 6-edge-connected graph without a nowhere-zero 5-flow,
every marked signed assignment has a violating shore of imbalance four with exactly six
boundary edges, all saturated outwards. The marks on it are exactly the two positive
marks. -/
theorem MarkedAssignment.exists_saturated_six_cut (h : MarkedAssignment G B Z f)
    (hc : IsLooplessCubic G) (hcy : IsCyclicallyKEdgeConnected G 6)
    (hno : ¬ HasNowhereZeroIntFlow G 5) :
    ∃ X, BadShore G B Z f X := by
  obtain ⟨X, hbad⟩ := h.violator hc hno
  have hs := h.cut_le X
  have hsub : X ∩ Z ∩ B ⊆ Z ∩ B :=
    fun _ hv => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hv).1).2,
      (Finset.mem_inter.mp hv).2⟩
  have hp := Finset.card_le_card hsub
  rw [h.positive] at hp
  have ha := abs_le.mp (balance_le B X)
  have hb := abs_le.mp (balance_le B (Finset.univ \ X))
  rw [h.opposite] at hb
  have hd := t_add_two_le_cutEdges_of_cyclicallySixConnected hc hcy X (t := 1)
    le_rfl (by decide) (by omega) (by omega)
  obtain ⟨r, hr⟩ := even_card_add_cutEdges_of_isLooplessCubic hc X
  have hcard := Finset.card_inter_add_card_sdiff X B
  have hmark := Finset.card_inter_add_card_sdiff (X ∩ Z) B
  have hZsize := balance_eq B (X ∩ Z)
  have hXsize := balance_eq B X
  have hk : balance B X = 4 := by omega
  have hd6 : (cutEdges G X).card = 6 := by omega
  have hm : X ∩ Z = Z ∩ B := by
    have h₁ : X ∩ Z ∩ B = Z ∩ B := Finset.eq_of_subset_of_card_le hsub (by
      rw [h.positive]; omega)
    have h₂ : X ∩ Z ∩ B = X ∩ Z :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    exact h₂.symm.trans h₁
  refine ⟨X, hk, hd6, hm, ?_⟩
  apply (Finset.sum_eq_sum_iff_of_le (h.outward_le X)).mp
  rw [h.cut_sum, Finset.sum_const, nsmul_eq_mul, mul_one]
  omega

omit [Fintype V] in
private theorem MarkedAssignment.balance_bound (h : MarkedAssignment G B Z f) (X : Finset V) :
    2 * |balance B X| ≤ ((cutEdges G X).card : ℤ) + 2 := by
  have hn : ∀ e ∈ cutEdges G X, (-1 : ℤ) ≤ outward G f X e := by
    intro e _
    have ht := abs_le.mp (h.unit e)
    unfold outward
    split <;> omega
  have hlo := Finset.sum_le_sum hn
  rw [h.cut_sum, Finset.sum_const, nsmul_eq_mul, mul_neg_one] at hlo
  have hhi := h.cut_le X
  have hs : (X ∩ Z ∩ B).card ≤ 2 := by
    rw [← h.positive]
    apply Finset.card_le_card
    intro v hv
    simp only [Finset.mem_inter] at hv ⊢
    exact ⟨hv.1.2, hv.2⟩
  have ht : ((X ∩ Z) \ B).card ≤ 2 := by
    rw [← h.negative]
    apply Finset.card_le_card
    intro v hv
    simp only [Finset.mem_sdiff, Finset.mem_inter] at hv ⊢
    exact ⟨hv.1.2, hv.2⟩
  have hmark := balance_eq B (X ∩ Z)
  rcases le_total 0 (balance B X) with hp | hm
  · rw [abs_of_nonneg hp]; omega
  · rw [abs_of_nonpos hm]; omega

omit [Fintype V] in
private lemma erase_cut_bound (hc : IsLooplessCubic G) {X : Finset V} {v : V} (hv : v ∈ X) :
    (cutEdges G (X.erase v)).card + 2 * (cutEdges G X ∩ incidentEdges G v).card ≤
    (cutEdges G X).card + 3 := by
  have hsub : cutEdges G (X.erase v) ⊆
      (cutEdges G X \ incidentEdges G v) ∪ (incidentEdges G v \ cutEdges G X) := by
    intro e he
    simp only [mem_cutEdges_iff, CrossesCut, Finset.mem_erase, Finset.mem_union, Finset.mem_sdiff,
      incidentEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    have hl := hc.1 e
    by_cases hs : G.src e = v
    · have hd : G.dst e ≠ v := fun heq => hl (hs.trans heq.symm)
      simp [hs, hd, hv] at he ⊢
      exact he
    by_cases hd : G.dst e = v
    · simp [hs, hd, hv] at he ⊢
      exact he
    simp [hs, hd] at he ⊢
    exact he
  have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h₁ := Finset.card_sdiff_add_card_inter (cutEdges G X) (incidentEdges G v)
  have h₂ := Finset.card_sdiff_add_card_inter (incidentEdges G v) (cutEdges G X)
  rw [Finset.inter_comm, card_incidentEdges_of_isLooplessCubic hc] at h₂
  omega

/-- In a loopless cubic cyclically 6-edge-connected graph, if a vertex set with exactly
six boundary edges has at least five vertices and its complement has at least four, no
vertex of the set meets two boundary edges. -/
theorem incident_bound (hc : IsLooplessCubic G) (hcy : IsCyclicallyKEdgeConnected G 6)
    {X : Finset V} (hd : (cutEdges G X).card = 6)
    (hX : 4 < X.card) (hY : 4 ≤ (Finset.univ \ X).card)
    {v : V} (hv : v ∈ X) : (cutEdges G X ∩ incidentEdges G v).card ≤ 1 := by
  have he := erase_cut_bound hc hv
  have hk : 4 ≤ (X.erase v).card := by rw [Finset.card_erase_of_mem hv]; omega
  have hj : 4 ≤ (Finset.univ \ X.erase v).card := by
    refine hY.trans (Finset.card_le_card ?_)
    exact Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (Finset.erase_subset _ _)
  have := t_add_two_le_cutEdges_of_cyclicallySixConnected hc hcy (X.erase v) (by decide)
    le_rfl hk hj
  omega

omit [Fintype V] in
private lemma exists_minority (B X : Finset V) (hk : |balance B X| = 4) (hx : 4 < X.card) :
    ∃ v ∈ X, |balance B (X.erase v)| = 5 := by
  have he := balance_eq B X
  have hp := Finset.card_inter_add_card_sdiff X B
  rw [abs_eq (by decide : (0 : ℤ) ≤ 4)] at hk
  have her : ∀ v ∈ X, balance B (X.erase v) + (if v ∈ B then (1 : ℤ) else -1) =
      balance B X := fun v hv => Finset.sum_erase_add X _ hv
  rcases hk with h | h
  · obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (X \ B).card by omega)
    obtain ⟨hvX, hvB⟩ := Finset.mem_sdiff.mp hv
    have := her v hvX
    rw [ite_eq_right hvB] at this
    exact ⟨v,hvX,by rw [show balance B (X.erase v) = 5 by omega]; decide⟩
  · obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < (X ∩ B).card by omega)
    obtain ⟨hvX, hvB⟩ := Finset.mem_inter.mp hv
    have := her v hvX
    rw [ite_eq_left hvB] at this
    exact ⟨v,hvX,by rw [show balance B (X.erase v) = -5 by omega]; decide⟩

/-- In a loopless cubic cyclically 6-edge-connected graph with a marked signed assignment,
a vertex set of imbalance four in absolute value with exactly six boundary edges has
exactly four or at least eight vertices. -/
theorem MarkedAssignment.shore_size (h : MarkedAssignment G B Z f)
    (hc : IsLooplessCubic G) (hcy : IsCyclicallyKEdgeConnected G 6)
    {X : Finset V} (hk : |balance B X| = 4) (hd : (cutEdges G X).card = 6) :
    X.card = 4 ∨ 8 ≤ X.card := by
  have hb := balance_le B X
  by_cases hx : 4 < X.card
  · obtain ⟨v, hv, her⟩ := exists_minority B X hk hx
    have hv0 : (cutEdges G X ∩ incidentEdges G v).card = 0 := by
      have ht := erase_cut_bound hc hv
      have he := h.balance_bound (X.erase v)
      omega
    have hy : 4 ≤ (Finset.univ \ X).card := by
      have hh := balance_le B (Finset.univ \ X)
      rw [h.opposite, abs_neg] at hh
      omega
    let pick (e : E) := if G.src e ∈ X then G.src e else G.dst e
    have hmem : ∀ e ∈ cutEdges G X, pick e ∈ X ∧ e ∈ incidentEdges G (pick e) := by
      intro e he
      rcases (mem_cutEdges_iff G X e).mp he with he | he <;>
        simp [pick, incidentEdges, he.1, he.2]
    have hle : (cutEdges G X).card ≤ (X.erase v).card := by
      refine Finset.card_le_card_of_injOn pick (fun e he => ?_) (fun a ha b hb' heq => ?_)
      · obtain ⟨h₁,h₂⟩ := hmem e he
        refine Finset.mem_erase.mpr ⟨?_, h₁⟩
        intro heq
        rw [heq] at h₂
        have : 0 < (cutEdges G X ∩ incidentEdges G v).card :=
          Finset.card_pos.mpr ⟨e, Finset.mem_inter.mpr ⟨he, h₂⟩⟩
        omega
      · obtain ⟨haX,hae⟩ := hmem a ha
        have hbe := (hmem b hb').2
        rw [← heq] at hbe
        have hh := incident_bound hc hcy hd hx hy haX
        exact Finset.card_le_one.mp hh _ (Finset.mem_inter.mpr ⟨ha, hae⟩)
          _ (Finset.mem_inter.mpr ⟨hb', hbe⟩)
    rw [Finset.card_erase_of_mem hv] at hle
    obtain ⟨r, hr⟩ := even_card_add_cutEdges_of_isLooplessCubic hc X
    omega
  · omega

end TruthMines.Results.TutteFiveFlowConjecture.WeakFour
