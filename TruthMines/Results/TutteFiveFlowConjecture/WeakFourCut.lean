module

public import TruthMines.Results.TutteFiveFlowConjecture.WeakFourIntersection

/-!
# Reduction of the weak oddness four case to local sign choices

In a loopless cubic cyclically 6-edge-connected graph, `fiveFlow_of_mark_choices` derives
a nowhere-zero 5-flow from `HasMarkChoices`, which only mentions signed unit assignments,
the four marks and local obstructions. The construction of these choices from an even
factor is in `WeakOddnessFourFiveFlow`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TutteFiveFlowConjecture.WeakFour

open TruthMines.Results.TutteFiveFlowUnitVectors

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
  {G : OrientedGraph V E} {B Z X : Finset V} {f : E → ℤ}

/-- No four vertices of the same sign have exactly six boundary edges. In a cubic graph
these are the four-vertex sets of one sign inducing exactly three edges. -/
def AvoidsFour (G : OrientedGraph V E) (B : Finset V) : Prop :=
  ∀ Q : Finset V, Q.card = 4 → (cutEdges G Q).card = 6 → |balance B Q| ≠ 4

/-- Some mark meets at least two edges that join a positive mark to a negative mark. -/
def TwoSpokes (G : OrientedGraph V E) (B Z : Finset V) : Prop :=
  ∃ v ∈ Z, 2 ≤ (incidentEdges G v ∩ (internalEdges G Z ∩ cutEdges G (Z ∩ B))).card

/-- The three outcomes of the mark construction. Some marked signed assignment `f` with
positive class `B` on marks `Z` satisfies one of the following.

* A vertex set contains exactly one positive and exactly one negative mark, and all its
  boundary edges carry zero.
* No four vertices of the same sign have exactly six boundary edges, and some mark meets
  two edges joining marks of opposite sign.
* No four vertices of the same sign have exactly six boundary edges, and the same holds
  for a second marked signed assignment `g` on the same marks that vanishes wherever `f`
  does and whose positive pair shares exactly one mark with the positive pair of `f`. -/
def HasMarkChoices (G : OrientedGraph V E) : Prop :=
  ∃ (B Z : Finset V) (f : E → ℤ), MarkedAssignment G B Z f ∧
    ((∃ U : Finset V, (Z ∩ B ∩ U).card = 1 ∧ ((Z \ B) ∩ U).card = 1 ∧
        ∀ e ∈ cutEdges G U, f e = 0) ∨
      (AvoidsFour G B ∧ (TwoSpokes G B Z ∨
        ∃ (C : Finset V) (g : E → ℤ), MarkedAssignment G C Z g ∧
          (∀ e, f e = 0 → g e = 0) ∧ (Z ∩ B ∩ C).card = 1 ∧ AvoidsFour G C)))

private lemma large_sides (h : MarkedAssignment G B Z f) (hX : BadShore G B Z f X)
    (ha : AvoidsFour G B) :
    4 < X.card ∧ 4 < (Finset.univ \ X).card := by
  have large : ∀ Q, |balance B Q| = 4 → (cutEdges G Q).card = 6 → 4 < Q.card := by
    intro Q hk hd
    have := balance_le B Q
    have hn : Q.card ≠ 4 := fun he => ha Q he hd hk
    omega
  constructor
  · exact large X (by rw [hX.imbalance]; decide) hX.six
  · exact large _ (by rw [h.opposite, abs_neg, hX.imbalance]; decide)
      (by rw [cutEdges_compl_eq_hub, hX.six])

private lemma no_spokes (hc : IsLooplessCubic G) (hcy : IsCyclicallyKEdgeConnected G 6)
    (h : MarkedAssignment G B Z f) (hX : BadShore G B Z f X)
    (ha : AvoidsFour G B) (ht : TwoSpokes G B Z) : False := by
  obtain ⟨v, _, htwo⟩ := ht
  have hsub : incidentEdges G v ∩ (internalEdges G Z ∩ cutEdges G (Z ∩ B)) ⊆
      cutEdges G X ∩ incidentEdges G v := by
    intro e he
    rw [← hX.marks] at he
    simp only [Finset.mem_inter, internalEdges, Finset.mem_filter, Finset.mem_univ, true_and,
      mem_cutEdges_iff, CrossesCut] at he ⊢
    tauto
  have hle := htwo.trans (Finset.card_le_card hsub)
  obtain ⟨hx,hy⟩ := large_sides h hX ha
  by_cases hv : v ∈ X
  · have := incident_bound hc hcy hX.six hx hy.le hv
    omega
  · have hnot := incident_bound hc hcy (X := Finset.univ \ X)
      (by rw [cutEdges_compl_eq_hub, hX.six]) hy (by simpa using hx.le)
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ v,hv⟩)
    rw [cutEdges_compl_eq_hub] at hnot
    omega

/-- A loopless cubic cyclically 6-edge-connected graph with the mark choices of
`HasMarkChoices` has a nowhere-zero integer 5-flow. -/
theorem fiveFlow_of_mark_choices (hc : IsLooplessCubic G) (hcy : IsCyclicallyKEdgeConnected G 6)
    (choices : HasMarkChoices G) : HasNowhereZeroIntFlow G 5 := by
  obtain ⟨B,Z,f,h,⟨U,hp,hm,hzero⟩ | ⟨ha,hrest⟩⟩ := choices
  · exact fiveFlow_of_separated_marks hc hcy h U hp hm hzero
  by_contra hno
  obtain ⟨X,hX⟩ := h.exists_saturated_six_cut hc hcy hno
  rcases hrest with ht | ⟨C,g,h',hs,hdiff,hb⟩
  · exact no_spokes hc hcy h hX ha ht
  obtain ⟨Y,hY⟩ := h'.exists_saturated_six_cut hc hcy hno
  have hl := large_sides h hX ha
  have hr := large_sides h' hY hb
  have := (crossing hc hcy h h' hX hY hs hdiff).1
  omega

end TruthMines.Results.TutteFiveFlowConjecture.WeakFour
