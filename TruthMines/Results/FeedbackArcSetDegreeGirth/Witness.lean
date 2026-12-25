module

public import TruthMines.Results.FeedbackArcSetDegreeGirth.Statement
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# The 9-vertex witness `D₉` for `fas(4, 4) ≥ 5/18 > 1/4`

Exhibits the `2`-in, `2`-out oriented graph `D₉` on `Fin 9` with `18` arcs, directed girth `4`,
a double cover by nine directed `4`-cycles giving `fas(D₉) ≥ 5`, and an explicit `5`-arc feedback
arc set certified by a strict vertex ranking.
-/

@[expose] public section

namespace TruthMines.Results.FeedbackArcSetDegreeGirth

section General

variable {V : Type*}

/-- Along a walk in an arc set on which a ranking strictly increases, the ranking strictly
increases from the start to every later vertex. -/
theorem lt_of_walkArcs (S : Finset (V × V)) (r : V → ℕ) (hr : ∀ e ∈ S, r e.1 < r e.2) :
    ∀ (l : List V) (x : V), WalkArcs S x l → ∀ y ∈ l, r x < r y := by
  intro l
  induction l with
  | nil => intro x _ y hy; simp at hy
  | cons z l ih =>
    intro x hw y hy
    have hxz : r x < r z := hr (x, z) hw.1
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hxz
    · exact lt_trans hxz (ih z hw.2 y hy)

/-- An arc set admitting a ranking that strictly increases along every arc is acyclic. -/
theorem isAcyclicArcs_of_rank (S : Finset (V × V)) (r : V → ℕ)
    (hr : ∀ e ∈ S, r e.1 < r e.2) : IsAcyclicArcs S := by
  intro w hw
  cases w with
  | nil => exact hw
  | cons v w =>
    have := lt_of_walkArcs S r hr (w ++ [v]) v hw v (by simp)
    exact lt_irrefl _ this

end General

/-! ### The witness `D₉` -/

/-- The arc set of `D₉` on `Fin 9`: out-neighbourhoods `0 → {5, 7}`, `1 → {0, 7}`, `2 → {1, 3}`,
`3 → {6, 8}`, `4 → {2, 8}`, `5 → {2, 6}`, `6 → {1, 4}`, `7 → {3, 4}`, `8 → {0, 5}`. -/
def d9 : Finset (Fin 9 × Fin 9) :=
  {(0, 5), (0, 7), (1, 0), (1, 7), (2, 1), (2, 3), (3, 6), (3, 8), (4, 2), (4, 8),
   (5, 2), (5, 6), (6, 1), (6, 4), (7, 3), (7, 4), (8, 0), (8, 5)}

theorem d9_card : d9.card = 18 := by decide

theorem d9_isOrgraph : IsOrgraph d9 := by
  unfold IsOrgraph
  decide

theorem d9_outDegree (v : Fin 9) : outDegree d9 v = 2 := by
  revert v
  unfold outDegree
  decide

theorem d9_inDegree (v : Fin 9) : inDegree d9 v = 2 := by
  revert v
  unfold inDegree
  decide

theorem d9_maxDegreeLE : MaxDegreeLE d9 4 := by
  intro v
  rw [d9_outDegree, d9_inDegree]

theorem d9_no_loop : ∀ v : Fin 9, (v, v) ∉ d9 := by decide

theorem d9_no_digon : ∀ u v : Fin 9, (u, v) ∈ d9 → (v, u) ∉ d9 := by decide

theorem d9_no_triangle :
    ∀ a b c : Fin 9, (a, b) ∈ d9 → (b, c) ∈ d9 → (c, a) ∉ d9 := by decide

/-- `D₉` has directed girth at least `4`. -/
theorem d9_girth : DirectedGirthGE d9 4 := by
  intro w hw
  rcases w with _ | ⟨v, _ | ⟨a, _ | ⟨b, _ | ⟨c, w⟩⟩⟩⟩
  · exact hw.elim
  · simp only [IsClosedWalk, WalkArcs, List.nil_append] at hw
    exact absurd hw.1 (d9_no_loop v)
  · simp only [IsClosedWalk, WalkArcs, List.cons_append, List.nil_append] at hw
    exact absurd hw.2.1 (d9_no_digon v a hw.1)
  · simp only [IsClosedWalk, WalkArcs, List.cons_append, List.nil_append] at hw
    exact absurd hw.2.2.1 (d9_no_triangle v a b hw.1 hw.2.1)
  · simp

/-- The directed `4`-cycle `0 → 7 → 3 → 8 → 0`, so the directed girth of `D₉` is exactly `4`. -/
theorem d9_has_fourCycle : IsClosedWalk d9 [0, 7, 3, 8] := by
  simp only [IsClosedWalk, WalkArcs, List.cons_append, List.nil_append]
  decide

/-! ### The double cover by nine directed `4`-cycles -/

/-- The nine directed `4`-cycles of `D₉`, as vertex lists. -/
def cyc : Fin 9 → List (Fin 9) :=
  ![[0, 7, 3, 8], [0, 7, 4, 8], [0, 5, 6, 1], [0, 5, 2, 1], [1, 7, 3, 6], [1, 7, 4, 2],
    [2, 3, 8, 5], [2, 3, 6, 4], [4, 8, 5, 6]]

/-- The arc sets of the nine directed `4`-cycles of `D₉`. -/
def cycArcs : Fin 9 → Finset (Fin 9 × Fin 9) :=
  ![{(0, 7), (7, 3), (3, 8), (8, 0)}, {(0, 7), (7, 4), (4, 8), (8, 0)},
    {(0, 5), (5, 6), (6, 1), (1, 0)}, {(0, 5), (5, 2), (2, 1), (1, 0)},
    {(1, 7), (7, 3), (3, 6), (6, 1)}, {(1, 7), (7, 4), (4, 2), (2, 1)},
    {(2, 3), (3, 8), (8, 5), (5, 2)}, {(2, 3), (3, 6), (6, 4), (4, 2)},
    {(4, 8), (8, 5), (5, 6), (6, 4)}]

theorem cycArcs_subset (j : Fin 9) : cycArcs j ⊆ d9 := by
  revert j
  decide

/-- Every arc of `D₉` lies on exactly two of the nine listed `4`-cycles. -/
theorem cycArcs_load (e : Fin 9 × Fin 9) (he : e ∈ d9) :
    (Finset.univ.filter fun j : Fin 9 => e ∈ cycArcs j).card = 2 := by
  revert e
  decide

/-- At most two of the nine listed `4`-cycles pass through any given pair. -/
theorem cycArcs_load_le (e : Fin 9 × Fin 9) :
    (Finset.univ.filter fun j : Fin 9 => e ∈ cycArcs j).card ≤ 2 := by
  by_cases he : e ∈ d9
  · exact (cycArcs_load e he).le
  · have hempty : (Finset.univ.filter fun j : Fin 9 => e ∈ cycArcs j) = ∅ := by
      apply Finset.filter_false_of_mem
      intro j _ hj
      exact he (cycArcs_subset j hj)
    rw [hempty]
    simp

/-- Each listed vertex list is a closed walk in any arc set containing its arcs. -/
theorem isClosedWalk_cyc {S : Finset (Fin 9 × Fin 9)} (j : Fin 9) (h : cycArcs j ⊆ S) :
    IsClosedWalk S (cyc j) := by
  fin_cases j <;>
    simp only [cycArcs, cyc, Finset.insert_subset_iff, Finset.singleton_subset_iff,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] at h ⊢ <;>
    simp only [IsClosedWalk, WalkArcs, List.cons_append, List.nil_append] <;>
    tauto

/-- **Lower bound.** Every feedback arc set of `D₉` has at least `5` arcs. -/
theorem five_le_card_of_isFeedbackArcSet (F : Finset (Fin 9 × Fin 9))
    (hF : IsFeedbackArcSet d9 F) : 5 ≤ F.card := by
  have hmeet : ∀ j : Fin 9, ∃ e, e ∈ cycArcs j ∧ e ∈ F := by
    intro j
    by_contra h
    simp only [not_exists, not_and] at h
    apply hF (cyc j)
    apply isClosedWalk_cyc
    intro e he
    rw [Finset.mem_sdiff]
    exact ⟨cycArcs_subset j he, h e he⟩
  choose g hg using hmeet
  have hcount : (Finset.univ : Finset (Fin 9)).card ≤ 2 * F.card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := g) (fun j _ => (hg j).2) 2 ?_
    intro e _
    calc (Finset.univ.filter fun j => g j = e).card
        ≤ (Finset.univ.filter fun j : Fin 9 => e ∈ cycArcs j).card := by
          apply Finset.card_le_card
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          rw [← hj]
          exact (hg j).1
      _ ≤ 2 := cycArcs_load_le e
  simp only [Finset.card_univ, Fintype.card_fin] at hcount
  omega

/-! ### Matching upper bound -/

/-- A feedback arc set of `D₉` with five arcs. -/
def fiveArc : Finset (Fin 9 × Fin 9) := {(1, 0), (4, 2), (6, 1), (8, 0), (8, 5)}

/-- A ranking of the vertices (the position in the order `0, 5, 2, 1, 7, 3, 6, 4, 8`). -/
def rank : Fin 9 → ℕ := ![0, 3, 2, 5, 7, 1, 6, 4, 8]

theorem d9_fiveArc_isFeedbackArcSet : IsFeedbackArcSet d9 fiveArc := by
  apply isAcyclicArcs_of_rank _ rank
  decide

theorem fiveArc_card : fiveArc.card = 5 := by decide

theorem fiveArc_subset : fiveArc ⊆ d9 := by decide

end TruthMines.Results.FeedbackArcSetDegreeGirth
