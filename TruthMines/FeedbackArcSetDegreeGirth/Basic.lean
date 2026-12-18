import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FinCases

/-!
# A degree-four orgraph of directed girth four with `fas > a/4`

Gutin, Nielsen, Yeo and Zhou (arXiv:2501.06935, *Feedback arc sets and feedback arc set
decompositions in weighted and unweighted oriented graphs*) write `fas(Δ, g)` for the supremum of
`fas(D) / a(D)` over oriented graphs `D` (no loops, no `2`-cycles) of maximum total degree at most
`Δ` and directed girth at least `g`, where `fas(D)` is the minimum size of a feedback arc set and
`a(D)` is the number of arcs. Their Problem 3 asks, for `Δ ∈ {3, 4, 5}`, for the least `g ≥ 3`
with `fas(Δ, g) > 1/g`; they record that this `g` lies in `{4, …, 8}` for `Δ = 4` and `Δ = 5`
(since `fas(4, 3) = fas(5, 3) = 1/3` is known).

This file exhibits a `2`-in, `2`-out oriented graph `D₉` on `9` vertices with `18` arcs and
directed girth `4` whose minimum feedback arc set has exactly `5` arcs, so
`fas(D₉) / a(D₉) = 5/18 > 1/4`. Hence `fas(4, 4) ≥ 5/18 > 1/4` and `fas(5, 4) ≥ 5/18 > 1/4`.

What is formalized here is the witness (the existential statement below). The conclusion that
the least `g` in Problem 3 equals `4` for both `Δ = 4` and `Δ = 5` additionally uses the published
theorems `fas(4, 3) = 1/3` (Hanauer–Brandenburg–Auer) and `fas(5, 3) = 1/3`
(Gutin–Lei–Yeo–Zhou), which are cited, not formalized.

The lower bound `fas(D₉) ≥ 5` is a double-counting argument: nine listed directed `4`-cycles of
`D₉` cover every arc exactly twice, so a feedback arc set, which meets each of these nine cycles,
has at least `9/2` arcs.

Main results:

* `TruthMines.FeedbackArcSetDegreeGirth.d9_isOrgraph`, `d9_inDegree`, `d9_outDegree`,
  `d9_maxDegreeLE`, `d9_card`, `d9_girth`, `d9_has_fourCycle`: `D₉` is an oriented graph, `2`-in
  `2`-out, with `18` arcs and directed girth exactly `4`.
* `five_le_card_of_isFeedbackArcSet`: every feedback arc set of `D₉` has at least `5` arcs.
* `d9_fiveArc_isFeedbackArcSet`: an explicit feedback arc set with `5` arcs (so `fas(D₉) = 5`).
* `exists_orgraph_degree_four_girth_four_fas_gt_quarter`: the headline statement
  `∃ D, Δ(D) ≤ 4, g(D) = 4, a(D) = 18, fas(D) = 5` (in particular `a(D) < 4 · fas(D)`).
-/

namespace TruthMines.FeedbackArcSetDegreeGirth

section General

variable {V : Type*}

/-- `WalkArcs S v l` holds when, starting at `v`, every step to the next entry of `l` is an arc
of `S`; that is, `v → l₀ → l₁ → ⋯` is a directed walk in `S`. -/
def WalkArcs (S : Finset (V × V)) : V → List V → Prop
  | _, [] => True
  | v, x :: l => (v, x) ∈ S ∧ WalkArcs S x l

/-- `IsClosedWalk S w` holds when the vertex list `w = [v₀, …, v_{k-1}]` (with `k ≥ 1`) traverses
the closed directed walk `v₀ → v₁ → ⋯ → v_{k-1} → v₀` in `S`. Its number of arcs is `w.length`. -/
def IsClosedWalk (S : Finset (V × V)) : List V → Prop
  | [] => False
  | v :: w => WalkArcs S v (w ++ [v])

/-- An arc set is acyclic when it contains no closed directed walk (equivalently, no directed
cycle). -/
def IsAcyclicArcs (S : Finset (V × V)) : Prop :=
  ∀ w : List V, ¬ IsClosedWalk S w

/-- An oriented graph: no loops and no pair of opposite arcs. -/
def IsOrgraph (A : Finset (V × V)) : Prop :=
  ∀ u v : V, (u, v) ∈ A → u ≠ v ∧ (v, u) ∉ A

/-- The out-degree of `v` in the arc set `A`. -/
def outDegree [DecidableEq V] (A : Finset (V × V)) (v : V) : ℕ :=
  (A.filter fun e => e.1 = v).card

/-- The in-degree of `v` in the arc set `A`. -/
def inDegree [DecidableEq V] (A : Finset (V × V)) (v : V) : ℕ :=
  (A.filter fun e => e.2 = v).card

/-- Maximum total degree (in-degree plus out-degree) at most `d`. -/
def MaxDegreeLE [DecidableEq V] (A : Finset (V × V)) (d : ℕ) : Prop :=
  ∀ v : V, outDegree A v + inDegree A v ≤ d

/-- Directed girth at least `g`: every closed directed walk has at least `g` arcs. -/
def DirectedGirthGE (A : Finset (V × V)) (g : ℕ) : Prop :=
  ∀ w : List V, IsClosedWalk A w → g ≤ w.length

/-- `F` is a feedback arc set of `A` when deleting `F` from `A` leaves an acyclic arc set. -/
def IsFeedbackArcSet [DecidableEq V] (A F : Finset (V × V)) : Prop :=
  IsAcyclicArcs (A \ F)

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
  -- every listed cycle meets `F`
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

/-! ### Headline statement -/

/-- **Witness for `fas(4, 4) > 1/4`.** There is an oriented graph of maximum total degree at most
`4` and directed girth exactly `4` in which every feedback arc set has more than a quarter of the
arcs. The witness `D₉` has `18` arcs and minimum feedback arc set size exactly `5`. (Passing to the
least `g` in Problem 3 uses the cited theorems `fas(4, 3) = fas(5, 3) = 1/3`.) -/
theorem exists_orgraph_degree_four_girth_four_fas_gt_quarter :
    ∃ A : Finset (Fin 9 × Fin 9), IsOrgraph A ∧ MaxDegreeLE A 4 ∧ DirectedGirthGE A 4 ∧
      (∃ w, IsClosedWalk A w ∧ w.length = 4) ∧
      A.card = 18 ∧ (∀ F, IsFeedbackArcSet A F → A.card < 4 * F.card) ∧
      (∃ F ⊆ A, IsFeedbackArcSet A F ∧ F.card = 5) := by
  refine ⟨d9, d9_isOrgraph, d9_maxDegreeLE, d9_girth, ⟨[0, 7, 3, 8], d9_has_fourCycle, rfl⟩,
    d9_card, ?_, ⟨fiveArc, fiveArc_subset, d9_fiveArc_isFeedbackArcSet, fiveArc_card⟩⟩
  intro F hF
  have := five_le_card_of_isFeedbackArcSet F hF
  rw [d9_card]
  omega

end TruthMines.FeedbackArcSetDegreeGirth
