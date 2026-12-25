module

public import Mathlib.Data.Finset.Card

/-!
# Definitions and Claim for Feedback Arc Sets in Degree-4 Oriented Graphs of Girth 4

Defines oriented graphs, in- and out-degree, maximum total degree, directed girth, and feedback arc
sets, together with the existential witness claim for `fas(4, 4) > 1/4` (Problem 3 of
Gutin–Nielsen–Yeo–Zhou, `arXiv:2501.06935`).
-/

@[expose] public section

namespace TruthMines.Results.FeedbackArcSetDegreeGirth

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

end General

/-- **Witness for `fas(4, 4) > 1/4`.** There is an oriented graph of maximum total degree at most
`4` and directed girth exactly `4` in which every feedback arc set has more than a quarter of the
arcs (`18` arcs and minimum feedback arc set size `5`). -/
def Claim.exists_orgraph_degree_four_girth_four_fas_gt_quarter : Prop :=
  ∃ A : Finset (Fin 9 × Fin 9), IsOrgraph A ∧ MaxDegreeLE A 4 ∧ DirectedGirthGE A 4 ∧
    (∃ w, IsClosedWalk A w ∧ w.length = 4) ∧
    A.card = 18 ∧ (∀ F, IsFeedbackArcSet A F → A.card < 4 * F.card) ∧
    (∃ F ⊆ A, IsFeedbackArcSet A F ∧ F.card = 5)

end TruthMines.Results.FeedbackArcSetDegreeGirth
