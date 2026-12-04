import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Card

/-!
# Openly disjoint cycles through a vertex of a digraph

Definitions for Seymour's problem on regular digraphs, and the bound used throughout this folder:
a separator of size `t` at a vertex `v` allows at most `t` openly disjoint cycles through `v`.

* `Digraph V`: a loopless binary relation on `V`. As a relation it has no parallel arcs; a pair
  of opposite arcs is allowed and is a cycle of length two.
* `Digraph.IsRegular D r`: every vertex has `r` out-neighbours and `r` in-neighbours.
* `Digraph.CycleThrough D v`: a directed cycle through `v`, given by the list of its other
  vertices in order.
* `Digraph.CycleBound D t`: any cycles through a common vertex whose lists of other vertices are
  pairwise disjoint number at most `t`. This says `c(D) ≤ t` in the notation of
  `experiments/openly-disjoint-cycles/README.md`.
* `Digraph.HasSeparator D v t`: a set `W` containing `v` and none of its in-neighbours, and a set
  `S` of at most `t` vertices that contains every out-neighbour of `W` outside `W`.
* `Digraph.HasSeparator.length_le`: such a pair bounds the number of openly disjoint cycles.
-/

namespace TruthMines.OpenlyDisjointCycles

/-- A digraph without loops and without parallel arcs. -/
structure Digraph (V : Type*) where
  /-- `Adj u w` says that there is an arc from `u` to `w`. -/
  Adj : V → V → Prop
  loopless : ∀ v, ¬Adj v v

namespace Digraph

variable {V : Type*}

/-- Every vertex has exactly `r` out-neighbours and exactly `r` in-neighbours. `Set.ncard` is `0`
for an infinite set, so this is the intended notion only when `V` is finite. The statements of
this folder about regular digraphs assume `Finite V` or `Fintype V`. -/
def IsRegular (D : Digraph V) (r : ℕ) : Prop :=
  ∀ v, {w | D.Adj v w}.ncard = r ∧ {u | D.Adj u v}.ncard = r

/-- `D.Closes v u l` says that `u → l₁ → ⋯ → lₖ → v` is a walk of `D`, where `l = [l₁, …, lₖ]`. -/
def Closes (D : Digraph V) (v : V) : V → List V → Prop
  | u, [] => D.Adj u v
  | u, w :: l => D.Adj u w ∧ D.Closes v w l

/-- A directed cycle through `v`. The list `inner` holds its other vertices in order; it is not
empty because `D` has no loops. -/
structure CycleThrough (D : Digraph V) (v : V) where
  /-- The vertices of the cycle other than `v`, in the order in which the cycle visits them. -/
  inner : List V
  nodup : inner.Nodup
  notMem : v ∉ inner
  closes : D.Closes v v inner

/-- Cycles through `v` that pairwise share only `v` number at most `t`, for every vertex `v`. -/
def CycleBound (D : Digraph V) (t : ℕ) : Prop :=
  ∀ (v : V) (cs : List (D.CycleThrough v)),
    cs.Pairwise (fun a b => a.inner.Disjoint b.inner) → cs.length ≤ t

/-- A separator of size at most `t` at `v`: a set `W` that contains `v` but no in-neighbour of
`v`, and a set `S` of at most `t` vertices such that every arc leaving `W` ends in `S`. -/
def HasSeparator (D : Digraph V) (v : V) (t : ℕ) : Prop :=
  ∃ (W : Set V) (S : Finset V), v ∈ W ∧ (∀ w ∈ W, ∀ x, D.Adj w x → x ∈ W ∨ x ∈ S) ∧
    (∀ u, D.Adj u v → u ∉ W) ∧ S.card ≤ t

/-- A walk that starts in `W` and returns to `v` passes through `S`. -/
theorem exists_mem_of_closes {D : Digraph V} {v : V} {W : Set V} {S : Finset V}
    (hclosed : ∀ w ∈ W, ∀ x, D.Adj w x → x ∈ W ∨ x ∈ S) (hin : ∀ u, D.Adj u v → u ∉ W) :
    ∀ (u : V) (l : List V), u ∈ W → D.Closes v u l → ∃ x ∈ l, x ∈ S
  | u, [], hu, h => absurd hu (hin u h)
  | u, w :: l, hu, h => by
    obtain ⟨huw, hrest⟩ := h
    rcases hclosed u hu w huw with hw | hw
    · obtain ⟨x, hx, hxS⟩ := exists_mem_of_closes hclosed hin w l hw hrest
      exact ⟨x, List.mem_cons_of_mem _ hx, hxS⟩
    · exact ⟨w, List.mem_cons_self, hw⟩

/-- A separator of size at most `t` at `v` allows at most `t` openly disjoint cycles through
`v`. -/
theorem HasSeparator.length_le {D : Digraph V} {v : V} {t : ℕ} (h : D.HasSeparator v t)
    (cs : List (D.CycleThrough v)) (hcs : cs.Pairwise fun a b => a.inner.Disjoint b.inner) :
    cs.length ≤ t := by
  classical
  obtain ⟨W, S, hvW, hclosed, hin, hS⟩ := h
  have key : ∀ c : D.CycleThrough v, ∃ x, x ∈ c.inner ∧ x ∈ S := fun c =>
    exists_mem_of_closes hclosed hin v c.inner hvW c.closes
  choose f hf hfS using key
  have hnodup : (cs.map f).Nodup :=
    List.Pairwise.map f (fun a b hab heq => hab (hf a) (heq ▸ hf b)) hcs
  calc cs.length = (cs.map f).length := (List.length_map f).symm
    _ = (cs.map f).toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
    _ ≤ S.card := Finset.card_le_card fun x hx => by
        obtain ⟨c, -, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
        exact hfS c
    _ ≤ t := hS

/-- If every vertex has a separator of size at most `t`, then `c(D) ≤ t`. -/
theorem cycleBound_of_hasSeparator {D : Digraph V} {t : ℕ} (h : ∀ v, D.HasSeparator v t) :
    D.CycleBound t := fun v cs hcs => (h v).length_le cs hcs

/-- Deleting arcs keeps a separator. -/
theorem HasSeparator.of_sub {D D' : Digraph V} {v : V} {t : ℕ} (h : D.HasSeparator v t)
    (hsub : ∀ u w, D'.Adj u w → D.Adj u w) : D'.HasSeparator v t := by
  obtain ⟨W, S, hvW, hclosed, hin, hS⟩ := h
  exact ⟨W, S, hvW, fun w hw x hwx => hclosed w hw x (hsub w x hwx),
    fun u huv => hin u (hsub u v huv), hS⟩

end Digraph

end TruthMines.OpenlyDisjointCycles
