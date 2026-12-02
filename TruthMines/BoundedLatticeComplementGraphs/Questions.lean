import TruthMines.Frontier
import TruthMines.BoundedLatticeComplementGraphs.Main

/-!
# Named Questions and Frontier for Bounded Lattice Complement Graphs

This module registers the complete connected-component classification — resolving the
`C_5`-component open question from the Conclusion of Joel Kuperman and Pedro Sánchez Terraf,
*The associative-poset point of view on right regular bands* (`arXiv:2511.05721`) — together with
the sharp triangle-free complement obstruction showing why `C_5` (and every `(oddCycleGraph k)ᶜ`
for `k ≥ 2`) cannot be the entire non-extremal complement graph of any bounded lattice yet every
connected simple graph occurs as a connected component. (Characterizing all *whole* graphs in `K_R`
without isolated vertices remains open in general.)

Note: `Main.lean` proves all universal theorems universe-polymorphically (`Type u`); the frontier
propositions below instantiate `Type` (`Type 0`).

## Settled
* `BoundedLatticeComplementComponentClassification` (**proved**): every nonempty connected simple
  graph `graph : SimpleGraph V` occurs as a non-extremal connected component of `complementGraph L`
  for a complete bounded lattice `L` (finite whenever `Finite V`), and in particular `pentagonGraph`
  (`C_5`) occurs in a finite complete bounded lattice.
* `BoundedLatticeTriangleFreeComplementObstruction` (**proved**): for every bounded lattice `L`,
  if `(nonExtremalComplementGraph L)ᶜ` is triangle-free then it equals the comparability graph of
  `<` on `L \ {⊥, ⊤}`, and consequently no bounded lattice has
  `nonExtremalComplementGraph L ≃g (oddCycleGraph halfLen)ᶜ` for any `halfLen ≥ 2` (in particular,
  never `pentagonGraph`).
-/

set_option autoImplicit false

namespace TruthMines.BoundedLatticeComplementGraphs

open _root_.BoundedLatticeComplementGraphs

/-! ## Settled questions -/

/-- Affirmative universal connected-component classification resolving the `C_5`-component open
question in the Conclusion of Kuperman and Sánchez Terraf (`arXiv:2511.05721`): every nonempty
connected simple graph `graph : SimpleGraph V` (`V : Type`) occurs as a non-extremal connected
component of `complementGraph L` for a complete bounded lattice `L` (finite whenever `Finite V`),
and in particular `pentagonGraph` (`C_5`) occurs in a finite complete bounded lattice. -/
@[open_question, search_keys "2511.05721" "Kuperman" "Sanchez Terraf" "bounded lattice" "complement graph"]
def BoundedLatticeComplementComponentClassification : Prop :=
  (∀ (V : Type) (graph : SimpleGraph V) [Nonempty V],
    graph.Connected →
    ∃ (L : Type) (_ : CompleteLattice L),
      (Finite V → Finite L) ∧
      ∃ root : L, root ≠ ⊥ ∧ root ≠ ⊤ ∧
        IsConnectedComponentIso graph ((complementGraph L).connectedComponentMk root)) ∧
  (∃ (L : Type) (_ : CompleteLattice L) (_ : Finite L) (root : L),
    root ≠ ⊥ ∧ root ≠ ⊤ ∧
      IsConnectedComponentIso pentagonGraph ((complementGraph L).connectedComponentMk root))

/-- Proof of `BoundedLatticeComplementComponentClassification`. -/
theorem boundedLatticeComplementComponentClassification_proved :
    BoundedLatticeComplementComponentClassification :=
  ⟨fun _ graph _ hConn => boundedLattice_complementComponent_classification graph hConn,
   pentagonGraph_component_realization⟩

/-- Sharp obstruction companion to `BoundedLatticeComplementComponentClassification`: for every
bounded lattice `L : Type`, if `(nonExtremalComplementGraph L)ᶜ` is triangle-free then it equals
the comparability graph of `<` on `L \ {⊥, ⊤}`, and consequently no bounded lattice has
`nonExtremalComplementGraph L ≃g (oddCycleGraph halfLen)ᶜ` for any `halfLen ≥ 2` (including
`pentagonGraph` at `halfLen = 2`). -/
@[open_question, search_keys "2511.05721" "Kuperman" "Sanchez Terraf" "bounded lattice" "complement graph"]
def BoundedLatticeTriangleFreeComplementObstruction : Prop :=
  ∀ (L : Type) [Lattice L] [BoundedOrder L],
    (IsTriangleFree (nonExtremalComplementGraph L)ᶜ →
      ∀ left right : NonExtremal L,
        (nonExtremalComplementGraph L)ᶜ.Adj left right ↔
          left.val < right.val ∨ right.val < left.val) ∧
    (∀ halfLen : ℕ, 2 ≤ halfLen →
      ¬ Nonempty (nonExtremalComplementGraph L ≃g (oddCycleGraph halfLen)ᶜ)) ∧
    ¬ Nonempty (nonExtremalComplementGraph L ≃g pentagonGraph)

/-- Proof of `BoundedLatticeTriangleFreeComplementObstruction`. -/
theorem boundedLatticeTriangleFreeComplementObstruction_proved :
    BoundedLatticeTriangleFreeComplementObstruction :=
  fun L _ _ => boundedLattice_triangleFree_complement_obstruction L

end TruthMines.BoundedLatticeComplementGraphs
