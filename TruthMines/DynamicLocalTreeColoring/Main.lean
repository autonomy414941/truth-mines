module

public import TruthMines.DynamicLocalTreeColoring.Defs
import TruthMines.DynamicLocalTreeColoring.ForestLemmas
import TruthMines.DynamicLocalTreeColoring.DiagonalShift

/-!
# Impossibility of $O(1)$-Locality `dynamic-LOCAL` 3-Coloring of Unrooted Trees

Main theorems negatively resolving Jukka Suomela's open problem (*Open problems related to
locality in distributed graph algorithms*, updated October 9, 2026,
`Dynamic-LOCAL and online-LOCAL models — Vertex coloring`: *"Can we find a 3-coloring in
unrooted trees with locality $O(1)$ in `dynamic-LOCAL`?"*) on unrestricted-degree unrooted
trees, establishing an explicit $\Omega(\log^* n)$ tower locality lower bound together with a
forest-to-tree completion theorem and a global-locality ($T = n$) model satisfiability witness.
-/

@[expose] public section

namespace TruthMines.DynamicLocalTreeColoring

/-- **Forest-to-tree completion**: every valid incremental forest history on `Fin n` (`n ≥ 1`)
can be completed by subsequent valid single-vertex and single-edge additions to a single
connected `n`-vertex unrooted tree. Consequently, causal prefixes of connected `n`-vertex
unrooted trees coincide with arbitrary incremental forest histories on `Fin n`. -/
theorem exists_tree_completion {n : ℕ} (hn : 0 < n) (P : ForestHistory n) :
    P.ExtendsToUnrootedTree :=
  exists_tree_completionImpl hn P

/-- **Model satisfiability / non-vacuity witness (`T = n`)**: for every `n : ℕ`, locality
radius `T = n` admits a valid deterministic `dynamic-LOCAL` 3-coloring algorithm on all
`n`-vertex incremental forests (and hence also on all connected `n`-vertex unrooted trees via
`DynamicLocalThreeColorAlg.toConnectedTreeAlg`). -/
theorem nonempty_dynamicLocalThreeColorAlg_self (n : ℕ) :
    Nonempty (DynamicLocalThreeColorAlg n n) :=
  nonempty_dynamicLocalThreeColorAlg_selfImpl n

/-- **Quantitative $\Omega(\log^* n)$ locality lower bound for `dynamic-LOCAL` 3-coloring of
unrooted trees**: if a deterministic `dynamic-LOCAL` algorithm of locality `T` properly
3-colors all incrementally constructed connected `n`-vertex unrooted trees (`n ≥ 1`), then
`n < exp2Tower (T + 2)`. -/
theorem dynamic_tree_three_coloring_tower_lower_bound {n T : ℕ} (hn : 0 < n)
    (h : Nonempty (DynamicLocalConnectedTreeAlg n T)) :
    n < exp2Tower (T + 2) :=
  dynamic_tree_three_coloring_tower_lower_boundImpl hn h

/-- **Negative resolution of $O(1)$-locality `dynamic-LOCAL` 3-coloring of unrooted trees**
(Suomela, October 2026): for every constant locality radius `T : ℕ`, there exists an explicit
threshold `N > 0` (`N = exp2Tower (T + 2)`) such that for all `n ≥ N`, no deterministic
`dynamic-LOCAL` algorithm of locality `T` can properly 3-color incrementally constructed
connected `n`-vertex unrooted trees (or `n`-vertex dynamic forests). -/
theorem no_constant_locality_dynamic_tree_three_coloring (T : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n ≥ N,
      IsEmpty (DynamicLocalConnectedTreeAlg n T) ∧
      IsEmpty (DynamicLocalThreeColorAlg n T) := by
  refine ⟨exp2Tower (T + 2), ?_, fun n hn => ?_⟩
  · unfold exp2Tower
    exact Nat.two_pow_pos _
  · have hn_pos : 0 < n := by
      have h0 : 0 < exp2Tower (T + 2) := by
        unfold exp2Tower
        exact Nat.two_pow_pos _
      exact lt_of_lt_of_le h0 hn
    refine ⟨⟨fun A => ?_⟩, ⟨fun A => ?_⟩⟩
    · exact Nat.not_lt.mpr hn (dynamic_tree_three_coloring_tower_lower_bound hn_pos ⟨A⟩)
    · exact Nat.not_lt.mpr hn
        (dynamic_tree_three_coloring_tower_lower_bound hn_pos ⟨A.toConnectedTreeAlg⟩)

end TruthMines.DynamicLocalTreeColoring
