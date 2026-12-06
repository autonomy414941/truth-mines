module

public import TruthMines.ShortestShadowPathsOnCubes.Challenge
public import Mathlib.Combinatorics.SimpleGraph.Metric

@[expose] public section

namespace TruthMines.ShortestShadowPathsOnCubes

/-- Geometric edge graph on vertex labels. Its adjacency predicate exposes precisely two
distinct vertices by an actual linear objective. -/
def Cube.graph {d : ℕ} (P : Cube d) : SimpleGraph (Vertex d) where
  Adj x y := x ≠ y ∧ ∃ a : Objective d, winners Set.univ (fun z => a (P.point z)) = {x,y}
  symm := by
    constructor
    rintro x y ⟨hne,a,ha⟩
    exact ⟨hne.symm,a,ha.trans (Set.pair_comm _ _)⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Black's shortest-shadow question in graph-distance form, for every fixed target
objective, including targets constant on a positive-dimensional face. -/
def ShortestPathStatement : Prop :=
  ∀ (d : ℕ) (P : Cube d) (u : Vertex d) (c : Objective d),
    let F := winners Set.univ (fun x => c (P.point x))
    ∃ (v : Vertex d) (w : Objective d) (steps : List (Fin d)),
      v ∈ F ∧ (∀ x ∈ F, x ≠ v → P.graph.dist u v < P.graph.dist u x) ∧
      winners P.body w = {P.point u} ∧ Shadows P Set.univ w c u v steps ∧
      steps.length = P.graph.dist u v ∧ steps.length ≤ d

end TruthMines.ShortestShadowPathsOnCubes
