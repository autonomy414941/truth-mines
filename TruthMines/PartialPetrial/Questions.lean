import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import TruthMines.Frontier

namespace TruthMines.PartialPetrial

/-- The coefficient at rank `k` counts the binary diagonals that give that rank. -/
noncomputable def petrialRankCoeff {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : ℕ := by
  classical
  exact (Finset.univ.powerset.filter fun S : Finset (Fin n) =>
    (G.adjMatrix (ZMod 2) + Matrix.diagonal (fun v => if v ∈ S then 1 else 0)).rank = k).card

/-- Every tree of maximum degree at most three on fewer than 31 vertices has a
log-concave partial Petrial polynomial. The inequalities apply inside its support. -/
@[open_question, search_keys "2611.07503" "partial Petrial polynomial"
  "op_1239_subcubic_tree_counterexample31" "aftd-platform"]
def SubcubicLogConcavityBelowThirtyOne : Prop :=
  ∀ (n : ℕ), n < 31 → ∀ G : SimpleGraph (Fin n),
    letI : DecidableRel G.Adj := Classical.decRel _
    G.IsTree → G.maxDegree ≤ 3 → ∀ k : ℕ,
      (∃ i < k, petrialRankCoeff G i ≠ 0) →
      (∃ j > k, petrialRankCoeff G j ≠ 0) →
      petrialRankCoeff G (k - 1) * petrialRankCoeff G (k + 1) ≤ petrialRankCoeff G k ^ 2

end TruthMines.PartialPetrial
