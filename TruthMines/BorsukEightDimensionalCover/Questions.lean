import TruthMines.Frontier
import TruthMines.BorsukEightDimensionalCover.Partition

/-! # The eight-dimensional Borsuk bound -/

namespace TruthMines.BorsukEightDimensionalCover

/-- Every bounded set of positive diameter in Euclidean eight-space has a partition
into at most 86 parts with the stated uniform contraction of squared diameter. -/
@[open_question, search_keys "Borsuk number in dimension eight" "86-part Borsuk cover" "Tolmachev spherical partitions"]
def EightDimensionalBorsukBound : Prop :=
  ∀ A : Set (EuclideanSpace ℝ (Fin 8)), Bornology.IsBounded A → 0 < Metric.diam A →
    ∃ P : Fin 86 → Set (EuclideanSpace ℝ (Fin 8)), (⋃ i, P i) = A ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      ∀ i, Metric.diam (P i) ^ 2 ≤ (599677 / 600000 : ℝ) * Metric.diam A ^ 2

theorem eightDimensionalBorsukBound_proved : EightDimensionalBorsukBound :=
  borsuk_partition

end TruthMines.BorsukEightDimensionalCover
