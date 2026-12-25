module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Statements for an 86-Part Borsuk Partition in Eight Dimensions

Declares `Claim.borsuk_partition`, showing that every bounded subset of
`EuclideanSpace ℝ (Fin 8)` of positive diameter admits a partition into 86
pairwise disjoint parts each of squared diameter at most
`(599677 / 600000) * (Metric.diam A) ^ 2`.
-/

@[expose] public section

namespace TruthMines.Results.BorsukEightDimensionalCover

/-- Every bounded set of positive diameter in Euclidean eight-space has a partition
into at most 86 parts with the stated uniform contraction of squared diameter. -/
def Claim.borsuk_partition : Prop :=
  ∀ A : Set (EuclideanSpace ℝ (Fin 8)), Bornology.IsBounded A → 0 < Metric.diam A →
    ∃ P : Fin 86 → Set (EuclideanSpace ℝ (Fin 8)), (⋃ i, P i) = A ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      ∀ i, Metric.diam (P i) ^ 2 ≤ (599677 / 600000 : ℝ) * Metric.diam A ^ 2

end TruthMines.Results.BorsukEightDimensionalCover
