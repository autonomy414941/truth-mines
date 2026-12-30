module

public import TruthMines.Core.Geometry.RadoBallCovering

/-!
# General-Dimension Voronoi Partition and Radial Homothety

Re-exports the tie-broken Borel Voronoi partition, radial homothety theorem, and outer-shell
measure bound from `TruthMines.Core.RadoBallCovering`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.RadoDiskCovering

export TruthMines.Core.Geometry.RadoCovering (
  voronoiCell mem_voronoiCell_iff dist_le_of_mem_voronoiCell
  measurableSet_voronoiCell pairwise_disjoint_voronoiCell iUnion_voronoiCell_eq
  homothety_maps_voronoiCell_subset volume_unionClosedBalls_homothety volume_outerShell_le
)

/-- Inside `voronoiCell c i`, membership in `⋃ j, B̄(c j, r)` is equivalent to membership in
`B̄(c i, r)`. -/
theorem voronoiCell_inter_iUnion_closedBall {d n : ℕ} (c : Fin n → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (r : ℝ) :
    voronoiCell c i ∩ (⋃ j : Fin n, Metric.closedBall (c j) r) =
      voronoiCell c i ∩ Metric.closedBall (c i) r := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_iUnion, Metric.mem_closedBall]
  constructor
  · rintro ⟨hp, j, hj⟩
    exact ⟨hp, (dist_le_of_mem_voronoiCell hp j).trans hj⟩
  · rintro ⟨hp, hi⟩
    exact ⟨hp, i, hi⟩

end TruthMines.Results.RadoDiskCovering
