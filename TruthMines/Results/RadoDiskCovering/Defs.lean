module

public import TruthMines.Core.Geometry.RadoBallCovering
public import TruthMines.Core.Geometry.QuaternionRotation
public import TruthMines.Results.RadoDiskCovering.Statement

/-!
# Core Definitions for Radó's Covering Problem on Congruent Euclidean Balls

Specializes the general-dimension Radó unit-ball covering definitions and compactness/scaling
lemmas (`TruthMines.Core.RadoBallCovering`) together with planar closed-disk volume formulas
(`TruthMines.Core.QuaternionRotation`) to congruent unit disks in `ℝ²`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.RadoDiskCovering

open MeasureTheory Set Finset
open scoped Pointwise

export TruthMines.Core.Geometry.RadoCovering (
  unionClosedBalls unionOpenBalls disjoint_closedBall_one_iff
  measurableSet_unionClosedBalls measurableSet_unionOpenBalls isBounded_unionClosedBalls
  volume_unionClosedBalls_lt_top volume_unionClosedBalls_eq_unionOpenBalls volume_image_add_right
)

export TruthMines.Core.Geometry.QuaternionRotation (volume_closedBall_two volume_closedBall_two_one)

/-- For a pairwise-disjoint collection of closed unit disks in `ℝ²`, the volume of their union
equals `π` times the number of disks. -/
theorem volume_unionClosedBalls_pairwiseDisjoint
    (Y : Finset (EuclideanSpace ℝ (Fin 2)))
    (hdisj : (Y : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint
      (fun x => Metric.closedBall x 1)) :
    volume (unionClosedBalls Y 1) = (Y.card : ENNReal) * ENNReal.ofReal Real.pi := by
  rw [TruthMines.Core.Geometry.RadoCovering.volume_unionClosedBalls_pairwiseDisjoint Y hdisj,
    volume_closedBall_two_one]

/-- Sharp classical upper bound: every valid covering ratio for congruent unit disks in `ℝ²`
satisfies `c ≤ 1 / 4`. -/
theorem unitDiskCoveringRatio_le_quarter {c : ℝ} (hc : UnitDiskCoveringRatio c) :
    c ≤ 1 / 4 := by
  have h := TruthMines.Core.Geometry.RadoCovering.unitBallCoveringRatio_le_inv_two_pow (d := 2) hc
  norm_num at h
  exact h

/-- Every valid covering ratio for unit disks is at most `1 / 4`. -/
theorem bddAbove_unitDiskCoveringRatio :
    BddAbove {c : ℝ | UnitDiskCoveringRatio c} :=
  TruthMines.Core.Geometry.RadoCovering.bddAbove_unitBallCoveringRatio 2

/-- Classical upper bound on Radó's covering constant: `f(B²) ≤ 1 / 4`. -/
theorem radoUnitDiskConstant_le_quarter :
    radoUnitDiskConstant ≤ 1 / 4 := by
  have h := TruthMines.Core.Geometry.RadoCovering.radoUnitBallConstant_le_inv_two_pow 2
  norm_num at h
  exact h

/-- Scaling invariance: any valid unit-disk covering ratio `c` holds for congruent closed disks
of any radius `r > 0`. -/
theorem unitDiskCoveringRatio_closedBalls_of_pos {c r : ℝ} (hr : 0 < r)
    (hc : UnitDiskCoveringRatio c) (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ Y ⊆ X,
      (Y : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint (fun x => Metric.closedBall x r) ∧
      ENNReal.ofReal c * volume (unionClosedBalls X r) ≤ volume (unionClosedBalls Y r) :=
  TruthMines.Core.Geometry.RadoCovering.unitBallCoveringRatio_closedBalls_of_pos hr hc X

/-- Open-disk corollary: any valid unit-disk covering ratio `c` also holds for congruent open
disks of any radius `r > 0`. -/
theorem unitDiskCoveringRatio_openBalls_of_pos {c r : ℝ} (hr : 0 < r)
    (hc : UnitDiskCoveringRatio c) (X : Finset (EuclideanSpace ℝ (Fin 2))) :
    ∃ Y ⊆ X,
      (Y : Set (EuclideanSpace ℝ (Fin 2))).PairwiseDisjoint (fun x => Metric.ball x r) ∧
      ENNReal.ofReal c * volume (unionOpenBalls X r) ≤ volume (unionOpenBalls Y r) :=
  TruthMines.Core.Geometry.RadoCovering.unitBallCoveringRatio_openBalls_of_pos hr hc X

end TruthMines.Results.RadoDiskCovering
