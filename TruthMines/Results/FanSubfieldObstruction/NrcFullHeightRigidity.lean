module

public import TruthMines.Results.FanSubfieldObstruction.NrcLineCover
public import TruthMines.Results.FanSubfieldObstruction.NrcOrbitPaths
public import TruthMines.Results.FanSubfieldObstruction.NrcRepresentativeRigidity

/-!
# Complete classification of `GF(81)` rational normal quartic 10-arc lifts

Every 11-arc in `PG(5, 81)` projecting from a center onto the 10-point
`GF(9)`-rational normal quartic in `PG(4, 9)` (one point above Fan's unconditional
10-point rank range at `p = 3, k = 6, e = 2`, `arXiv:2610.03740v2` §4.4) satisfies
degree-two Chowdhury height rigidity (`FullNormalHeightRigidity.Statement`).
The forward implication `FullNormalH4.Statement` places every lift with a nontrivial kernel
on a degree-five normal rational curve. The converse follows from
`normalLift_nrc_iff_reciprocal` and `full_normal_height_rigidity`.
This settles `H4*(6)` for this `GF(9)`-subfield projection family; arbitrary 11-arcs
in `PG(5, 81)` and the dimension-30 MDS conjecture over `GF(81)` remain open.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open NrcOrbitTable

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Every admissible `GF(81)` lift of the 10-point `GF(9)`-rational normal
quartic satisfies degree-two Chowdhury height rigidity. -/
theorem full_normal_height_rigidity : FullNormalHeightRigidity.Statement := by
  rw [fullNormalHeightRigidity_iff_three_pivot_lines]
  intro line hadm hne9 φ t ht
  obtain ⟨i, rfl⟩ := nrc_covers line hadm hne9
  obtain ⟨j, path⟩ := nrc_paths i
  have hrig : NormalRigidOnArcs (nrcNode i) :=
    path.rigidOnArcs (nrc_all_reps_rigid j)
  exact hrig φ t ht (((nrcNode i).arc_iff φ t ht).mpr hadm)

/-- Every `GF(81)` 11-arc lift of the 10-point `GF(9)`-rational normal quartic
with a nontrivial degree-two Chowdhury left kernel lies on a degree-five normal rational curve. -/
theorem full_normal_h4 : FullNormalH4.Statement :=
  fullNormalH4_iff_heightRigidity.mpr full_normal_height_rigidity

end TruthMines.FanSubfieldObstruction.NrcSecant
