import TruthMines.FanSubfieldObstruction.NrcLineCover
import TruthMines.FanSubfieldObstruction.NrcOrbitPaths
import TruthMines.FanSubfieldObstruction.NrcRepresentativeRigidity

/-!
# Complete classification of `GF(81)` rational normal quartic ten-arc lifts

Every eleven-arc in `PG(5, 81)` projecting from a center onto the ten-point
`GF(9)`-rational normal quartic in `PG(4, 9)` satisfies degree-two Chowdhury
height rigidity (`FullNormalHeightRigidity.Statement`), and therefore has a
nontrivial degree-two Chowdhury left kernel if and only if all eleven points
lie on a normal rational sextic curve in `PG(5, 81)` (`FullNormalH4.Statement`).
-/

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open NrcOrbitTable

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- Every admissible `GF(81)` lift of the ten-point `GF(9)`-rational normal
quartic satisfies degree-two Chowdhury height rigidity. -/
theorem full_normal_height_rigidity : FullNormalHeightRigidity.Statement := by
  rw [fullNormalHeightRigidity_iff_three_pivot_lines]
  intro line hadm hne9 φ t ht
  obtain ⟨i, rfl⟩ := nrc_covers line hadm hne9
  obtain ⟨j, path⟩ := nrc_paths i
  have hrig : NormalRigidOnArcs (nrcNode i) :=
    path.rigidOnArcs (nrc_all_reps_rigid j)
  exact hrig φ t ht (((nrcNode i).arc_iff φ t ht).mpr hadm)

/-- `H4*(6)` holds unconditionally on every `GF(81)` eleven-arc lift of the
ten-point `GF(9)`-rational normal quartic: a nontrivial degree-two Chowdhury
left kernel exists if and only if the eleven-arc lies on a normal rational curve. -/
theorem full_normal_h4 : FullNormalH4.Statement :=
  fullNormalH4_iff_heightRigidity.mpr full_normal_height_rigidity

end TruthMines.FanSubfieldObstruction.NrcSecant
