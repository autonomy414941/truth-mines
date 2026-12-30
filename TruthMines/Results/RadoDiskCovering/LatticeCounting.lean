module

public import TruthMines.Core.Geometry.RadoBallCovering

/-!
# General-Dimension Blichfeldt Lattice-Counting Identity

Re-exports the fundamental parallelepiped and Blichfeldt sum-lintegral lattice-counting identity
from `TruthMines.Core.RadoBallCovering`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.RadoDiskCovering

export TruthMines.Core.Geometry.RadoCovering (
  unitCube closedUnitCube intVec intVec_apply fundCell
  measurableSet_unitCube measurableSet_fundCell closedUnitCube_eq_parallelepiped
  volume_unitCube_le_one volume_fundCell_le volume_fundCell_pos
  existsUnique_fundCell_add_lattice pairwise_disjoint_fundCell_translates
  exists_finset_box_covering lintegral_lattice_count_eq_volume
)

export TruthMines.Core.Geometry (openUnitCube)

end TruthMines.Results.RadoDiskCovering
