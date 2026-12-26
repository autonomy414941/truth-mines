module

public import TruthMines.Results.OpaqueSets.Statement
import TruthMines.Results.OpaqueSets.UnitSquare
import TruthMines.Results.OpaqueSets.UnitDisk
import TruthMines.Results.OpaqueSets.EquilateralTriangle

/-!
# Solution for Planar Opaque Set Lower Bounds
-/

set_option autoImplicit false

namespace TruthMines.Results.OpaqueSets

public theorem unitSquareOpaqueLowerBound : Claim.unitSquareOpaqueLowerBound :=
  unitSquare_opaque_lower_bound

public theorem unitSquareInteriorOpaqueLowerBound : Claim.unitSquareInteriorOpaqueLowerBound :=
  unitSquare_interior_opaque_lower_bound

public theorem unitDiskOpaqueLowerBound : Claim.unitDiskOpaqueLowerBound :=
  unitDisk_opaque_lower_bound

public theorem equilateralTriangleOpaqueLowerBound : Claim.equilateralTriangleOpaqueLowerBound :=
  equilateralTriangle_opaque_lower_bound

end TruthMines.Results.OpaqueSets
