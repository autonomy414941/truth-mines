module

public import TruthMines.Results.HigherDimErdosSzekeres.Statement
import TruthMines.Results.HigherDimErdosSzekeres.Dim5Gon9
import TruthMines.Results.HigherDimErdosSzekeres.Dim4Gon8
import TruthMines.Results.HigherDimErdosSzekeres.Dim4Gon9
import TruthMines.Results.HigherDimErdosSzekeres.Spatial7Gon
import TruthMines.Results.HigherDimErdosSzekeres.Spatial7Hole
import TruthMines.Results.HigherDimErdosSzekeres.Spatial8Gon
import TruthMines.Results.HigherDimErdosSzekeres.Spatial9Gon

/-!
# Solution for Higher-Dimensional and Spatial Erdős–Szekeres Numbers and Convex Holes
-/

set_option autoImplicit false

namespace TruthMines.Results.HigherDimErdosSzekeres

public theorem fiveDimNineGonLowerBound : Claim.fiveDimNineGonLowerBound :=
  erdosSzekeresThreshold_5_9_ge

public theorem fiveDimNineHoleLowerBound : Claim.fiveDimNineHoleLowerBound :=
  convexHoleThreshold_5_9_ge

public theorem fourDimEightGonLowerBound : Claim.fourDimEightGonLowerBound :=
  erdosSzekeresThreshold_4_8_ge

public theorem fourDimEightHoleLowerBound : Claim.fourDimEightHoleLowerBound :=
  convexHoleThreshold_4_8_ge

public theorem fourDimNineGonLowerBound : Claim.fourDimNineGonLowerBound :=
  erdosSzekeresThreshold_4_9_ge

public theorem fourDimNineHoleLowerBound : Claim.fourDimNineHoleLowerBound :=
  convexHoleThreshold_4_9_ge

public theorem spatialSevenHoleLowerBound : Claim.spatialSevenHoleLowerBound :=
  convexHoleThreshold_3_7_ge_fourteen

public theorem spatialSevenGonLowerBound : Claim.spatialSevenGonLowerBound :=
  erdosSzekeresThreshold_3_7_ge

public theorem spatialEightGonLowerBound : Claim.spatialEightGonLowerBound :=
  erdosSzekeresThreshold_3_8_ge

public theorem spatialEightHoleLowerBound : Claim.spatialEightHoleLowerBound :=
  convexHoleThreshold_3_8_ge

public theorem spatialNineGonLowerBound : Claim.spatialNineGonLowerBound :=
  erdosSzekeresThreshold_3_9_ge

public theorem spatialNineHoleLowerBound : Claim.spatialNineHoleLowerBound :=
  convexHoleThreshold_3_9_ge

public theorem spatialTenGonLowerBound : Claim.spatialTenGonLowerBound :=
  erdosSzekeresThreshold_3_10_ge

public theorem spatialTenHoleLowerBound : Claim.spatialTenHoleLowerBound :=
  convexHoleThreshold_3_10_ge

end TruthMines.Results.HigherDimErdosSzekeres
