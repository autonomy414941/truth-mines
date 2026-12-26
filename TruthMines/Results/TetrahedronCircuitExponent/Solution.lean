module

public import TruthMines.Results.TetrahedronCircuitExponent.Statement
import TruthMines.Results.TetrahedronCircuitExponent.Main

set_option autoImplicit false

namespace TruthMines.Results.TetrahedronCircuitExponent

universe u_1 u_2

public theorem tetrahedron_asymptoticCircuitSize_le :
    Claim.tetrahedron_asymptoticCircuitSize_le :=
  fun K _ _ hn =>
    TruthMines.TetrahedronCircuitExponent.tetrahedron_asymptoticCircuitSize_le K hn

public theorem tetrahedronCircuitExponent_le :
    Claim.tetrahedronCircuitExponent_le :=
  fun K _ _ hn =>
    TruthMines.TetrahedronCircuitExponent.tetrahedronCircuitExponent_le K hn

public theorem fourthOrder_asymptoticCircuitSize_le :
    Claim.fourthOrder_asymptoticCircuitSize_le.{u_1, u_2} :=
  fun K _ _ _ hS _ _ _ hn hA T =>
    TruthMines.TetrahedronCircuitExponent.fourthOrder_asymptoticCircuitSize_le K hS hn hA T

public theorem fourthOrderCircuitExponent_le :
    Claim.fourthOrderCircuitExponent_le.{u_1, u_2} :=
  fun K _ _ _ hS _ _ _ hn hA T =>
    TruthMines.TetrahedronCircuitExponent.fourthOrderCircuitExponent_le K hS hn hA T

public theorem tetrahedronCircuitExponentBound :
    Claim.tetrahedronCircuitExponentBound :=
  fun K _ _ hn =>
    TruthMines.TetrahedronCircuitExponent.tetrahedronCircuitExponent_le K hn

public theorem fourthOrderUniversalCircuitExponentBound :
    Claim.fourthOrderUniversalCircuitExponentBound :=
  fun K _ _ _ hS _ _ _ hn hA T =>
    TruthMines.TetrahedronCircuitExponent.fourthOrderCircuitExponent_le K hS hn hA T

end TruthMines.Results.TetrahedronCircuitExponent
