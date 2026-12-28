module

public import TruthMines.Results.SpherePackingArc.Statement
import TruthMines.Results.SpherePackingArc.Main

namespace TruthMines.Results.SpherePackingArc

public theorem unrestricted : Claim.unrestricted :=
  _root_.SpherePackingArc.unrestricted

public theorem strict_exponent : Claim.strict_exponent :=
  _root_.SpherePackingArc.strict_exponent

end TruthMines.Results.SpherePackingArc
