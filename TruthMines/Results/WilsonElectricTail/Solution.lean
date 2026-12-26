module

public import TruthMines.Results.WilsonElectricTail.Statement
import TruthMines.Results.WilsonElectricTail.Slope

namespace TruthMines.Results.WilsonElectricTail

public theorem electricTail : Claim.electricTail := tail_result

public theorem uniformSlope : Claim.uniformSlope := slope_result

end TruthMines.Results.WilsonElectricTail
