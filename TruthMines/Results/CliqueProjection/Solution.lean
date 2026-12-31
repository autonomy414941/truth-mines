module

public import TruthMines.Results.CliqueProjection.Statement
import TruthMines.Results.CliqueProjection.Batch
import TruthMines.Results.CliqueProjection.Packing

namespace TruthMines.Results.CliqueProjection

public theorem equalityBound : Claim.equalityBound := eq_bound

public theorem batchBound : Claim.batchBound := batch_bound

public theorem packing : Claim.packing := packed

public theorem transfer : Claim.transfer := to_circuit

end TruthMines.Results.CliqueProjection
