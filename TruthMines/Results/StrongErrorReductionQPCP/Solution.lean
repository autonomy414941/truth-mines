module

public import TruthMines.Results.StrongErrorReductionQPCP.Statement
import TruthMines.Results.StrongErrorReductionQPCP.BridgeAndCompiler

/-!
# Solution: Witness-Preserving Uniform QPCP Strong Error Reduction
-/

namespace TruthMines.Results.StrongErrorReductionQPCP

public theorem uniform_qpcp_witness_preserving_strong_error_reduction :
    Claim.uniform_qpcp_witness_preserving_strong_error_reduction :=
  compileStrongInstance_correct

end TruthMines.Results.StrongErrorReductionQPCP
