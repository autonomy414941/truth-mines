module

public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.Statement
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.Assembly

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier

/-- The complete concatenated CSS verifier spectral and decision-soundness barrier. -/
public theorem abn24_fault_tolerant_verifier_soundness_barrier :
    Claim.abn24_fault_tolerant_verifier_soundness_barrier :=
  concatenatedBarrier_assembly

end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
