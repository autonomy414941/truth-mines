module

public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.Statement
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.SpectralAssembly

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier

/-- The quantified positive spectral-gap bound for the original ABN24 parent of the actual concatenated CSS circuit family. -/
public theorem abn24_fault_tolerant_verifier_soundness_barrier :
    Claim.abn24_fault_tolerant_verifier_soundness_barrier :=
  concatenatedSpectralBarrier

end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
