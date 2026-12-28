module

public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.Statement
public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.SpectralAssembly

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier

/-- The quantified positive spectral-gap bound for the original ABN24 parent of the actual concatenated CSS circuit family. -/
public theorem abn24_concatenated_parent_gap_upper_bound :
    Claim.abn24_concatenated_parent_gap_upper_bound :=
  concatenatedSpectralBarrier

end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
