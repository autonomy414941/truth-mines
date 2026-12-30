module

public import TruthMines.Results.LocalCurvatureSpectrum.Statement
public import TruthMines.Core.RingTheory.LocalHomological.Curvature.Finiteness

@[expose] public section

namespace TruthMines.Results.LocalCurvatureSpectrum

/-- The adopted result follows from the identical native Core theorem. -/
theorem finiteCurvatureSpectrumProof : Claim.finiteCurvatureSpectrum :=
  TruthMines.Core.RingTheory.LocalHomological.Curvature.finiteCurvatureSpectrum

end TruthMines.Results.LocalCurvatureSpectrum
