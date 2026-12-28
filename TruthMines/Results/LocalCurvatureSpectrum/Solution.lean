module

public import TruthMines.Results.LocalCurvatureSpectrum.Statement
public import TruthMines.Results.LocalCurvatureSpectrum.Proof

namespace TruthMines.Results.LocalCurvatureSpectrum

/-- The curvature spectrum of an arbitrary commutative Noetherian
local ring is finite (Avramov, Problem 4.3.8). -/
public theorem finiteCurvatureSpectrum : Claim.finiteCurvatureSpectrum :=
  finiteCurvatureSpectrumProof

end TruthMines.Results.LocalCurvatureSpectrum
