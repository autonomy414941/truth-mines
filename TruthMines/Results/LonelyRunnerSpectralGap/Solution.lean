module

public import TruthMines.Results.LonelyRunnerSpectralGap.Statement
import TruthMines.Results.LonelyRunnerSpectralGap.Questions

set_option autoImplicit false

/-!
# Solutions: Fastest-Runner Spectral-Gap Bounds and Odd Signed Relations

Public theorem proofs discharging `TruthMines.Results.LonelyRunnerSpectralGap.Claim`.
-/

namespace TruthMines.Results.LonelyRunnerSpectralGap

public theorem fastestRunnerFejerWeightElimination : Claim.fastestRunnerFejerWeightElimination :=
  TruthMines.LonelyRunnerSpectralGap.fastestRunnerFejerWeightElimination_proved

public theorem borderline8And10RunnerOddSignedRelations : Claim.borderline8And10RunnerOddSignedRelations :=
  TruthMines.LonelyRunnerSpectralGap.borderline8And10RunnerOddSignedRelations_proved

public theorem supercriticalWeightSurplusWithoutOddRelations : Claim.supercriticalWeightSurplusWithoutOddRelations :=
  TruthMines.LonelyRunnerSpectralGap.supercriticalWeightSurplusWithoutOddRelations_proved

end TruthMines.Results.LonelyRunnerSpectralGap
