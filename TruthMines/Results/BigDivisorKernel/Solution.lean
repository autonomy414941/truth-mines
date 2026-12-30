module

public import TruthMines.Results.BigDivisorKernel.Statement
import TruthMines.Results.BigDivisorKernel.Radical
import TruthMines.Results.BigDivisorKernel.Lines
import TruthMines.Results.BigDivisorKernel.Parameters
import TruthMines.Results.BigDivisorKernel.Blocks
import TruthMines.Results.BigDivisorKernel.Poles

/-! Exact block elimination and prescribed rational kernel lines. -/

public section

namespace TruthMines.Results.BigDivisorKernel

open Finset


theorem block : Claim.block := by
  exact solve_block

theorem radical : Claim.radical := by
  intro V _ _ ι _ n x hx z f v y
  exact eliminate n x hx z f v y

theorem pole : Claim.pole := by
  intro V _ _ n z f v y
  exact single_pole n z f v y

theorem poles : Claim.poles := by
  intro V _ _ ι _ n x hx z f v y
  exact multiple_poles n x hx z f v y

theorem sums : Claim.sums := by
  exact sum_parameters

theorem realize : Claim.realize := by
  intro V _ _ n z f hz
  obtain ⟨m, x, hx, hl⟩ := all_lifts n z f hz
  exact ⟨m, x, hx, hl, fun _ _ h => h.unique_scalar hz, reflect_subspace hl⟩

end TruthMines.Results.BigDivisorKernel
