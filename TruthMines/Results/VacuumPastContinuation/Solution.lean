module

public import TruthMines.Results.VacuumPastContinuation.Statement
import TruthMines.Results.VacuumPastContinuation.CompactVariation
import TruthMines.Results.VacuumPastContinuation.Exclusion

/-! # A continuation criterion on arbitrary causal past sets -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open Geometry

/-- The lapse-weighted first derivative criterion on a causal past set
with compact initial trace is equivalent to compactness of the future
closure in the given maximal vacuum development. -/
public theorem pastContinuation.{u} : Claim.pastContinuation.{u} := by
  intro X _ _ _ _ P S₀ hm c h D hp ht
  have H : Slice P S₀ c := ⟨h,hm.1⟩
  exact ⟨H.precompact hm hp ht,H.compact_finite⟩

end TruthMines.Results.VacuumPastContinuation
