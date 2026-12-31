module
public import TruthMines.Results.DistributedReadoutBarrier.Statement
public import TruthMines.Results.DistributedReadoutBarrier.EncodedStep
public import TruthMines.Results.DistributedReadoutBarrier.MeterGraph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! The arbitrary-weight physical comparison for nondemolition return measurements. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


public theorem coded_returns_verified : Claim.coded_returns := by
  intro α _ _ r m H cost ε hs he
  apply meter_spectrum_verified α r m H cost ε _ he
  intro j hj
  obtain ⟨β,fb,db,M,hM,ht⟩ := hs j hj
  exact ⟨β,fb,db,M.system,CodedMeter.certified hM,ht⟩

end
end TruthMines.Results.DistributedReadoutBarrier
