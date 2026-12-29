module

public import TruthMines.Results.FanSubfieldObstruction.NrcOrbitNodes
public import TruthMines.Results.FanSubfieldObstruction.NrcBlockRigidity
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Products10004
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Products10011
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Products10012
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Products10013
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Products10014
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Products10015
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Products10016
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Products10017
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Products10018
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Products10024
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Products10035
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Products10037

set_option autoImplicit false

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open NrcSecant NrcOrbitTable NrcSplitInputs

/-- Every one of the 44 three-pivot orbit representatives is height-rigid over `GF(81)`. -/
theorem nrc_all_reps_rigid (j : Fin 44) : NormalRigidOnArcs (nrcRep j) := by
  fin_cases j
  · exact nrc_apolar_rep_rigidity (nrcRep 0) ![fin9ToF9 3, fin9ToF9 5, fin9ToF9 1]
      ⟨2, by decide⟩ (by funext i; fin_cases i <;> decide) (by funext i; fin_cases i <;> decide)
  · exact nrc_rep_rigid_of_codes (nrcRep 1) (rfl) (rfl) repRigid10004x01232
  · exact nrc_rep_rigid_of_codes (nrcRep 2) (rfl) (rfl) repRigid10004x01233
  · exact nrc_rep_rigid_of_codes (nrcRep 3) (rfl) (rfl) repRigid10004x01670
  · exact nrc_rep_rigid_of_codes (nrcRep 4) (rfl) (rfl) repRigid10004x01671
  · exact nrc_rep_rigid_of_codes (nrcRep 5) (rfl) (rfl) repRigid10011x01236
  · exact nrc_rep_rigid_of_codes (nrcRep 6) (rfl) (rfl) repRigid10011x01248
  · exact nrc_rep_rigid_of_codes (nrcRep 7) (rfl) (rfl) repRigid10011x01257
  · exact nrc_rep_rigid_of_codes (nrcRep 8) (rfl) (rfl) repRigid10012x01243
  · exact nrc_rep_rigid_of_codes (nrcRep 9) (rfl) (rfl) repRigid10012x01248
  · exact nrc_rep_rigid_of_codes (nrcRep 10) (rfl) (rfl) repRigid10012x01263
  · exact nrc_rep_rigid_of_codes (nrcRep 11) (rfl) (rfl) repRigid10013x01234
  · exact nrc_rep_rigid_of_codes (nrcRep 12) (rfl) (rfl) repRigid10013x01236
  · exact nrc_rep_rigid_of_codes (nrcRep 13) (rfl) (rfl) repRigid10013x01253
  · exact nrc_rep_rigid_of_codes (nrcRep 14) (rfl) (rfl) repRigid10013x01256
  · exact nrc_rep_rigid_of_codes (nrcRep 15) (rfl) (rfl) repRigid10013x01263
  · exact nrc_rep_rigid_of_codes (nrcRep 16) (rfl) (rfl) repRigid10013x01601
  · exact nrc_rep_rigid_of_codes (nrcRep 17) (rfl) (rfl) repRigid10013x01622
  · exact nrc_rep_rigid_of_codes (nrcRep 18) (rfl) (rfl) repRigid10013x01632
  · exact nrc_rep_rigid_of_codes (nrcRep 19) (rfl) (rfl) repRigid10013x01634
  · exact nrc_rep_rigid_of_codes (nrcRep 20) (rfl) (rfl) repRigid10014x01233
  · exact nrc_rep_rigid_of_codes (nrcRep 21) (rfl) (rfl) repRigid10014x01252
  · exact nrc_rep_rigid_of_codes (nrcRep 22) (rfl) (rfl) repRigid10014x01631
  · exact nrc_rep_rigid_of_codes (nrcRep 23) (rfl) (rfl) repRigid10015x01233
  · exact nrc_rep_rigid_of_codes (nrcRep 24) (rfl) (rfl) repRigid10015x01258
  · exact nrc_rep_rigid_of_codes (nrcRep 25) (rfl) (rfl) repRigid10015x01262
  · exact nrc_rep_rigid_of_codes (nrcRep 26) (rfl) (rfl) repRigid10015x01265
  · exact nrc_rep_rigid_of_codes (nrcRep 27) (rfl) (rfl) repRigid10015x01601
  · exact nrc_rep_rigid_of_codes (nrcRep 28) (rfl) (rfl) repRigid10015x01631
  · exact nrc_rep_rigid_of_codes (nrcRep 29) (rfl) (rfl) repRigid10015x01635
  · exact nrc_rep_rigid_of_codes (nrcRep 30) (rfl) (rfl) repRigid10015x01642
  · exact nrc_rep_rigid_of_codes (nrcRep 31) (rfl) (rfl) repRigid10015x01681
  · exact nrc_rep_rigid_of_codes (nrcRep 32) (rfl) (rfl) repRigid10015x01687
  · exact nrc_rep_rigid_of_codes (nrcRep 33) (rfl) (rfl) repRigid10016x01235
  · exact nrc_rep_rigid_of_codes (nrcRep 34) (rfl) (rfl) repRigid10016x01246
  · exact nrc_rep_rigid_of_codes (nrcRep 35) (rfl) (rfl) repRigid10016x01623
  · exact nrc_rep_rigid_of_codes (nrcRep 36) (rfl) (rfl) repRigid10017x01241
  · exact nrc_rep_rigid_of_codes (nrcRep 37) (rfl) (rfl) repRigid10017x01626
  · exact nrc_rep_rigid_of_codes (nrcRep 38) (rfl) (rfl) repRigid10018x01644
  · exact nrc_rep_rigid_of_codes (nrcRep 39) (rfl) (rfl) repRigid10024x01240
  · exact nrc_rep_rigid_of_codes (nrcRep 40) (rfl) (rfl) repRigid10035x01234
  · exact nrc_rep_rigid_of_codes (nrcRep 41) (rfl) (rfl) repRigid10035x01332
  · exact nrc_rep_rigid_of_codes (nrcRep 42) (rfl) (rfl) repRigid10037x01311
  · exact nrc_apolar_rep_rigidity (nrcRep 43) ![fin9ToF9 8, fin9ToF9 7, fin9ToF9 1]
      ⟨2, by decide⟩ (by funext i; fin_cases i <;> decide) (by funext i; fin_cases i <;> decide)

end TruthMines.FanSubfieldObstruction.NrcSecant
