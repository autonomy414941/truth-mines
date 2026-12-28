module

public import TruthMines.Results.FanSubfieldObstruction.NrcBlockRigidity
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Data10037
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Height013
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Height100

set_option autoImplicit false

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.NrcSplitInputs

open GlynnSplitInputs

theorem cert10037x01311 : NrcFullRankCert row10037 row01311 basis10037x01311 combine10037x01311 inverse10037x01311 left10037x01311 right10037x01311 splitRank10037x01311 bezout10037x01311 bezoutProd10037x01311 poly10037x01311 :=
  NrcFullRankCert.of_check heightCheck10037.wide_eq heightCheck01311.wide_eq basisEncoding10037x01311
    rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl

theorem repRigid10037x01311 : NrcRepRigid 48115 7542 :=
  nrc_fullRank_rigidity heightCheck10037 heightCheck01311 cert10037x01311

end TruthMines.FanSubfieldObstruction.NrcSplitInputs
