module

public import TruthMines.Results.FanSubfieldObstruction.NrcBlockRigidity
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Data10035
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Height012
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Height013
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Height100

set_option autoImplicit false

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.NrcSplitInputs

open GlynnSplitInputs

theorem cert10035x01234 : NrcFullRankCert row10035 row01234 basis10035x01234 combine10035x01234 inverse10035x01234 left10035x01234 right10035x01234 splitRank10035x01234 bezout10035x01234 bezoutProd10035x01234 poly10035x01234 :=
  NrcFullRankCert.of_check heightCheck10035.wide_eq heightCheck01234.wide_eq basisEncoding10035x01234
    rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl

theorem repRigid10035x01234 : NrcRepRigid 34993 28602 :=
  nrc_fullRank_rigidity heightCheck10035 heightCheck01234 cert10035x01234

theorem cert10035x01332 : NrcFullRankCert row10035 row01332 basis10035x01332 combine10035x01332 inverse10035x01332 left10035x01332 right10035x01332 splitRank10035x01332 bezout10035x01332 bezoutProd10035x01332 poly10035x01332 :=
  NrcFullRankCert.of_check heightCheck10035.wide_eq heightCheck01332.wide_eq basisEncoding10035x01332
    rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl

theorem repRigid10035x01332 : NrcRepRigid 34993 15561 :=
  nrc_fullRank_rigidity heightCheck10035 heightCheck01332 cert10035x01332

end TruthMines.FanSubfieldObstruction.NrcSplitInputs
