module

public import TruthMines.Results.FanSubfieldObstruction.NrcBlockRigidity
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Data10024
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Height012
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Height100

set_option autoImplicit false

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.NrcSplitInputs

open GlynnSplitInputs

theorem cert10024x01240 : NrcFullRankCert row10024 row01240 basis10024x01240 combine10024x01240 inverse10024x01240 left10024x01240 right10024x01240 splitRank10024x01240 bezout10024x01240 bezoutProd10024x01240 poly10024x01240 :=
  NrcFullRankCert.of_check heightCheck10024.wide_eq heightCheck01240.wide_eq basisEncoding10024x01240
    rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl

theorem repRigid10024x01240 : NrcRepRigid 27703 3087 :=
  nrc_fullRank_rigidity heightCheck10024 heightCheck01240 cert10024x01240

end TruthMines.FanSubfieldObstruction.NrcSplitInputs
