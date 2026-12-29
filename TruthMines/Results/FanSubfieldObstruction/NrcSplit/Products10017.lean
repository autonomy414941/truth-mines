module

public import TruthMines.Results.FanSubfieldObstruction.NrcBlockRigidity
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Data10017
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Height012
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Height016
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Height100

set_option autoImplicit false

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.NrcSplitInputs

open GlynnSplitInputs

private theorem base10017x01241 : NrcBaseBlockCert row10017 row01241 basis10017x01241 combine10017x01241 inverse10017x01241 left10017x01241 right10017x01241 splitRank10017x01241 bezout10017x01241 bezoutProd10017x01241 :=
  NrcBaseBlockCert.of_check heightCheck10017.wide_eq heightCheck01241.wide_eq basisEncoding10017x01241
    rfl rfl rfl rfl rfl (by decide) rfl rfl

theorem cert10017x01241 : NrcQuadDropCert 46657 9648 row10017 row01241 basis10017x01241 combine10017x01241 inverse10017x01241 left10017x01241 right10017x01241 splitRank10017x01241 bezout10017x01241 bezoutProd10017x01241 poly10017x01241 quadLinear10017x01241 quadConst10017x01241 augBezout10017x01241 augBezoutProd10017x01241 augPoly10017x01241 secondPairLabel10017x01241 :=
  NrcQuadDropCert.of_base base10017x01241 heightCheck10017.wide_eq heightCheck01241.wide_eq
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl

theorem repRigid10017x01241 : NrcRepRigid 46657 9648 :=
  nrc_quadDrop_rigidity heightCheck10017 heightCheck01241 cert10017x01241

theorem cert10017x01626 : NrcFullRankCert row10017 row01626 basis10017x01626 combine10017x01626 inverse10017x01626 left10017x01626 right10017x01626 splitRank10017x01626 bezout10017x01626 bezoutProd10017x01626 poly10017x01626 :=
  NrcFullRankCert.of_check heightCheck10017.wide_eq heightCheck01626.wide_eq basisEncoding10017x01626
    rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl

theorem repRigid10017x01626 : NrcRepRigid 46657 41319 :=
  nrc_fullRank_rigidity heightCheck10017 heightCheck01626 cert10017x01626

end TruthMines.FanSubfieldObstruction.NrcSplitInputs
