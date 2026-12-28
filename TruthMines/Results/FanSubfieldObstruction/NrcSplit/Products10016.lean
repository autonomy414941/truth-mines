module

public import TruthMines.Results.FanSubfieldObstruction.NrcBlockRigidity
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Data10016
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Height012
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Height016
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Height100

set_option autoImplicit false

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.NrcSplitInputs

open GlynnSplitInputs

private theorem base10016x01235 : NrcBaseBlockCert row10016 row01235 basis10016x01235 combine10016x01235 inverse10016x01235 left10016x01235 right10016x01235 splitRank10016x01235 bezout10016x01235 bezoutProd10016x01235 :=
  NrcBaseBlockCert.of_check heightCheck10016.wide_eq heightCheck01235.wide_eq basisEncoding10016x01235
    rfl rfl rfl rfl rfl (by decide) rfl rfl

theorem cert10016x01235 : NrcQuadDropCert 40096 35163 row10016 row01235 basis10016x01235 combine10016x01235 inverse10016x01235 left10016x01235 right10016x01235 splitRank10016x01235 bezout10016x01235 bezoutProd10016x01235 poly10016x01235 quadLinear10016x01235 quadConst10016x01235 augBezout10016x01235 augBezoutProd10016x01235 augPoly10016x01235 secondPairLabel10016x01235 :=
  NrcQuadDropCert.of_base base10016x01235 heightCheck10016.wide_eq heightCheck01235.wide_eq
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl

theorem repRigid10016x01235 : NrcRepRigid 40096 35163 :=
  nrc_quadDrop_rigidity heightCheck10016 heightCheck01235 cert10016x01235

private theorem base10016x01246 : NrcBaseBlockCert row10016 row01246 basis10016x01246 combine10016x01246 inverse10016x01246 left10016x01246 right10016x01246 splitRank10016x01246 bezout10016x01246 bezoutProd10016x01246 :=
  NrcBaseBlockCert.of_check heightCheck10016.wide_eq heightCheck01246.wide_eq basisEncoding10016x01246
    rfl rfl rfl rfl rfl (by decide) rfl rfl

theorem cert10016x01246 : NrcQuadDropCert 40096 42453 row10016 row01246 basis10016x01246 combine10016x01246 inverse10016x01246 left10016x01246 right10016x01246 splitRank10016x01246 bezout10016x01246 bezoutProd10016x01246 poly10016x01246 quadLinear10016x01246 quadConst10016x01246 augBezout10016x01246 augBezoutProd10016x01246 augPoly10016x01246 secondPairLabel10016x01246 :=
  NrcQuadDropCert.of_base base10016x01246 heightCheck10016.wide_eq heightCheck01246.wide_eq
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl

theorem repRigid10016x01246 : NrcRepRigid 40096 42453 :=
  nrc_quadDrop_rigidity heightCheck10016 heightCheck01246 cert10016x01246

theorem cert10016x01623 : NrcFullRankCert row10016 row01623 basis10016x01623 combine10016x01623 inverse10016x01623 left10016x01623 right10016x01623 splitRank10016x01623 bezout10016x01623 bezoutProd10016x01623 poly10016x01623 :=
  NrcFullRankCert.of_check heightCheck10016.wide_eq heightCheck01623.wide_eq basisEncoding10016x01623
    rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl

theorem repRigid10016x01623 : NrcRepRigid 40096 21636 :=
  nrc_fullRank_rigidity heightCheck10016 heightCheck01623 cert10016x01623

end TruthMines.FanSubfieldObstruction.NrcSplitInputs
