module

public import TruthMines.Results.FanSubfieldObstruction.NrcBlockRigidity
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Data10012
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Height012
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Height100

set_option autoImplicit false

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.NrcSplitInputs

open GlynnSplitInputs

theorem cert10012x01243 : NrcFullRankCert row10012 row01243 basis10012x01243 combine10012x01243 inverse10012x01243 left10012x01243 right10012x01243 splitRank10012x01243 bezout10012x01243 bezoutProd10012x01243 poly10012x01243 :=
  NrcFullRankCert.of_check heightCheck10012.wide_eq heightCheck01243.wide_eq basisEncoding10012x01243
    rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl

theorem repRigid10012x01243 : NrcRepRigid 13852 22770 :=
  nrc_fullRank_rigidity heightCheck10012 heightCheck01243 cert10012x01243

theorem cert10012x01248 : NrcFullRankCert row10012 row01248 basis10012x01248 combine10012x01248 inverse10012x01248 left10012x01248 right10012x01248 splitRank10012x01248 bezout10012x01248 bezoutProd10012x01248 poly10012x01248 :=
  NrcFullRankCert.of_check heightCheck10012.wide_eq heightCheck01248.wide_eq basisEncoding10012x01248
    rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl

theorem repRigid10012x01248 : NrcRepRigid 13852 55575 :=
  nrc_fullRank_rigidity heightCheck10012 heightCheck01248 cert10012x01248

theorem cert10012x01263 : NrcFullRankCert row10012 row01263 basis10012x01263 combine10012x01263 inverse10012x01263 left10012x01263 right10012x01263 splitRank10012x01263 bezout10012x01263 bezoutProd10012x01263 poly10012x01263 :=
  NrcFullRankCert.of_check heightCheck10012.wide_eq heightCheck01263.wide_eq basisEncoding10012x01263
    rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl

theorem repRigid10012x01263 : NrcRepRigid 13852 24228 :=
  nrc_fullRank_rigidity heightCheck10012 heightCheck01263 cert10012x01263

end TruthMines.FanSubfieldObstruction.NrcSplitInputs
