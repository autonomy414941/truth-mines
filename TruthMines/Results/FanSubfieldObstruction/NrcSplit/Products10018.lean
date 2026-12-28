module

public import TruthMines.Results.FanSubfieldObstruction.NrcBlockRigidity
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Data10018
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Height016
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Height100

set_option autoImplicit false

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.NrcSplitInputs

open GlynnSplitInputs

theorem cert10018x01644 : NrcFullRankCert row10018 row01644 basis10018x01644 combine10018x01644 inverse10018x01644 left10018x01644 right10018x01644 splitRank10018x01644 bezout10018x01644 bezoutProd10018x01644 poly10018x01644 :=
  NrcFullRankCert.of_check heightCheck10018.wide_eq heightCheck01644.wide_eq basisEncoding10018x01644
    rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl

theorem repRigid10018x01644 : NrcRepRigid 53218 29655 :=
  nrc_fullRank_rigidity heightCheck10018 heightCheck01644 cert10018x01644

end TruthMines.FanSubfieldObstruction.NrcSplitInputs
