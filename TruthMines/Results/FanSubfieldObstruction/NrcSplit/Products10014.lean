module

public import TruthMines.Results.FanSubfieldObstruction.NrcBlockRigidity
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Data10014
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Height012
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Height016
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Height100

set_option autoImplicit false

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.NrcSplitInputs

open GlynnSplitInputs

private theorem base10014x01233 : NrcBaseBlockCert row10014 row01233 basis10014x01233 combine10014x01233 inverse10014x01233 left10014x01233 right10014x01233 splitRank10014x01233 bezout10014x01233 bezoutProd10014x01233 :=
  NrcBaseBlockCert.of_check heightCheck10014.wide_eq heightCheck01233.wide_eq basisEncoding10014x01233
    rfl rfl rfl rfl rfl (by decide) rfl rfl

theorem cert10014x01233 : NrcQuadDropCert 26974 22041 row10014 row01233 basis10014x01233 combine10014x01233 inverse10014x01233 left10014x01233 right10014x01233 splitRank10014x01233 bezout10014x01233 bezoutProd10014x01233 poly10014x01233 quadLinear10014x01233 quadConst10014x01233 augBezout10014x01233 augBezoutProd10014x01233 augPoly10014x01233 secondPairLabel10014x01233 :=
  NrcQuadDropCert.of_base base10014x01233 heightCheck10014.wide_eq heightCheck01233.wide_eq
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl

theorem repRigid10014x01233 : NrcRepRigid 26974 22041 :=
  nrc_quadDrop_rigidity heightCheck10014 heightCheck01233 cert10014x01233

private theorem base10014x01252 : NrcBaseBlockCert row10014 row01252 basis10014x01252 combine10014x01252 inverse10014x01252 left10014x01252 right10014x01252 splitRank10014x01252 bezout10014x01252 bezoutProd10014x01252 :=
  NrcBaseBlockCert.of_check heightCheck10014.wide_eq heightCheck01252.wide_eq basisEncoding10014x01252
    rfl rfl rfl rfl rfl (by decide) rfl rfl

theorem cert10014x01252 : NrcQuadDropCert 26974 16938 row10014 row01252 basis10014x01252 combine10014x01252 inverse10014x01252 left10014x01252 right10014x01252 splitRank10014x01252 bezout10014x01252 bezoutProd10014x01252 poly10014x01252 quadLinear10014x01252 quadConst10014x01252 augBezout10014x01252 augBezoutProd10014x01252 augPoly10014x01252 secondPairLabel10014x01252 :=
  NrcQuadDropCert.of_base base10014x01252 heightCheck10014.wide_eq heightCheck01252.wide_eq
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl

theorem repRigid10014x01252 : NrcRepRigid 26974 16938 :=
  nrc_quadDrop_rigidity heightCheck10014 heightCheck01252 cert10014x01252

theorem cert10014x01631 : NrcFullRankCert row10014 row01631 basis10014x01631 combine10014x01631 inverse10014x01631 left10014x01631 right10014x01631 splitRank10014x01631 bezout10014x01631 bezoutProd10014x01631 poly10014x01631 :=
  NrcFullRankCert.of_check heightCheck10014.wide_eq heightCheck01631.wide_eq basisEncoding10014x01631
    rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl

theorem repRigid10014x01631 : NrcRepRigid 26974 9243 :=
  nrc_fullRank_rigidity heightCheck10014 heightCheck01631 cert10014x01631

end TruthMines.FanSubfieldObstruction.NrcSplitInputs
