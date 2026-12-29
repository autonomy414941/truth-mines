module

public import TruthMines.Results.FanSubfieldObstruction.NrcBlockRigidity
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Data10015
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Height012
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Height016
public import TruthMines.Results.FanSubfieldObstruction.NrcSplit.Height100

set_option autoImplicit false

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.NrcSplitInputs

open GlynnSplitInputs

private theorem base10015x01233 : NrcBaseBlockCert row10015 row01233 basis10015x01233 combine10015x01233 inverse10015x01233 left10015x01233 right10015x01233 splitRank10015x01233 bezout10015x01233 bezoutProd10015x01233 :=
  NrcBaseBlockCert.of_check heightCheck10015.wide_eq heightCheck01233.wide_eq basisEncoding10015x01233
    rfl rfl rfl rfl rfl (by decide) rfl rfl

theorem cert10015x01233 : NrcQuadDropCert 33535 22041 row10015 row01233 basis10015x01233 combine10015x01233 inverse10015x01233 left10015x01233 right10015x01233 splitRank10015x01233 bezout10015x01233 bezoutProd10015x01233 poly10015x01233 quadLinear10015x01233 quadConst10015x01233 augBezout10015x01233 augBezoutProd10015x01233 augPoly10015x01233 secondPairLabel10015x01233 :=
  NrcQuadDropCert.of_base base10015x01233 heightCheck10015.wide_eq heightCheck01233.wide_eq
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl

theorem repRigid10015x01233 : NrcRepRigid 33535 22041 :=
  nrc_quadDrop_rigidity heightCheck10015 heightCheck01233 cert10015x01233

theorem cert10015x01258 : NrcFullRankCert row10015 row01258 basis10015x01258 combine10015x01258 inverse10015x01258 left10015x01258 right10015x01258 splitRank10015x01258 bezout10015x01258 bezoutProd10015x01258 poly10015x01258 :=
  NrcFullRankCert.of_check heightCheck10015.wide_eq heightCheck01258.wide_eq basisEncoding10015x01258
    rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl

theorem repRigid10015x01258 : NrcRepRigid 33535 56304 :=
  nrc_fullRank_rigidity heightCheck10015 heightCheck01258 cert10015x01258

private theorem base10015x01262 : NrcBaseBlockCert row10015 row01262 basis10015x01262 combine10015x01262 inverse10015x01262 left10015x01262 right10015x01262 splitRank10015x01262 bezout10015x01262 bezoutProd10015x01262 :=
  NrcBaseBlockCert.of_check heightCheck10015.wide_eq heightCheck01262.wide_eq basisEncoding10015x01262
    rfl rfl rfl rfl rfl (by decide) rfl rfl

theorem cert10015x01262 : NrcQuadDropCert 33535 17667 row10015 row01262 basis10015x01262 combine10015x01262 inverse10015x01262 left10015x01262 right10015x01262 splitRank10015x01262 bezout10015x01262 bezoutProd10015x01262 poly10015x01262 quadLinear10015x01262 quadConst10015x01262 augBezout10015x01262 augBezoutProd10015x01262 augPoly10015x01262 secondPairLabel10015x01262 :=
  NrcQuadDropCert.of_base base10015x01262 heightCheck10015.wide_eq heightCheck01262.wide_eq
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl

theorem repRigid10015x01262 : NrcRepRigid 33535 17667 :=
  nrc_quadDrop_rigidity heightCheck10015 heightCheck01262 cert10015x01262

theorem cert10015x01265 : NrcFullRankCert row10015 row01265 basis10015x01265 combine10015x01265 inverse10015x01265 left10015x01265 right10015x01265 splitRank10015x01265 bezout10015x01265 bezoutProd10015x01265 poly10015x01265 :=
  NrcFullRankCert.of_check heightCheck10015.wide_eq heightCheck01265.wide_eq basisEncoding10015x01265
    rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl

theorem repRigid10015x01265 : NrcRepRigid 33535 37350 :=
  nrc_fullRank_rigidity heightCheck10015 heightCheck01265 cert10015x01265

private theorem base10015x01601 : NrcBaseBlockCert row10015 row01601 basis10015x01601 combine10015x01601 inverse10015x01601 left10015x01601 right10015x01601 splitRank10015x01601 bezout10015x01601 bezoutProd10015x01601 :=
  NrcBaseBlockCert.of_check heightCheck10015.wide_eq heightCheck01601.wide_eq basisEncoding10015x01601
    rfl rfl rfl rfl rfl (by decide) rfl rfl

theorem cert10015x01601 : NrcQuadDropCert 33535 7056 row10015 row01601 basis10015x01601 combine10015x01601 inverse10015x01601 left10015x01601 right10015x01601 splitRank10015x01601 bezout10015x01601 bezoutProd10015x01601 poly10015x01601 quadLinear10015x01601 quadConst10015x01601 augBezout10015x01601 augBezoutProd10015x01601 augPoly10015x01601 secondPairLabel10015x01601 :=
  NrcQuadDropCert.of_base base10015x01601 heightCheck10015.wide_eq heightCheck01601.wide_eq
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl

theorem repRigid10015x01601 : NrcRepRigid 33535 7056 :=
  nrc_quadDrop_rigidity heightCheck10015 heightCheck01601 cert10015x01601

private theorem base10015x01631 : NrcBaseBlockCert row10015 row01631 basis10015x01631 combine10015x01631 inverse10015x01631 left10015x01631 right10015x01631 splitRank10015x01631 bezout10015x01631 bezoutProd10015x01631 :=
  NrcBaseBlockCert.of_check heightCheck10015.wide_eq heightCheck01631.wide_eq basisEncoding10015x01631
    rfl rfl rfl rfl rfl (by decide) rfl rfl

theorem cert10015x01631 : NrcQuadDropCert 33535 9243 row10015 row01631 basis10015x01631 combine10015x01631 inverse10015x01631 left10015x01631 right10015x01631 splitRank10015x01631 bezout10015x01631 bezoutProd10015x01631 poly10015x01631 quadLinear10015x01631 quadConst10015x01631 augBezout10015x01631 augBezoutProd10015x01631 augPoly10015x01631 secondPairLabel10015x01631 :=
  NrcQuadDropCert.of_base base10015x01631 heightCheck10015.wide_eq heightCheck01631.wide_eq
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl

theorem repRigid10015x01631 : NrcRepRigid 33535 9243 :=
  nrc_quadDrop_rigidity heightCheck10015 heightCheck01631 cert10015x01631

private theorem base10015x01635 : NrcBaseBlockCert row10015 row01635 basis10015x01635 combine10015x01635 inverse10015x01635 left10015x01635 right10015x01635 splitRank10015x01635 bezout10015x01635 bezoutProd10015x01635 :=
  NrcBaseBlockCert.of_check heightCheck10015.wide_eq heightCheck01635.wide_eq basisEncoding10015x01635
    rfl rfl rfl rfl rfl (by decide) rfl rfl

theorem cert10015x01635 : NrcQuadDropCert 33535 35487 row10015 row01635 basis10015x01635 combine10015x01635 inverse10015x01635 left10015x01635 right10015x01635 splitRank10015x01635 bezout10015x01635 bezoutProd10015x01635 poly10015x01635 quadLinear10015x01635 quadConst10015x01635 augBezout10015x01635 augBezoutProd10015x01635 augPoly10015x01635 secondPairLabel10015x01635 :=
  NrcQuadDropCert.of_base base10015x01635 heightCheck10015.wide_eq heightCheck01635.wide_eq
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl

theorem repRigid10015x01635 : NrcRepRigid 33535 35487 :=
  nrc_quadDrop_rigidity heightCheck10015 heightCheck01635 cert10015x01635

private theorem base10015x01642 : NrcBaseBlockCert row10015 row01642 basis10015x01642 combine10015x01642 inverse10015x01642 left10015x01642 right10015x01642 splitRank10015x01642 bezout10015x01642 bezoutProd10015x01642 :=
  NrcBaseBlockCert.of_check heightCheck10015.wide_eq heightCheck01642.wide_eq basisEncoding10015x01642
    rfl rfl rfl rfl rfl (by decide) rfl rfl

theorem cert10015x01642 : NrcQuadDropCert 33535 16533 row10015 row01642 basis10015x01642 combine10015x01642 inverse10015x01642 left10015x01642 right10015x01642 splitRank10015x01642 bezout10015x01642 bezoutProd10015x01642 poly10015x01642 quadLinear10015x01642 quadConst10015x01642 augBezout10015x01642 augBezoutProd10015x01642 augPoly10015x01642 secondPairLabel10015x01642 :=
  NrcQuadDropCert.of_base base10015x01642 heightCheck10015.wide_eq heightCheck01642.wide_eq
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl

theorem repRigid10015x01642 : NrcRepRigid 33535 16533 :=
  nrc_quadDrop_rigidity heightCheck10015 heightCheck01642 cert10015x01642

private theorem base10015x01681 : NrcBaseBlockCert row10015 row01681 basis10015x01681 combine10015x01681 inverse10015x01681 left10015x01681 right10015x01681 splitRank10015x01681 bezout10015x01681 bezoutProd10015x01681 :=
  NrcBaseBlockCert.of_check heightCheck10015.wide_eq heightCheck01681.wide_eq basisEncoding10015x01681
    rfl rfl rfl rfl rfl (by decide) rfl rfl

theorem cert10015x01681 : NrcQuadDropCert 33535 12888 row10015 row01681 basis10015x01681 combine10015x01681 inverse10015x01681 left10015x01681 right10015x01681 splitRank10015x01681 bezout10015x01681 bezoutProd10015x01681 poly10015x01681 quadLinear10015x01681 quadConst10015x01681 augBezout10015x01681 augBezoutProd10015x01681 augPoly10015x01681 secondPairLabel10015x01681 :=
  NrcQuadDropCert.of_base base10015x01681 heightCheck10015.wide_eq heightCheck01681.wide_eq
    (by decide) rfl rfl rfl rfl rfl rfl rfl rfl rfl (by decide) rfl

theorem repRigid10015x01681 : NrcRepRigid 33535 12888 :=
  nrc_quadDrop_rigidity heightCheck10015 heightCheck01681 cert10015x01681

theorem cert10015x01687 : NrcFullRankCert row10015 row01687 basis10015x01687 combine10015x01687 inverse10015x01687 left10015x01687 right10015x01687 splitRank10015x01687 bezout10015x01687 bezoutProd10015x01687 poly10015x01687 :=
  NrcFullRankCert.of_check heightCheck10015.wide_eq heightCheck01687.wide_eq basisEncoding10015x01687
    rfl rfl rfl rfl rfl (by decide) rfl rfl rfl rfl

theorem repRigid10015x01687 : NrcRepRigid 33535 52254 :=
  nrc_fullRank_rigidity heightCheck10015 heightCheck01687 cert10015x01687

end TruthMines.FanSubfieldObstruction.NrcSplitInputs
