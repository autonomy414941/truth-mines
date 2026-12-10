import TruthMines.FanSubfieldObstruction.NrcBlockRigidity
import TruthMines.FanSubfieldObstruction.NrcSplit.Data10013
import TruthMines.FanSubfieldObstruction.NrcSplit.Height012
import TruthMines.FanSubfieldObstruction.NrcSplit.Height016
import TruthMines.FanSubfieldObstruction.NrcSplit.Height100

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction.NrcSplitInputs

open GlynnSplitInputs

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert10013x01234 : NrcQuadDropCert 20413 28602 row10013 row01234 basis10013x01234 combine10013x01234 inverse10013x01234 left10013x01234 right10013x01234 splitRank10013x01234 bezout10013x01234 bezoutProd10013x01234 poly10013x01234 quadLinear10013x01234 quadConst10013x01234 augBezout10013x01234 augBezoutProd10013x01234 augPoly10013x01234 secondPairLabel10013x01234 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_⟩
  · exact basisEncoding10013x01234
  · check_rows
  · check_rows
  · check_rows
  · check_rows
  · decide +kernel
  · check_rows
  · check_rows
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · check_rows
  · check_rows
  · check_rows
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem repRigid10013x01234 : NrcRepRigid 20413 28602 :=
  nrc_quadDrop_rigidity heightCheck10013 heightCheck01234 cert10013x01234

theorem cert10013x01236 : NrcQuadDropCert 20413 41724 row10013 row01236 basis10013x01236 combine10013x01236 inverse10013x01236 left10013x01236 right10013x01236 splitRank10013x01236 bezout10013x01236 bezoutProd10013x01236 poly10013x01236 quadLinear10013x01236 quadConst10013x01236 augBezout10013x01236 augBezoutProd10013x01236 augPoly10013x01236 secondPairLabel10013x01236 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_⟩
  · exact basisEncoding10013x01236
  · check_rows
  · check_rows
  · check_rows
  · check_rows
  · decide +kernel
  · check_rows
  · check_rows
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · check_rows
  · check_rows
  · check_rows
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem repRigid10013x01236 : NrcRepRigid 20413 41724 :=
  nrc_quadDrop_rigidity heightCheck10013 heightCheck01236 cert10013x01236

theorem cert10013x01253 : NrcFullRankCert row10013 row01253 basis10013x01253 combine10013x01253 inverse10013x01253 left10013x01253 right10013x01253 splitRank10013x01253 bezout10013x01253 bezoutProd10013x01253 poly10013x01253 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩, ?_, ?_⟩
  · exact basisEncoding10013x01253
  · check_rows
  · check_rows
  · check_rows
  · check_rows
  · decide +kernel
  · check_rows
  · check_rows
  · decide +kernel
  · decide +kernel

theorem repRigid10013x01253 : NrcRepRigid 20413 23499 :=
  nrc_fullRank_rigidity heightCheck10013 heightCheck01253 cert10013x01253

theorem cert10013x01256 : NrcQuadDropCert 20413 43182 row10013 row01256 basis10013x01256 combine10013x01256 inverse10013x01256 left10013x01256 right10013x01256 splitRank10013x01256 bezout10013x01256 bezoutProd10013x01256 poly10013x01256 quadLinear10013x01256 quadConst10013x01256 augBezout10013x01256 augBezoutProd10013x01256 augPoly10013x01256 secondPairLabel10013x01256 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_⟩
  · exact basisEncoding10013x01256
  · check_rows
  · check_rows
  · check_rows
  · check_rows
  · decide +kernel
  · check_rows
  · check_rows
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · check_rows
  · check_rows
  · check_rows
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem repRigid10013x01256 : NrcRepRigid 20413 43182 :=
  nrc_quadDrop_rigidity heightCheck10013 heightCheck01256 cert10013x01256

theorem cert10013x01263 : NrcFullRankCert row10013 row01263 basis10013x01263 combine10013x01263 inverse10013x01263 left10013x01263 right10013x01263 splitRank10013x01263 bezout10013x01263 bezoutProd10013x01263 poly10013x01263 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩, ?_, ?_⟩
  · exact basisEncoding10013x01263
  · check_rows
  · check_rows
  · check_rows
  · check_rows
  · decide +kernel
  · check_rows
  · check_rows
  · decide +kernel
  · decide +kernel

theorem repRigid10013x01263 : NrcRepRigid 20413 24228 :=
  nrc_fullRank_rigidity heightCheck10013 heightCheck01263 cert10013x01263

theorem cert10013x01601 : NrcFullRankCert row10013 row01601 basis10013x01601 combine10013x01601 inverse10013x01601 left10013x01601 right10013x01601 splitRank10013x01601 bezout10013x01601 bezoutProd10013x01601 poly10013x01601 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩, ?_, ?_⟩
  · exact basisEncoding10013x01601
  · check_rows
  · check_rows
  · check_rows
  · check_rows
  · decide +kernel
  · check_rows
  · check_rows
  · decide +kernel
  · decide +kernel

theorem repRigid10013x01601 : NrcRepRigid 20413 7056 :=
  nrc_fullRank_rigidity heightCheck10013 heightCheck01601 cert10013x01601

theorem cert10013x01622 : NrcFullRankCert row10013 row01622 basis10013x01622 combine10013x01622 inverse10013x01622 left10013x01622 right10013x01622 splitRank10013x01622 bezout10013x01622 bezoutProd10013x01622 poly10013x01622 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩, ?_, ?_⟩
  · exact basisEncoding10013x01622
  · check_rows
  · check_rows
  · check_rows
  · check_rows
  · decide +kernel
  · check_rows
  · check_rows
  · decide +kernel
  · decide +kernel

theorem repRigid10013x01622 : NrcRepRigid 20413 15075 :=
  nrc_fullRank_rigidity heightCheck10013 heightCheck01622 cert10013x01622

theorem cert10013x01632 : NrcFullRankCert row10013 row01632 basis10013x01632 combine10013x01632 inverse10013x01632 left10013x01632 right10013x01632 splitRank10013x01632 bezout10013x01632 bezoutProd10013x01632 poly10013x01632 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩, ?_, ?_⟩
  · exact basisEncoding10013x01632
  · check_rows
  · check_rows
  · check_rows
  · check_rows
  · decide +kernel
  · check_rows
  · check_rows
  · decide +kernel
  · decide +kernel

theorem repRigid10013x01632 : NrcRepRigid 20413 15804 :=
  nrc_fullRank_rigidity heightCheck10013 heightCheck01632 cert10013x01632

theorem cert10013x01634 : NrcQuadDropCert 20413 28926 row10013 row01634 basis10013x01634 combine10013x01634 inverse10013x01634 left10013x01634 right10013x01634 splitRank10013x01634 bezout10013x01634 bezoutProd10013x01634 poly10013x01634 quadLinear10013x01634 quadConst10013x01634 augBezout10013x01634 augBezoutProd10013x01634 augPoly10013x01634 secondPairLabel10013x01634 := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_, ?_⟩, by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, ?_⟩
  · exact basisEncoding10013x01634
  · check_rows
  · check_rows
  · check_rows
  · check_rows
  · decide +kernel
  · check_rows
  · check_rows
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · check_rows
  · check_rows
  · check_rows
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem repRigid10013x01634 : NrcRepRigid 20413 28926 :=
  nrc_quadDrop_rigidity heightCheck10013 heightCheck01634 cert10013x01634

end TruthMines.FanSubfieldObstruction.NrcSplitInputs
