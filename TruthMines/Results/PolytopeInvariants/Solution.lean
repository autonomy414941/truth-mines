module

public import TruthMines.Results.PolytopeInvariants.Statement
import TruthMines.Results.PolytopeInvariants.FreeSumRank

/-!
# Proof of Centered Polytope Invariants (`arXiv:2611.36446v1`, Question 3.13)
-/

set_option autoImplicit false

namespace TruthMines.Results.PolytopeInvariants

public theorem heQuestion3_13 : Claim.heQuestion3_13 :=
  ⟨fun P => freeSumRank P,
   fun P e => freeSumRank_mapLinearEquiv P e,
   fun hd he P Q => freeSumRank_freeSum hd he P Q,
   fun hd he hne P Q => freeSumRank_cartProd hd he hne P Q,
   freeSumRank_cartProd_unitInterval,
   fun P Q => freeSumRank_freeJoin P Q,
   fun d hd => ⟨crossPolytope d hd, freeSumRank_crossPolytope d hd⟩,
   ⟨pentagonPoly_card, freeSumRank_pentagon⟩⟩

end TruthMines.Results.PolytopeInvariants
