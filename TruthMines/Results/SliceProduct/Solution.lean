module

public import TruthMines.Results.SliceProduct.Statement
import TruthMines.Results.SliceProduct.Classification

/-!
# Solutions for Ordinary Slice Rank of Kronecker Squares
-/

namespace TruthMines.Results.SliceProduct

public theorem restriction : Claim.restriction :=
  fun D hD e B T he => restriction_aux D hD e B T he

public theorem kronecker : Claim.kronecker :=
  fun T D hD b => kronecker_aux T D hD b

public theorem full : Claim.full := by
  intro K L J _ _ _ _ _ S _ _ _ D hD b
  exact full_aux S D hD b

public theorem square_bounds : Claim.square_bounds :=
  fun hd h m => square_bounds_aux hd h m

public theorem failure : Claim.failure :=
  fun hd h C => failure_aux hd h C

public theorem counterexample : Claim.counterexample := by
  intro d _ p _ hd C
  exact counterexample_aux p hd C

public theorem descent : Claim.descent := by
  intro K I _ _ d p _ _ _ _ L _ _ b hb T
  exact descent_aux L b hb T

public theorem classification : Claim.classification :=
  fun hd => classification_aux hd

end TruthMines.Results.SliceProduct
