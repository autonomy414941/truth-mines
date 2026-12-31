module

public import TruthMines.Results.QuarticCMHochschildRank.Statement.Basic

/-!
# Lemmas for Exterior-Algebra Hochschild Contraction

Re-exports the pure definitions from `Statement/Basic.lean` together with `liftHolDual_apply` and
`hochschildGenOp_sq_zero`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.QuarticCMHochschildRank

open TruthMines.Core.AlgebraicGeometry.Hodge

variable {K : Type*} [CommRing K] {d : ℕ}

@[simp]
lemma liftHolDual_apply (ξ : Module.Dual K (HolCotangent K d)) (v : CotangentSpace K d) :
    liftHolDual ξ v = ξ v.1 := rfl

/-- Every degree-1 Hochschild generator `(ξ, η)` squares to `0` as an endomorphism of
`DolbeaultCohomology K d`. -/
theorem hochschildGenOp_sq_zero (p : HochschildGen K d) :
    hochschildGenOp p * hochschildGenOp p = 0 :=
  coordHochschildGenOp_sq_zero p

end TruthMines.QuarticCMHochschildRank
