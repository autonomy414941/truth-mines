module

public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.Statement
public import TruthMines.Results.PPWEigenvalueSumConjecture3D.Statement.Certificate

/-!
# Statements for the Three-Dimensional Payne–Pólya–Weinberger Eigenvalue Sum Conjecture

Canonical claim for `TruthMines.Results.PPWEigenvalueSumConjecture3D`:

* `Claim.three_dim_ppw_eigenvalue_sum_conjecture`
-/

@[expose] public section

set_option autoImplicit false

open TruthMines.ThreeDimDirichletEigenvalueRatios
open TruthMines.PPWEigenvalueSumConjecture3D

namespace TruthMines.Results.PPWEigenvalueSumConjecture3D

/-- **Three-Dimensional Payne–Pólya–Weinberger Eigenvalue Sum Conjecture**:
Every bounded open spatial domain `Ω ⊂ ℝ³` with weak first four Dirichlet eigenvalues
`S : DirichletFirst4Spectrum3D Ω` (`0 < λ₁ ≤ λ₂ ≤ λ₃ ≤ λ₄`) satisfies the sharp ball inequality
`(λ₂(Ω) + λ₃(Ω) + λ₄(Ω)) / λ₁(Ω) ≤ 3 * j_{3/2,1}² / π²`. -/
def Claim.three_dim_ppw_eigenvalue_sum_conjecture : Prop :=
  ThreeDimPPWBartaCoverHolds →
  ∀ {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω),
    (S.lam2 + S.lam3 + S.lam4) / S.lam1 ≤ 3 * ashbaughBenguriaConstant3D

end TruthMines.Results.PPWEigenvalueSumConjecture3D
