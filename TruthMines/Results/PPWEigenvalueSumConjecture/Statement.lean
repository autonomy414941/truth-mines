module

public import TruthMines.Results.DirichletEigenvalueRatioBounds.Statement
public import TruthMines.Results.PPWEigenvalueSumConjecture.Statement.Certificate

/-!
# Statements for the Planar Payne–Pólya–Weinberger Eigenvalue Sum Conjecture

Canonical claims for `TruthMines.Results.PPWEigenvalueSumConjecture`:

* `Claim.planar_ppw_eigenvalue_sum_conjecture`
* `Claim.planarPaynePolyaWeinbergerDiskSumConjecture_of_certificate`
-/

@[expose] public section

set_option autoImplicit false

open TruthMines.DirichletEigenvalueRatioBounds
open TruthMines.PPWEigenvalueSumConjecture

namespace TruthMines.Results.PPWEigenvalueSumConjecture

/-- **Planar Payne–Pólya–Weinberger Eigenvalue Sum Conjecture (1955/1956)**:
Every bounded open planar domain `Ω ⊂ ℝ²` with first three Dirichlet eigenvalues
`S : DirichletFirst3Spectrum Ω` (`0 < λ₁ ≤ λ₂ ≤ λ₃`) satisfies the sharp disk inequality
`(λ₂(Ω) + λ₃(Ω)) / λ₁(Ω) ≤ 2 * j_{1,1}² / j_{0,1}²`. -/
def Claim.planar_ppw_eigenvalue_sum_conjecture : Prop :=
  PlanarPPWBartaCoverHolds →
  ∀ {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω),
    (S.lam2 + S.lam3) / S.lam1 ≤ 2 * ashbaughBenguriaConstant

/-- Discharges `PlanarPaynePolyaWeinbergerDiskSumConjecture` from
`TruthMines.DirichletEigenvalueRatioBounds.Questions` without using its
`S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant` hypothesis. -/
def Claim.planarPaynePolyaWeinbergerDiskSumConjecture_of_certificate : Prop :=
  PlanarPPWBartaCoverHolds →
  ∀ {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω),
    S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant →
    (S.lam2 + S.lam3) / S.lam1 ≤ 2 * ashbaughBenguriaConstant

end TruthMines.Results.PPWEigenvalueSumConjecture
