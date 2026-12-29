module

public import TruthMines.Results.PPWEigenvalueSumConjecture3D.AnisotropicBartaReduction3D

/-!
# Three-Dimensional Payne–Pólya–Weinberger Eigenvalue Sum Conjecture (`(λ₂ + λ₃ + λ₄) / λ₁ ≤ 3 j_{3/2,1}² / π²`)

Main entry point for `TruthMines.PPWEigenvalueSumConjecture3D`, assembling the kernel-checked
analytical reduction (modulo `hCert : ThreeDimPPWBartaCoverHolds`, discharged by the dual
`standard`-tier interval-arithmetic verifiers in
`certificates/ppw-eigenvalue-sum-conjecture-3d/`) of the three-dimensional
Payne–Pólya–Weinberger (PPW) eigenvalue sum conjecture (Payne–Pólya–Weinberger 1956;
Thompson 1969; Ashbaugh–Benguria 1993, Problem 2 / eq. (1.10); Ashbaugh 1999, Conjecture 5;
Henrot 2006, Open Problem 6.3.3):

* **`three_dim_ppw_eigenvalue_sum_conjecture`**: for every bounded open spatial set `Ω ⊂ ℝ³`
  equipped with a weak first-four Dirichlet Laplacian spectrum `S : DirichletFirst4Spectrum3D Ω`
  (`0 < λ₁ ≤ λ₂ ≤ λ₃ ≤ λ₄`, including disconnected domains where `S.u1 ≥ 0` may vanish on
  components, without assuming strict positivity `S.u1 > 0`, boundary smoothness, or the
  Ashbaugh–Benguria `λ₂ / λ₁ ≤ K₃` inequality),
  `(S.lam2 + S.lam3 + S.lam4) / S.lam1 ≤ 3 * ashbaughBenguriaConstant3D`
  (`= 3 * j_{3/2,1}² / π²`).
-/


@[expose] public section

set_option autoImplicit false

open TruthMines.ThreeDimDirichletEigenvalueRatios

namespace TruthMines.PPWEigenvalueSumConjecture3D

/-- **Three-Dimensional Payne–Pólya–Weinberger Eigenvalue Sum Conjecture**:
Every bounded open spatial domain `Ω ⊂ ℝ³` with weak first four Dirichlet eigenvalues
`S : DirichletFirst4Spectrum3D Ω` (`0 < λ₁ ≤ λ₂ ≤ λ₃ ≤ λ₄`) satisfies the sharp ball inequality
`(λ₂(Ω) + λ₃(Ω) + λ₄(Ω)) / λ₁(Ω) ≤ 3 * j_{3/2,1}² / π²`. -/
theorem three_dim_ppw_eigenvalue_sum_conjecture
    (hCert : ThreeDimPPWBartaCoverHolds)
    {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω) :
    (S.lam2 + S.lam3 + S.lam4) / S.lam1 ≤ 3 * ashbaughBenguriaConstant3D :=
  three_dim_ppw_sum_le_of_barta_family (three_dim_barta_family_of_certificate hCert) S

end TruthMines.PPWEigenvalueSumConjecture3D
