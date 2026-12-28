module

public import TruthMines.Results.DirichletEigenvalueRatioBounds.Questions
public import TruthMines.Results.PPWEigenvalueSumConjecture.AnisotropicBartaReduction

/-!
# Planar Payne–Pólya–Weinberger Eigenvalue Sum Conjecture (`(λ₂ + λ₃) / λ₁ ≤ 2 j_{1,1}² / j_{0,1}²`)

Main entry point for `TruthMines.PPWEigenvalueSumConjecture`, assembling the kernel-checked
analytical reduction (modulo `hCert : PlanarPPWBartaCoverHolds`, discharged by the dual
`standard`-tier interval-arithmetic verifiers in `certificates/ppw-eigenvalue-sum-conjecture/`)
of the 1955/1956 planar Payne–Pólya–Weinberger (PPW) eigenvalue sum conjecture:

* **`planar_ppw_eigenvalue_sum_conjecture`**: for every bounded open planar set `Ω ⊂ ℝ²` equipped
  with a first-three Dirichlet Laplacian spectrum `S : DirichletFirst3Spectrum Ω`
  (`0 < λ₁ ≤ λ₂ ≤ λ₃`, including disconnected domains with `λ₁ = λ₂` where `S.u1 ≥ 0` may vanish
  on components, without assuming strict positivity `S.u1 > 0` on `Ω` or the Ashbaugh–Benguria
  `λ₂ / λ₁` bound),
  `(S.lam2 + S.lam3) / S.lam1 ≤ 2 * ashbaughBenguriaConstant` (`= 2 * j_{1,1}² / j_{0,1}²`).
* **`planarPaynePolyaWeinbergerDiskSumConjecture_of_certificate`**: discharges
  `PlanarPaynePolyaWeinbergerDiskSumConjecture` in
  `TruthMines.DirichletEigenvalueRatioBounds.Questions` from `hCert : PlanarPPWBartaCoverHolds`.
-/


@[expose] public section

set_option autoImplicit false

open TruthMines.DirichletEigenvalueRatioBounds

namespace TruthMines.PPWEigenvalueSumConjecture

/-- **Planar Payne–Pólya–Weinberger Eigenvalue Sum Conjecture (1955/1956)**:
Every bounded open planar domain `Ω ⊂ ℝ²` with first three Dirichlet eigenvalues
`S : DirichletFirst3Spectrum Ω` (`0 < λ₁ ≤ λ₂ ≤ λ₃`) satisfies the sharp disk inequality
`(λ₂(Ω) + λ₃(Ω)) / λ₁(Ω) ≤ 2 * j_{1,1}² / j_{0,1}²`. -/
theorem planar_ppw_eigenvalue_sum_conjecture
    (hCert : PlanarPPWBartaCoverHolds)
    {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω) :
    (S.lam2 + S.lam3) / S.lam1 ≤ 2 * ashbaughBenguriaConstant := by
  obtain ⟨h, T, b, G, hh0, hh1, hdet, hTT, hG_pos, hf₁, hf₂, hG_eq,
    hmean₁, hmean₂, hmass₁, hmass₂, hmass₁₂, hbal, hgrad_trace⟩ :=
    exists_diagonalized_isotropic_abTrial S
  have hdef := anisotropic_barta_energy_le_of_certificate hCert S hh0 hh1 hdet hTT
    hf₁ hf₂ hG_eq hbal hgrad_trace
  exact ppw_disk_sum_le_of_isotropic_contDiff_trial S hf₁ hf₂ hG_pos
    hmean₁ hmean₂ hmass₁ hmass₂ hmass₁₂ hdef

/-- Discharges `PlanarPaynePolyaWeinbergerDiskSumConjecture` from
`TruthMines.DirichletEigenvalueRatioBounds.Questions` without using its
`S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant` hypothesis. -/
theorem planarPaynePolyaWeinbergerDiskSumConjecture_of_certificate
    (hCert : PlanarPPWBartaCoverHolds) :
    PlanarPaynePolyaWeinbergerDiskSumConjecture :=
  fun S _ => planar_ppw_eigenvalue_sum_conjecture hCert S

end TruthMines.PPWEigenvalueSumConjecture
