import TruthMines.Frontier
import TruthMines.DirichletEigenvalueRatioBounds.MainBounds

/-!
# Named Questions and Frontier for Planar Dirichlet Laplacian Eigenvalue Ratios

For a bounded open planar domain `Ω ⊂ ℝ²` with Dirichlet Laplacian eigenvalues
`0 < λ₁(Ω) ≤ λ₂(Ω) ≤ λ₃(Ω) ≤ ⋯`, Payne, Pólya, and Weinberger (1956) proved `λ₂ / λ₁ ≤ 3` and
`(λ₂ + λ₃) / λ₁ ≤ 6`, and conjectured that both ratios `(λ₂ / λ₁)` and `(λ₂ + λ₃) / λ₁` are
maximized by the Euclidean disk, where `λ₂ / λ₁ = λ₃ / λ₁ = K := j_{1,1}² / j_{0,1}² ≈ 2.5387`
and `(λ₂ + λ₃) / λ₁ = 2 K ≈ 5.0775`.

Ashbaugh and Benguria (1992) proved the sharp `λ₂ / λ₁ ≤ K` conjecture. For `(λ₂ + λ₃) / λ₁`,
successive upper bounds lowered `6` to `3 + √7 ≈ 5.6458` (Brands 1964), `5.622` (Hile–Protter
1980), `(15 + √345) / 6 ≈ 5.5957` (Marcellini 1980), `5.50661` (Ashbaugh–Benguria 1996), and
`5.3507` (Chen–Zheng 2011). For `λ₃ / λ₁` alone, the standing published upper bound is `3.83103`
(Ashbaugh–Benguria 1996; Ashbaugh 1999 survey), while the largest known value is `35 / 11 ≈ 3.1818`
attained by the `√8 × √3` rectangle.

This module registers our formally verified upper bounds:

* `λ₃ / λ₁ < 3775663 / 1024000` (`< 3.6872`)
* `(λ₂ + λ₃) / λ₁ < 5400747 / 1024000` (`< 5.2742`)
* `(λ₂ + λ₃) / λ₁ < 1345251 / 256000` (`< 5.2549`, conditional on the planar reciprocal-gap
  inequality announced by Li, Tang, and Zhang 2026)

together with the open sharp conjectures `λ₃ / λ₁ ≤ 35 / 11` and `(λ₂ + λ₃) / λ₁ ≤ 2 K` for
`#frontier`.
-/

set_option autoImplicit false

namespace TruthMines.DirichletEigenvalueRatioBounds

/-! ## Settled questions -/

/-- **Planar Third-to-First Dirichlet Eigenvalue Ratio Upper Bound (`< 3775663 / 1024000`)**:
Every bounded open planar domain `Ω ⊂ ℝ²` with first three Dirichlet eigenvalues
`S : DirichletFirstThreeSpectrum Ω` satisfying the Ashbaugh–Benguria inequality
`S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant` satisfies `S.lam3 / S.lam1 < 3775663 / 1024000`
(`≈ 3.6871709 < 3.6872`), improving `3.83103` of Ashbaugh and Benguria (1996). -/
@[open_question, search_keys "Dirichlet Laplacian eigenvalue ratio" "lambda_3/lambda_1" "3775663/1024000" "Ashbaugh Benguria 1996" "3.83103"]
def PlanarDirichletThirdEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set Plane} (S : DirichletFirstThreeSpectrum Ω),
    S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant →
    S.lam3 / S.lam1 < 3775663 / 1024000

/-- Proof of `PlanarDirichletThirdEigenvalueRatioBound` from
`planar_dirichlet_third_eigenvalue_ratio_lt`. -/
theorem planarDirichletThirdEigenvalueRatioBound_proved :
    PlanarDirichletThirdEigenvalueRatioBound :=
  fun S hAB => planar_dirichlet_third_eigenvalue_ratio_lt S hAB

/-- **Planar Sum-to-First Dirichlet Eigenvalue Ratio Upper Bound (`< 5400747 / 1024000`)**:
Every bounded open planar domain `Ω ⊂ ℝ²` with first three Dirichlet eigenvalues
`S : DirichletFirstThreeSpectrum Ω` satisfying the Ashbaugh–Benguria inequality
`S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant` satisfies
`(S.lam2 + S.lam3) / S.lam1 < 5400747 / 1024000` (`≈ 5.2741670 < 5.2742`), improving `5.3507`
of Chen and Zheng (2011). -/
@[open_question, search_keys "Payne Polya Weinberger" "(lambda_2+lambda_3)/lambda_1" "5400747/1024000" "Chen Zheng 2011" "5.3507"]
def PlanarDirichletSumEigenvalueRatioBound : Prop :=
  ∀ {Ω : Set Plane} (S : DirichletFirstThreeSpectrum Ω),
    S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant →
    (S.lam2 + S.lam3) / S.lam1 < 5400747 / 1024000

/-- Proof of `PlanarDirichletSumEigenvalueRatioBound` from
`planar_dirichlet_sum_eigenvalue_ratio_lt`. -/
theorem planarDirichletSumEigenvalueRatioBound_proved :
    PlanarDirichletSumEigenvalueRatioBound :=
  fun S hAB => planar_dirichlet_sum_eigenvalue_ratio_lt S hAB

/-- **Planar Sum-to-First Dirichlet Ratio Bound under Reciprocal-Gap Inequality (`< 1345251 / 256000`)**:
Every bounded open planar domain `Ω ⊂ ℝ²` with first three Dirichlet eigenvalues
`S : DirichletFirstThreeSpectrum Ω` satisfying both the Ashbaugh–Benguria inequality and the
planar reciprocal-gap inequality satisfies `(S.lam2 + S.lam3) / S.lam1 < 1345251 / 256000`
(`≈ 5.2548867 < 5.2549`). -/
@[open_question, search_keys "reciprocal-gap conjecture" "(lambda_2+lambda_3)/lambda_1" "1345251/256000" "Li Tang Zhang 2026" "Ashbaugh Benguria"]
def PlanarDirichletReciprocalGapSumRatioBound : Prop :=
  ∀ {Ω : Set Plane} (S : DirichletFirstThreeSpectrum Ω),
    S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant →
    2 / (ashbaughBenguriaConstant - 1) ≤
      S.lam1 / (S.lam2 - S.lam1) + S.lam1 / (S.lam3 - S.lam1) →
    (S.lam2 + S.lam3) / S.lam1 < 1345251 / 256000

/-- Proof of `PlanarDirichletReciprocalGapSumRatioBound` from
`planar_dirichlet_reciprocal_gap_sum_ratio_lt`. -/
theorem planarDirichletReciprocalGapSumRatioBound_proved :
    PlanarDirichletReciprocalGapSumRatioBound :=
  fun S hAB hRG => planar_dirichlet_reciprocal_gap_sum_ratio_lt S hAB hRG

/-! ## Open next questions in the vein -/

/-- **Payne–Pólya–Weinberger Disk Conjecture for `(λ₂ + λ₃) / λ₁` (1956)**:
Does every bounded open planar domain `Ω ⊂ ℝ²` satisfy
`(λ₂(Ω) + λ₃(Ω)) / λ₁(Ω) ≤ 2 j_{1,1}² / j_{0,1}²` (attained by the Euclidean disk)? -/
@[open_question, search_keys "Payne Polya Weinberger conjecture" "(lambda_2+lambda_3)/lambda_1" "disk maximizer" "2 j_{1,1}^2 / j_{0,1}^2"]
def PlanarPaynePolyaWeinbergerDiskSumConjecture : Prop :=
  ∀ {Ω : Set Plane} (S : DirichletFirstThreeSpectrum Ω),
    S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant →
    (S.lam2 + S.lam3) / S.lam1 ≤ 2 * ashbaughBenguriaConstant

/-- **Planar `λ₃ / λ₁ ≤ 35 / 11` Rectangle Conjecture (Ashbaugh 1999)**:
Does every bounded open planar domain `Ω ⊂ ℝ²` satisfy `λ₃(Ω) / λ₁(Ω) ≤ 35 / 11` (attained by
a rectangle of aspect ratio `√(8 / 3)`)? -/
@[open_question, search_keys "Dirichlet eigenvalue ratio conjecture" "lambda_3/lambda_1" "35/11" "Mark Ashbaugh 1999" "rectangle maximizer"]
def PlanarDirichletThirdEigenvalueRectangleConjecture : Prop :=
  ∀ {Ω : Set Plane} (S : DirichletFirstThreeSpectrum Ω),
    S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant →
    S.lam3 / S.lam1 ≤ 35 / 11

end TruthMines.DirichletEigenvalueRatioBounds
