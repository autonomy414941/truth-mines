module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import TruthMines.Results.DirichletEigenvalueRatioBounds.Statement.Bessel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TruthMines.Core.Analysis.CompactTests

/-!
# Statements for Planar Dirichlet Laplacian Eigenvalue Ratio Bounds

Canonical definitions and headline claims for the planar Dirichlet Laplacian eigenvalue ratio
upper bounds:

* `Claim.planar_dirichlet_eigenvalue_ratio_bounds`
* `Claim.planar_dirichlet_third_eigenvalue_ratio_lt`
* `Claim.planar_dirichlet_sum_eigenvalue_ratio_lt`
* `Claim.planar_dirichlet_reciprocal_gap_sum_ratio_lt`
* `Claim.planar_dirichlet_reciprocal_gap_sum_ratio_le`
-/

@[expose] public section

set_option autoImplicit false

open scoped Topology
open Filter MeasureTheory

namespace TruthMines.DirichletEigenvalueRatioBounds

noncomputable section

/-- The Euclidean plane `ℝ × ℝ` equipped with Lebesgue product measure `volume`. -/
abbrev Plane : Type := ℝ × ℝ

/-- Standard Euclidean inner product on `ℝ × ℝ`. -/
def euclidDot (u v : Plane) : ℝ :=
  u.1 * v.1 + u.2 * v.2

/-- Gradient of a function `φ : Plane → ℝ` via Fréchet partial derivatives along `(1, 0)` and `(0, 1)`. -/
def planeGrad (φ : Plane → ℝ) (p : Plane) : Plane :=
  (fderiv ℝ φ p (1, 0), fderiv ℝ φ p (0, 1))

/-- A function `φ : Plane → ℝ` belongs to $C^1_c(\Omega)$ when it is `C¹` on `ℝ²`, compactly
supported, and its topological support `tsupport φ` lies inside `Ω`. -/
def IsTestFunction (Ω : Set Plane) (φ : Plane → ℝ) : Prop :=
  TruthMines.Core.Analysis.IsC1TestOn Ω φ

/-- Concrete $H^1_0(\Omega)$ membership as the $H^1(\mathbb{R}^2)$ norm closure of
$C^1_c(\Omega)$ test functions, carrying an explicit weak gradient `du : Plane → Plane`. -/
structure MemH1Zero (Ω : Set Plane) (u : Plane → ℝ) (du : Plane → Plane) : Prop where
  aestronglyMeasurable_val : AEStronglyMeasurable u volume
  aestronglyMeasurable_grad_fst : AEStronglyMeasurable (fun p => (du p).1) volume
  aestronglyMeasurable_grad_snd : AEStronglyMeasurable (fun p => (du p).2) volume
  integrable_sq : Integrable (fun p => (u p) ^ 2)
  integrable_grad_fst_sq : Integrable (fun p => ((du p).1) ^ 2)
  integrable_grad_snd_sq : Integrable (fun p => ((du p).2) ^ 2)
  zero_outside : ∀ p, p ∉ Ω → u p = 0 ∧ du p = (0, 0)
  approx : ∃ φ : ℕ → Plane → ℝ,
    (∀ n, IsTestFunction Ω (φ n)) ∧
    Tendsto (fun n => ∫ p : Plane, (φ n p - u p) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ p : Plane, ((planeGrad (φ n) p).1 - (du p).1) ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ p : Plane, ((planeGrad (φ n) p).2 - (du p).2) ^ 2) atTop (𝓝 0)

/-- Weak variational characterization of the first three Dirichlet Laplacian eigenvalues
`0 < lam1 ≤ lam2 ≤ lam3` and first two $L^2$-orthonormal eigenfunctions `u1, u2 ∈ H^1_0(Ω)` on a
bounded open planar domain `Ω ⊂ ℝ²`, with `u1 ≥ 0` bounded in $L^\infty(\Omega)$
(`main.tex`, Lemmas 2.1 and 2.2(a)). -/
structure DirichletFirst3Spectrum (Ω : Set Plane) where
  isOpen_domain : IsOpen Ω
  isBounded_domain : Bornology.IsBounded Ω
  lam1 : ℝ
  lam2 : ℝ
  lam3 : ℝ
  lam1_pos : 0 < lam1
  lam1_le_lam2 : lam1 ≤ lam2
  lam2_le_lam3 : lam2 ≤ lam3
  u1 : Plane → ℝ
  du1 : Plane → Plane
  u2 : Plane → ℝ
  du2 : Plane → Plane
  memH1_u1 : MemH1Zero Ω u1 du1
  memH1_u2 : MemH1Zero Ω u2 du2
  u1_nonneg : ∀ p, 0 ≤ u1 p
  u1_upper : ℝ
  u1_upper_nonneg : 0 ≤ u1_upper
  u1_le_upper : ∀ p, u1 p ≤ u1_upper
  norm_sq_u1 : ∫ p : Plane, (u1 p) ^ 2 = 1
  norm_sq_u2 : ∫ p : Plane, (u2 p) ^ 2 = 1
  orth_u1_u2 : ∫ p : Plane, u1 p * u2 p = 0
  weak_eigen_u1 : ∀ (φ : Plane → ℝ) (dφ : Plane → Plane),
    MemH1Zero Ω φ dφ →
      ∫ p : Plane, euclidDot (du1 p) (dφ p) = lam1 * ∫ p : Plane, u1 p * φ p
  weak_eigen_u2 : ∀ (φ : Plane → ℝ) (dφ : Plane → Plane),
    MemH1Zero Ω φ dφ →
      ∫ p : Plane, euclidDot (du2 p) (dφ p) = lam2 * ∫ p : Plane, u2 p * φ p
  rayleigh_lam3 : ∀ (φ : Plane → ℝ) (dφ : Plane → Plane),
    MemH1Zero Ω φ dφ →
      (∫ p : Plane, φ p * u1 p = 0) →
      (∫ p : Plane, φ p * u2 p = 0) →
      lam3 * ∫ p : Plane, (φ p) ^ 2 ≤ ∫ p : Plane, euclidDot (dφ p) (dφ p)

end

end TruthMines.DirichletEigenvalueRatioBounds

namespace TruthMines.Results.DirichletEigenvalueRatioBounds

open TruthMines.DirichletEigenvalueRatioBounds

/-- **Theorem 1.1 (`thm:main`)**: For every bounded open planar domain `Ω ⊂ ℝ²` with first three
Dirichlet eigenvalues `S : DirichletFirst3Spectrum Ω` satisfying the Ashbaugh–Benguria
inequality `S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant` (`λ₂ / λ₁ ≤ j_(1, 1)² / j_(0, 1)²`),
`S.lam3 / S.lam1 < 3775663 / 1024000` (`< 3.6872`) and
`(S.lam2 + S.lam3) / S.lam1 < 5400747 / 1024000` (`< 5.2742`). -/
def Claim.planar_dirichlet_eigenvalue_ratio_bounds : Prop :=
  ∀ {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω),
    S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant →
    S.lam3 / S.lam1 < 3775663 / 1024000 ∧
    (S.lam2 + S.lam3) / S.lam1 < 5400747 / 1024000

/-- **Theorem 1.1 (first bound)**: `λ₃ / λ₁ < 3775663 / 1024000` (`≈ 3.6871709 < 3.6872`),
improving `3.83103` of Ashbaugh–Benguria (1996). -/
def Claim.planar_dirichlet_third_eigenvalue_ratio_lt : Prop :=
  ∀ {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω),
    S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant →
    S.lam3 / S.lam1 < 3775663 / 1024000

/-- **Theorem 1.1 (second bound)**: `(λ₂ + λ₃) / λ₁ < 5400747 / 1024000`
(`≈ 5.2741670 < 5.2742`), improving `5.3507` of Chen–Zheng (2011). -/
def Claim.planar_dirichlet_sum_eigenvalue_ratio_lt : Prop :=
  ∀ {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω),
    S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant →
    (S.lam2 + S.lam3) / S.lam1 < 5400747 / 1024000

/-- **Corollary 1.3 (`cor:rg`, strict)**: Under the Ashbaugh–Benguria inequality and the planar
reciprocal-gap inequality
`2 / (ashbaughBenguriaConstant - 1) ≤ S.lam1 / (S.lam2 - S.lam1) + S.lam1 / (S.lam3 - S.lam1)`
(Li–Tang–Zhang 2026 preprint), `(S.lam2 + S.lam3) / S.lam1 < 1345251 / 256000` (`< 5.2549`). -/
def Claim.planar_dirichlet_reciprocal_gap_sum_ratio_lt : Prop :=
  ∀ {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω),
    S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant →
    2 / (ashbaughBenguriaConstant - 1) ≤
      S.lam1 / (S.lam2 - S.lam1) + S.lam1 / (S.lam3 - S.lam1) →
    (S.lam2 + S.lam3) / S.lam1 < 1345251 / 256000

/-- **Corollary 1.3 (`cor:rg`, non-strict)**. -/
def Claim.planar_dirichlet_reciprocal_gap_sum_ratio_le : Prop :=
  ∀ {Ω : Set Plane} (S : DirichletFirst3Spectrum Ω),
    S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant →
    2 / (ashbaughBenguriaConstant - 1) ≤
      S.lam1 / (S.lam2 - S.lam1) + S.lam1 / (S.lam3 - S.lam1) →
    (S.lam2 + S.lam3) / S.lam1 ≤ 1345251 / 256000

end TruthMines.Results.DirichletEigenvalueRatioBounds
