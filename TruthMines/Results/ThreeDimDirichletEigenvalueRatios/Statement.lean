module

public import Mathlib.Analysis.SpecialFunctions.Bessel
public import TruthMines.Results.ThreeDimDirichletEigenvalueRatios.Statement.Bessel
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TruthMines.Core.Analysis.CompactTests

/-!
# Statements for Three-Dimensional Dirichlet Laplacian Eigenvalue Ratios

Canonical definitions and headline claims for the three-dimensional Dirichlet Laplacian
eigenvalue ratio upper bounds:

* `Claim.third_to_first_eigenvalue_ratio_lt_3d`
* `Claim.fourth_to_first_eigenvalue_ratio_lt_3d`
* `Claim.ppw_three_term_sum_lt_3d`
* `Claim.ppw_three_term_sum_lt_of_ashbaugh_benguria_3d`
-/

@[expose] public section

set_option autoImplicit false

open scoped Topology
open Filter MeasureTheory

namespace TruthMines.ThreeDimDirichletEigenvalueRatios

noncomputable section

/-- Three-dimensional Euclidean space `ℝ × ℝ × ℝ` (`= ℝ × Plane`) with Lebesgue measure `volume`. -/
abbrev Space3 : Type := ℝ × ℝ × ℝ

/-- Zero vector in `Space3`. -/
abbrev zero3 : Space3 := (0, 0, 0)

/-- Coordinate accessor `0, 1, 2` on `Space3`. -/
def coord3 (a : Fin 3) (v : Space3) : ℝ :=
  match a.val with
  | 0 => v.1
  | 1 => v.2.1
  | _ => v.2.2

/-- Standard Euclidean inner product on `Space3`. -/
def euclidDot3 (u v : Space3) : ℝ :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Gradient of `φ : Space3 → ℝ` via Fréchet partial derivatives along `(1,0,0), (0,1,0), (0,0,1)`. -/
def spaceGrad (φ : Space3 → ℝ) (p : Space3) : Space3 :=
  (fderiv ℝ φ p (1, 0, 0), fderiv ℝ φ p (0, 1, 0), fderiv ℝ φ p (0, 0, 1))

/-- Membership in $C^1_c(\Omega)$ for `Ω ⊆ ℝ³`. -/
def IsTestFunction3 (Ω : Set Space3) (φ : Space3 → ℝ) : Prop :=
  TruthMines.Core.Analysis.IsC1TestOn Ω φ

/-- Concrete $H^1_0(\Omega)$ membership on `Ω ⊆ ℝ³` as the $H^1(\mathbb{R}^3)$ norm closure
of $C^1_c(\Omega)$ test functions, carrying an explicit weak gradient `du : Space3 → Space3`. -/
structure MemH1Zero3 (Ω : Set Space3) (u : Space3 → ℝ) (du : Space3 → Space3) : Prop where
  aestronglyMeasurable_val : AEStronglyMeasurable u volume
  aestronglyMeasurable_grad : ∀ a : Fin 3, AEStronglyMeasurable (fun p => coord3 a (du p)) volume
  integrable_sq : Integrable (fun p => (u p) ^ 2)
  integrable_grad_sq : ∀ a : Fin 3, Integrable (fun p => (coord3 a (du p)) ^ 2)
  zero_outside : ∀ p, p ∉ Ω → u p = 0 ∧ du p = zero3
  approx : ∃ φ : ℕ → Space3 → ℝ,
    (∀ n, IsTestFunction3 Ω (φ n)) ∧
    Tendsto (fun n => ∫ p : Space3, (φ n p - u p) ^ 2) atTop (𝓝 0) ∧
    (∀ a : Fin 3, Tendsto (fun n => ∫ p : Space3,
      (coord3 a (spaceGrad (φ n) p) - coord3 a (du p)) ^ 2) atTop (𝓝 0))

/-- Weak variational characterization of the first three Dirichlet Laplacian eigenvalues
`0 < lam1 ≤ lam2 ≤ lam3` and first two $L^2$-orthonormal eigenfunctions `u1, u2 ∈ H^1_0(Ω)` on a
bounded open three-dimensional domain `Ω ⊂ ℝ³`, with `u1 ≥ 0` bounded in $L^\infty(\Omega)$. -/
structure DirichletFirst3Spectrum3D (Ω : Set Space3) where
  isOpen_domain : IsOpen Ω
  isBounded_domain : Bornology.IsBounded Ω
  lam1 : ℝ
  lam2 : ℝ
  lam3 : ℝ
  lam1_pos : 0 < lam1
  lam1_le_lam2 : lam1 ≤ lam2
  lam2_le_lam3 : lam2 ≤ lam3
  u1 : Space3 → ℝ
  du1 : Space3 → Space3
  u2 : Space3 → ℝ
  du2 : Space3 → Space3
  memH1_u1 : MemH1Zero3 Ω u1 du1
  memH1_u2 : MemH1Zero3 Ω u2 du2
  u1_nonneg : ∀ p, 0 ≤ u1 p
  u1_upper : ℝ
  u1_upper_nonneg : 0 ≤ u1_upper
  u1_le_upper : ∀ p, u1 p ≤ u1_upper
  norm_sq_u1 : ∫ p : Space3, (u1 p) ^ 2 = 1
  norm_sq_u2 : ∫ p : Space3, (u2 p) ^ 2 = 1
  orth_u1_u2 : ∫ p : Space3, u1 p * u2 p = 0
  weak_eigen_u1 : ∀ (φ : Space3 → ℝ) (dφ : Space3 → Space3),
    MemH1Zero3 Ω φ dφ →
      ∫ p : Space3, euclidDot3 (du1 p) (dφ p) = lam1 * ∫ p : Space3, u1 p * φ p
  weak_eigen_u2 : ∀ (φ : Space3 → ℝ) (dφ : Space3 → Space3),
    MemH1Zero3 Ω φ dφ →
      ∫ p : Space3, euclidDot3 (du2 p) (dφ p) = lam2 * ∫ p : Space3, u2 p * φ p
  rayleigh_lam2 : ∀ (φ : Space3 → ℝ) (dφ : Space3 → Space3),
    MemH1Zero3 Ω φ dφ →
      (∫ p : Space3, φ p * u1 p = 0) →
      lam2 * ∫ p : Space3, (φ p) ^ 2 ≤ ∫ p : Space3, euclidDot3 (dφ p) (dφ p)
  rayleigh_lam3 : ∀ (φ : Space3 → ℝ) (dφ : Space3 → Space3),
    MemH1Zero3 Ω φ dφ →
      (∫ p : Space3, φ p * u1 p = 0) →
      (∫ p : Space3, φ p * u2 p = 0) →
      lam3 * ∫ p : Space3, (φ p) ^ 2 ≤ ∫ p : Space3, euclidDot3 (dφ p) (dφ p)

/-- Weak variational characterization of the first four Dirichlet Laplacian eigenvalues
`0 < lam1 ≤ lam2 ≤ lam3 ≤ lam4` and first three $L^2$-orthonormal eigenfunctions
`u1, u2, u3 ∈ H^1_0(Ω)` on a bounded open three-dimensional domain `Ω ⊂ ℝ³`. -/
structure DirichletFirst4Spectrum3D (Ω : Set Space3) extends DirichletFirst3Spectrum3D Ω where
  lam4 : ℝ
  lam3_le_lam4 : lam3 ≤ lam4
  u3 : Space3 → ℝ
  du3 : Space3 → Space3
  memH1_u3 : MemH1Zero3 Ω u3 du3
  norm_sq_u3 : ∫ p : Space3, (u3 p) ^ 2 = 1
  orth_u1_u3 : ∫ p : Space3, u1 p * u3 p = 0
  orth_u2_u3 : ∫ p : Space3, u2 p * u3 p = 0
  weak_eigen_u3 : ∀ (φ : Space3 → ℝ) (dφ : Space3 → Space3),
    MemH1Zero3 Ω φ dφ →
      ∫ p : Space3, euclidDot3 (du3 p) (dφ p) = lam3 * ∫ p : Space3, u3 p * φ p
  rayleigh_lam4 : ∀ (φ : Space3 → ℝ) (dφ : Space3 → Space3),
    MemH1Zero3 Ω φ dφ →
      (∫ p : Space3, φ p * u1 p = 0) →
      (∫ p : Space3, φ p * u2 p = 0) →
      (∫ p : Space3, φ p * u3 p = 0) →
      lam4 * ∫ p : Space3, (φ p) ^ 2 ≤ ∫ p : Space3, euclidDot3 (dφ p) (dφ p)

end

end TruthMines.ThreeDimDirichletEigenvalueRatios

namespace TruthMines.Results.ThreeDimDirichletEigenvalueRatios

open TruthMines.ThreeDimDirichletEigenvalueRatios

/-- **Theorem 1 (Third-to-First 3D Dirichlet Eigenvalue Ratio Bound)**:
For every bounded open set `Ω ⊂ ℝ³` equipped with a weak first-three Dirichlet spectrum
`S : DirichletFirst3Spectrum3D Ω`, with zero external eigenvalue-ratio hypotheses,
`S.lam3 / S.lam1 < 1283 / 500` (`= 2.566`). -/
def Claim.third_to_first_eigenvalue_ratio_lt_3d : Prop :=
  ∀ {Ω : Set Space3} (S : DirichletFirst3Spectrum3D Ω),
    S.lam3 / S.lam1 < 1283 / 500

/-- **Theorem 2 (Fourth-to-First 3D Dirichlet Eigenvalue Ratio Bound)**:
For every bounded open set `Ω ⊂ ℝ³` equipped with a weak first-four Dirichlet spectrum
`S : DirichletFirst4Spectrum3D Ω`, with zero external eigenvalue-ratio hypotheses,
`S.lam4 / S.lam1 < 323 / 100` (`= 3.23`). -/
def Claim.fourth_to_first_eigenvalue_ratio_lt_3d : Prop :=
  ∀ {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω),
    S.lam4 / S.lam1 < 323 / 100

/-- **Theorem 3 (Three-Term 3D Payne–Pólya–Weinberger Sum Bound)**:
For every bounded open set `Ω ⊂ ℝ³` equipped with a weak first-four Dirichlet spectrum
`S : DirichletFirst4Spectrum3D Ω`, whenever `S.lam2 / S.lam1 ≤ 41 / 20` (`2.05`),
`(S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25` (`= 6.68`). -/
def Claim.ppw_three_term_sum_lt_3d : Prop :=
  ∀ {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω),
    S.lam2 / S.lam1 ≤ 41 / 20 →
    (S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25

/-- **Corollary of Theorem 3 (Three-Term 3D Payne–Pólya–Weinberger Sum Bound under Ashbaugh–Benguria)**:
For every bounded open set `Ω ⊂ ℝ³` equipped with a weak first-four Dirichlet spectrum
`S : DirichletFirst4Spectrum3D Ω` satisfying `S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant3D`,
`(S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25` (`= 6.68`). -/
def Claim.ppw_three_term_sum_lt_of_ashbaugh_benguria_3d : Prop :=
  ∀ {Ω : Set Space3} (S : DirichletFirst4Spectrum3D Ω),
    S.lam2 / S.lam1 ≤ ashbaughBenguriaConstant3D →
    (S.lam2 + S.lam3 + S.lam4) / S.lam1 < 167 / 25

end TruthMines.Results.ThreeDimDirichletEigenvalueRatios
