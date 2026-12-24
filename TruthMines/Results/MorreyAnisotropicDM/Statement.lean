module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Problem Statements: Morrey Quasiconvexity Equivalence and Cone Separation for Divergence/Curl-Anisotropic Dacorogna–Marcellini Energies on `ℝ^{2×2}`

This module specifies the mathematical definitions and zero-parameter `Claim.* : Prop` targets for
the two-parameter physical-`O(2)`-invariant, divergence/curl-anisotropic Dacorogna–Marcellini
quartic family on `ℝ^{2×2}`:
`anisoDM α γ X = (1 / 4) Q_α(X) (Q_α(X) - 4 γ det X)`,
where `Q_α(X) = (1 + α) (X₀₀ + X₁₁)² + (1 - α) (X₁₀ - X₀₁)² + (X₀₀ - X₁₁)² + (X₀₁ + X₁₀)²`.

At `α = 0`, `anisoDM 0 γ` reduces to the classical `SO(2) × SO(2)`-invariant Dacorogna–Marcellini
energy `‖X‖_F² (‖X‖_F² - 2 γ det X)` resolved in [Bruno and Pasqualotto (`arXiv:2608.06367`,
Theorem 1)](https://arxiv.org/abs/2608.06367). For `α ≠ 0`, `anisoDM α γ` breaks independent
left/right `SO(2) × SO(2)` rotation invariance while remaining invariant under simultaneous planar
`O(2)` frame conjugation `X ↦ Q X Qᵀ`.
-/

@[expose] public section

open Matrix MeasureTheory Set

namespace TruthMines.Results.MorreyAnisotropicDM

/-- Real `2 × 2` matrices `ℝ^{2×2}`. -/
abbrev Mat2 : Type := Matrix (Fin 2) (Fin 2) ℝ

/-- The open unit square `(0, 1)² ⊆ ℝ²`. -/
def unitSquare : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ => Set.Ioo (0 : ℝ) 1

/-- Spatial Jacobian matrix `(∂ⱼ φᵢ(x))` of a planar map `φ : ℝ² → ℝ²`. -/
noncomputable def jac (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : Mat2 :=
  Matrix.of fun i j => fderiv ℝ φ x (Pi.single j 1) i

/-- Rank-one matrix `a ⊗ b` with `(i, j)`-entry `a i * b j`. -/
def rankOne (a b : Fin 2 → ℝ) : Mat2 :=
  Matrix.of fun i j => a i * b j

/-- Morrey quasiconvexity on `ℝ^{2×2}`, tested against `C¹` maps `φ : ℝ² → ℝ²` whose topological
support lies in `(0, 1)²`. -/
def Quasiconvex (f : Mat2 → ℝ) : Prop :=
  ∀ (A : Mat2) (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
    ContDiff ℝ 1 φ → tsupport φ ⊆ unitSquare →
      f A ≤ ∫ x in unitSquare, f (A + jac φ x)

/-- Rank-one convexity on `ℝ^{2×2}`: convexity along every rank-one line `t ↦ A + t (a ⊗ b)`. -/
def RankOneConvex (f : Mat2 → ℝ) : Prop :=
  ∀ (A : Mat2) (a b : Fin 2 → ℝ),
    ConvexOn ℝ Set.univ (fun t : ℝ => f (A + t • rankOne a b))

/-- Ball polyconvexity on `ℝ^{2×2}`: representation as a convex function of `(X, det X)` on
`ℝ^{2×2} × ℝ`. -/
def Polyconvex (f : Mat2 → ℝ) : Prop :=
  ∃ g : Mat2 × ℝ → ℝ, ConvexOn ℝ Set.univ g ∧ ∀ X : Mat2, f X = g (X, X.det)

/-- Planar divergence coordinate `d(X) = Tr X = X₀₀ + X₁₁`. -/
def divTrace (X : Mat2) : ℝ := X 0 0 + X 1 1

/-- Planar curl coordinate `ω(X) = X₁₀ - X₀₁`. -/
def curlSkew (X : Mat2) : ℝ := X 1 0 - X 0 1

/-- Traceless symmetric shear squared norm `|ζ(X)|² = (X₀₀ - X₁₁)² + (X₀₁ + X₁₀)²`. -/
def shearNormSq (X : Mat2) : ℝ := (X 0 0 - X 1 1) ^ 2 + (X 0 1 + X 1 0) ^ 2

/-- Squared Frobenius norm `‖X‖_F² = ∑_{i, j} X_{i j}²`. -/
def frobNormSq (X : Mat2) : ℝ := X 0 0 ^ 2 + X 0 1 ^ 2 + X 1 0 ^ 2 + X 1 1 ^ 2

/-- Physical-`O(2)`-invariant divergence/curl-anisotropic quadratic form
`Q_α(X) = (1 + α) d(X)² + (1 - α) ω(X)² + |ζ(X)|²`. -/
def anisoQuad (α : ℝ) (X : Mat2) : ℝ :=
  (1 + α) * divTrace X ^ 2 + (1 - α) * curlSkew X ^ 2 + shearNormSq X

/-- The two-parameter divergence/curl-anisotropic Dacorogna–Marcellini quartic energy on `ℝ^{2×2}`:
`P_{α, γ}(X) = (1 / 4) Q_α(X) (Q_α(X) - 4 γ det X)`. -/
noncomputable def anisoDM (α γ : ℝ) (X : Mat2) : ℝ :=
  (1 / 4 : ℝ) * anisoQuad α X * (anisoQuad α X - 4 * γ * X.det)

/-- Upper rank-one convexity and quasiconvexity boundary value
`γ_RC⁺(α) = (-|α| + √(α² - 12 |α| + 12)) / 3` for `|α| ≤ 1`. -/
noncomputable def sharpGammaPlus (α : ℝ) : ℝ :=
  (-|α| + Real.sqrt (α ^ 2 - 12 * |α| + 12)) / 3

/-- The three-coefficient homogeneous quartic `c₁ ‖X‖_F⁴ + c₂ ‖X‖_F² det X + c₃ (det X)²`
representing `SO(2) × SO(2)`-invariant homogeneous quartics on `ℝ^{2×2}` (see
[Bruno and Pasqualotto (`arXiv:2608.06367`, Theorem 2 and Appendix A)](https://arxiv.org/abs/2608.06367)). -/
noncomputable def isotropicQuartic (c₁ c₂ c₃ : ℝ) (X : Mat2) : ℝ :=
  c₁ * frobNormSq X ^ 2 + c₂ * frobNormSq X * X.det + c₃ * X.det ^ 2

namespace Claim

/-- Sharp algebraic characterization of rank-one convexity for `anisoDM α γ` across `|α| ≤ 1` and
`γ ∈ ℝ`. -/
def rankOneConvex_anisoDM_iff : Prop :=
  ∀ {α : ℝ}, |α| ≤ 1 → ∀ γ : ℝ,
    (RankOneConvex (anisoDM α γ) ↔ 3 * γ ^ 2 + 2 * |α| * γ + 4 * |α| - 4 ≤ 0)

/-- Sharp algebraic characterization of Morrey quasiconvexity for `anisoDM α γ` across `|α| ≤ 1`
and `γ ∈ ℝ`. -/
def quasiconvex_anisoDM_iff : Prop :=
  ∀ {α : ℝ}, |α| ≤ 1 → ∀ γ : ℝ,
    (Quasiconvex (anisoDM α γ) ↔ 3 * γ ^ 2 + 2 * |α| * γ + 4 * |α| - 4 ≤ 0)

/-- Morrey quasiconvexity `↔` rank-one convexity equivalence for `anisoDM α γ` across `|α| ≤ 1` and
`γ ∈ ℝ`. -/
def quasiconvex_anisoDM_iff_rankOneConvex : Prop :=
  ∀ {α : ℝ}, |α| ≤ 1 → ∀ γ : ℝ,
    (Quasiconvex (anisoDM α γ) ↔ RankOneConvex (anisoDM α γ))

/-- For every `|α| < 1`, at the upper boundary `γ = sharpGammaPlus α`, `anisoDM α γ` is Morrey
quasiconvex and rank-one convex but not polyconvex. -/
def quasiconvex_not_polyconvex_at_sharp_boundary : Prop :=
  ∀ {α : ℝ}, |α| < 1 →
    Quasiconvex (anisoDM α (sharpGammaPlus α)) ∧
      RankOneConvex (anisoDM α (sharpGammaPlus α)) ∧
      ¬ Polyconvex (anisoDM α (sharpGammaPlus α))

/-- For every `|α| < 1` with `α ≠ 0`, the upper-boundary energy `anisoDM α (sharpGammaPlus α)` is
not equal to any finite sum of linear matrix pullbacks `X ↦ L_k X R_k` (`L_k, R_k ∈ ℝ^{2×2}`) of
rank-one convex `SO(2) × SO(2)`-invariant homogeneous quartics plus a polyconvex function
`g : ℝ^{2×2} → ℝ`. -/
def not_in_biGL2_isotropic_plus_polyconvex_cone : Prop :=
  ∀ {α : ℝ}, |α| < 1 → α ≠ 0 →
    ¬ ∃ (m : ℕ) (c₁ c₂ c₃ : Fin m → ℝ) (L R : Fin m → Mat2) (g : Mat2 → ℝ),
      (∀ k : Fin m, RankOneConvex (isotropicQuartic (c₁ k) (c₂ k) (c₃ k))) ∧
      Polyconvex g ∧
      ∀ X : Mat2, anisoDM α (sharpGammaPlus α) X =
        (∑ k : Fin m, isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * X * R k)) + g X

end Claim

end TruthMines.Results.MorreyAnisotropicDM
