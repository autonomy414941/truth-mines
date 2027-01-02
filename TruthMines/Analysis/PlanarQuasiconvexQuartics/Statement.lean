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

set_option autoImplicit false

/-!
# Planar Quasiconvex Quartic Energies: Anisotropic Dacorogna–Marcellini and Symmetric Strain Quartics

Public definitions and claim statements unifying two planar Morrey quasiconvexity classifications
on `2 × 2` real matrices `ℝ^{2×2}` and symmetric `2 × 2` strain matrices `ℝ^{2×2}_Sym`:

1. **Divergence/curl-anisotropic Dacorogna–Marcellini quartics on `ℝ^{2×2}`** (`anisoDM`,
   `sharpGammaPlus`, `isotropicQuartic`, `Claim.rankOneConvex_anisoDM_iff`,
   `Claim.quasiconvex_anisoDM_iff`, `Claim.quasiconvex_anisoDM_iff_rankOneConvex`,
   `Claim.quasiconvex_not_polyconvex_at_sharp_boundary`,
   `Claim.not_in_biGL2_isotropic_plus_polyconvex_cone`): sharp Morrey quasiconvexity `↔` rank-one
   convexity equivalence across `|α| ≤ 1`, non-polyconvexity along the upper boundary
   `γ = sharpGammaPlus α` for `|α| < 1`, and separation for `0 < |α| < 1` from finite sums of
   linear matrix pullbacks of rank-one convex `SO(2) × SO(2)`-invariant quartics plus polyconvex
   functions (extending Morrey 1952 and Bruno–Pasqualotto `arXiv:2608.06367v1`).
2. **`O(2)`-invariant homogeneous quartic strain energies on `ℝ^{2×2}_Sym`** (`symStrainQuartic`,
   `symStrainQuarticLift`, `SymStrainSRCRegion`,
   `Claim.symmetricQuasiconvex_iff_symmetricRankOneConvex_of_o2Invariant`,
   `Claim.symmetricRankOneConvex_symStrainQuartic_iff`,
   `Claim.symmetricQuasiconvex_symStrainQuartic_iff`,
   `Claim.symmetricPolyconvex_and_polyconvexAtSym_symStrainQuartic_iff`): planar symmetric Morrey
   equivalence `SQC ↔ SRC` for `O(2)`-invariant homogeneous quartics (settling the `O(2)`-invariant
   homogeneous quartic case of Gammer `arXiv:2611.35338v1`, Section 5.2) together with exact
   closed-form classifications of symmetric polyconvexity (`SPC`, Boussaid–Kreisbeck–Schlömerkemper
   2019) and polyconvexity at symmetric matrices (`PCS`, Gammer `arXiv:2610.35216v1`).
-/

@[expose] public section

open Matrix MeasureTheory Set

namespace TruthMines.Analysis.PlanarQuasiconvexQuartics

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

/-- Predicate identifying symmetric `2 × 2` real matrices `Sᵀ = S` (`ℝ^{2×2}_Sym`). -/
def IsSymMat2 (S : Mat2) : Prop := S.transpose = S

/-- Predicate identifying orthogonal `2 × 2` real matrices `Qᵀ Q = I₂` (`O(2)`). -/
def IsOrthogonalMat2 (Q : Mat2) : Prop := Q.transpose * Q = 1

/-- Symmetric part projection `π_S(X) = (1 / 2) (X + Xᵀ)` from `ℝ^{2×2}` onto `ℝ^{2×2}_Sym`. -/
noncomputable def symPart (X : Mat2) : Mat2 :=
  (1 / 2 : ℝ) • (X + X.transpose)

/-- Linearized-elasticity strain tensor `ε(φ)(x) = (1 / 2) (Dφ(x) + Dφ(x)ᵀ)` of a planar
displacement field `φ : ℝ² → ℝ²`. -/
noncomputable def symGrad (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (x : Fin 2 → ℝ) : Mat2 :=
  symPart (jac φ x)

/-- Symmetrized rank-one matrix `a ⊙ b = (1 / 2) (a ⊗ b + b ⊗ a)`. -/
noncomputable def symRankOne (a b : Fin 2 → ℝ) : Mat2 :=
  symPart (rankOne a b)

/-- Symmetric quasiconvexity (`SQC`) on `ℝ^{2×2}_Sym`, tested against `C¹` displacement fields
`φ : ℝ² → ℝ²` compactly supported in `(0, 1)²` via symmetrized gradients `ε(φ) = symGrad φ`
([Gammer (`arXiv:2610.35216`, Definition 2.2 and Lemma 2.3(iii))](https://arxiv.org/abs/2610.35216)). -/
def SymmetricQuasiconvex (W : Mat2 → ℝ) : Prop :=
  ∀ (S : Mat2), IsSymMat2 S → ∀ (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
    ContDiff ℝ 1 φ → tsupport φ ⊆ unitSquare →
      W S ≤ ∫ x in unitSquare, W (S + symGrad φ x)

/-- Symmetric rank-one convexity (`SRC`) on `ℝ^{2×2}_Sym`: convexity along every symmetrized
rank-one line `t ↦ S + t (a ⊙ b)` through any `S ∈ ℝ^{2×2}_Sym`
([Gammer (`arXiv:2610.35216`, Definition 2.2 and Lemma 2.3(iv))](https://arxiv.org/abs/2610.35216)). -/
def SymmetricRankOneConvex (W : Mat2 → ℝ) : Prop :=
  ∀ (S : Mat2), IsSymMat2 S → ∀ (a b : Fin 2 → ℝ),
    ConvexOn ℝ Set.univ (fun t : ℝ => W (S + t • symRankOne a b))

/-- Symmetric polyconvexity (`SPC`) on `ℝ^{2×2}_Sym`: Ball polyconvexity of the lifted integrand
`X ↦ W(π_S(X))` on `ℝ^{2×2}`
([Boussaid, Kreisbeck, and Schlömerkemper (`arXiv:1806.06434`, Definition 2.1 and
Proposition 2.2)](https://arxiv.org/abs/1806.06434);
[Gammer (`arXiv:2610.35216`, Definition 2.2 and Lemma 2.3(ii))](https://arxiv.org/abs/2610.35216)). -/
def SymmetricPolyconvex (W : Mat2 → ℝ) : Prop :=
  Polyconvex (fun X : Mat2 => W (symPart X))

/-- Polyconvexity at symmetric matrices (`PCS`): existence of a Ball-polyconvex extension
`F : ℝ^{2×2} → ℝ` agreeing with `W` on `ℝ^{2×2}_Sym`
([Gammer (`arXiv:2610.35216`, Section 2, after Lemma 2.3)](https://arxiv.org/abs/2610.35216)). -/
def PolyconvexAtSym (W : Mat2 → ℝ) : Prop :=
  ∃ F : Mat2 → ℝ, Polyconvex F ∧ ∀ S : Mat2, IsSymMat2 S → F S = W S

/-- Coordinate-free class of `O(2)`-conjugation-invariant homogeneous degree-4 polynomials on
`ℝ^{2×2}_Sym` (spanned on `Sᵀ = S` by the 15 degree-4 monomials in `(S₀₀, S₁₁, S₀₁)` and invariant
under `S ↦ Qᵀ S Q` for all `Q ∈ O(2)`). -/
def IsO2InvariantSymQuarticPoly (W : Mat2 → ℝ) : Prop :=
  (∃ coeff : Fin 5 → Fin 5 → ℝ, ∀ S : Mat2, IsSymMat2 S →
    W S = ∑ i : Fin 5, ∑ j : Fin 5,
      if i.1 + j.1 ≤ 4 then
        coeff i j * (S 0 0) ^ i.1 * (S 1 1) ^ j.1 * (S 0 1) ^ (4 - (i.1 + j.1))
      else 0) ∧
  (∀ Q S : Mat2, IsOrthogonalMat2 Q → IsSymMat2 S → W (Q.transpose * S * Q) = W S)

/-- The three-parameter `O(2)`-invariant homogeneous quartic strain energy on `ℝ^{2×2}_Sym`:
`W_{a, b, c}(S) = a (Tr S)⁴ + b (Tr S)² det S + c (det S)²`. -/
noncomputable def symStrainQuartic (a b c : ℝ) (S : Mat2) : ℝ :=
  a * S.trace ^ 4 + b * S.trace ^ 2 * S.det + c * S.det ^ 2

/-- Full-gradient lift `widetilde{W}_{a, b, c}(X) = W_{a, b, c}(π_S(X))` to `ℝ^{2×2}`. -/
noncomputable def symStrainQuarticLift (a b c : ℝ) (X : Mat2) : ℝ :=
  symStrainQuartic a b c (symPart X)

/-- Closed-form semi-algebraic domain characterizing `SymmetricRankOneConvex` and
`SymmetricQuasiconvex` for `symStrainQuartic a b c` across all `(a, b, c) ∈ ℝ³`. -/
def SymStrainSRCRegion (a b c : ℝ) : Prop :=
  0 ≤ a ∧ b ≤ 0 ∧ 0 ≤ c ∧ 2 * b + c ≤ 0 ∧ 3 * b ^ 2 ≤ 8 * a * (c - b) ∧
    (b + 2 * c ≤ 0 → b ^ 2 - 8 * b * c - 2 * c ^ 2 ≤ 36 * a * c)

/-- Sharp algebraic characterization of rank-one convexity for `anisoDM α γ` across `|α| ≤ 1` and
`γ ∈ ℝ`. -/
def Claim.rankOneConvex_anisoDM_iff : Prop :=
  ∀ {α : ℝ}, |α| ≤ 1 → ∀ γ : ℝ,
    (RankOneConvex (anisoDM α γ) ↔ 3 * γ ^ 2 + 2 * |α| * γ + 4 * |α| - 4 ≤ 0)

/-- Sharp algebraic characterization of Morrey quasiconvexity for `anisoDM α γ` across `|α| ≤ 1`
and `γ ∈ ℝ`. -/
def Claim.quasiconvex_anisoDM_iff : Prop :=
  ∀ {α : ℝ}, |α| ≤ 1 → ∀ γ : ℝ,
    (Quasiconvex (anisoDM α γ) ↔ 3 * γ ^ 2 + 2 * |α| * γ + 4 * |α| - 4 ≤ 0)

/-- Morrey quasiconvexity `↔` rank-one convexity equivalence for `anisoDM α γ` across `|α| ≤ 1` and
`γ ∈ ℝ`. -/
def Claim.quasiconvex_anisoDM_iff_rankOneConvex : Prop :=
  ∀ {α : ℝ}, |α| ≤ 1 → ∀ γ : ℝ,
    (Quasiconvex (anisoDM α γ) ↔ RankOneConvex (anisoDM α γ))

/-- For every `|α| < 1`, at the upper boundary `γ = sharpGammaPlus α`, `anisoDM α γ` is Morrey
quasiconvex and rank-one convex but not polyconvex. -/
def Claim.quasiconvex_not_polyconvex_at_sharp_boundary : Prop :=
  ∀ {α : ℝ}, |α| < 1 →
    Quasiconvex (anisoDM α (sharpGammaPlus α)) ∧
      RankOneConvex (anisoDM α (sharpGammaPlus α)) ∧
      ¬ Polyconvex (anisoDM α (sharpGammaPlus α))

/-- For every `|α| < 1` with `α ≠ 0`, the upper-boundary energy `anisoDM α (sharpGammaPlus α)` is
not equal to any finite sum of linear matrix pullbacks `X ↦ L_k X R_k` (`L_k, R_k ∈ ℝ^{2×2}`) of
rank-one convex `SO(2) × SO(2)`-invariant homogeneous quartics plus a polyconvex function
`g : ℝ^{2×2} → ℝ`. -/
def Claim.not_in_biGL2_isotropic_plus_polyconvex_cone : Prop :=
  ∀ {α : ℝ}, |α| < 1 → α ≠ 0 →
    ¬ ∃ (m : ℕ) (c₁ c₂ c₃ : Fin m → ℝ) (L R : Fin m → Mat2) (g : Mat2 → ℝ),
      (∀ k : Fin m, RankOneConvex (isotropicQuartic (c₁ k) (c₂ k) (c₃ k))) ∧
      Polyconvex g ∧
      ∀ X : Mat2, anisoDM α (sharpGammaPlus α) X =
        (∑ k : Fin m, isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * X * R k)) + g X

/-- Coordinate-free planar symmetric Morrey theorem for `O(2)`-invariant homogeneous quartics:
every `O(2)`-conjugation-invariant homogeneous degree-4 polynomial on `ℝ^{2×2}_Sym` is
symmetrically quasiconvex if and only if it is symmetrically rank-one convex. -/
def Claim.symmetricQuasiconvex_iff_symmetricRankOneConvex_of_o2Invariant : Prop :=
  ∀ W : Mat2 → ℝ, IsO2InvariantSymQuarticPoly W →
    (SymmetricQuasiconvex W ↔ SymmetricRankOneConvex W)

/-- Sharp closed-form characterization of symmetric rank-one convexity for `symStrainQuartic a b c`
across all `a, b, c ∈ ℝ`. -/
def Claim.symmetricRankOneConvex_symStrainQuartic_iff : Prop :=
  ∀ a b c : ℝ,
    SymmetricRankOneConvex (symStrainQuartic a b c) ↔ SymStrainSRCRegion a b c

/-- Sharp closed-form characterization of symmetric quasiconvexity (and lifted Morrey
quasiconvexity on `ℝ^{2×2}`) for `symStrainQuartic a b c` across all `a, b, c ∈ ℝ`. -/
def Claim.symmetricQuasiconvex_symStrainQuartic_iff : Prop :=
  ∀ a b c : ℝ,
    (SymmetricQuasiconvex (symStrainQuartic a b c) ↔ SymStrainSRCRegion a b c) ∧
    (Quasiconvex (symStrainQuarticLift a b c) ↔ SymStrainSRCRegion a b c)

/-- Sharp closed-form characterization of symmetric polyconvexity (`SPC`) across all `a, b, c ∈ ℝ`
and of polyconvexity at symmetric matrices (`PCS`) within `SQC`, showing that the relatively open
subcone `SymStrainSRCRegion a b c ∧ 16 a + 4 b + c < 0` (with nonempty interior in `ℝ³`, e.g.
`(a, b, c) = (3, -20, 30)` on the extreme boundary or `(31, -200, 300)` in the strict interior)
consists entirely of explicit `O(2)`-invariant homogeneous quartic polynomials in `SQC \ PCS`
(sharpening the `n = 2` case of
[Gammer (`arXiv:2610.35216`, Theorem 1.1)](https://arxiv.org/abs/2610.35216)). -/
def Claim.symmetricPolyconvex_and_polyconvexAtSym_symStrainQuartic_iff : Prop :=
  ∀ a b c : ℝ,
    (SymmetricPolyconvex (symStrainQuartic a b c) ↔
      SymStrainSRCRegion a b c ∧ 0 ≤ 16 * a + 4 * b + c) ∧
    (SymmetricQuasiconvex (symStrainQuartic a b c) →
      (PolyconvexAtSym (symStrainQuartic a b c) ↔ 0 ≤ 16 * a + 4 * b + c))

end TruthMines.Analysis.PlanarQuasiconvexQuartics
