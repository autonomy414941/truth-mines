module

public import TruthMines.Results.MorreyAnisotropicDM.Statement

/-!
# Problem Statements: Symmetric Morrey Equivalence and `SQC \ PCS` Classification for `O(2)`-Invariant Homogeneous Quartic Strain Energies on `ℝ^{2×2}_Sym`

This module formulates and resolves the planar symmetric (linearized-elasticity) Morrey equivalence
`SQC ↔ SRC` together with the exact symmetric-polyconvexity (`SPC`) classification across all
`O(2)`-invariant homogeneous quartic polynomials on `2 × 2` real symmetric matrices `ℝ^{2×2}_Sym`
and the exact polyconvexity-at-symmetric-matrices (`PCS`) classification within `SQC` (addressing
the `O(2)`-invariant homogeneous quartic case of the general two-dimensional symmetric problem noted
in [Gammer (`arXiv:2611.35338`, Section 5.2)](https://arxiv.org/abs/2611.35338)).

In three dimensions (`ℝ^{3×3}_Sym`), symmetric rank-one convexity fails to imply symmetric
quasiconvexity: [Conti, Dolzmann, and Dondl (`arXiv:2610.31886`, Theorem 2.1)](https://arxiv.org/abs/2610.31886)
construct an explicit inhomogeneous quartic polynomial on `ℝ^{3×3}_Sym` that is `SRC` yet not `SQC`,
and [Gammer (`arXiv:2610.35216`, Theorem 1.4)](https://arxiv.org/abs/2610.35216) constructs a
smooth `C^∞` `SRC` function on `ℝ^{3×3}_Sym` with globally bounded Hessian that is not `SQC` from a
quartic seed on a three-dimensional subspace (`Lemma 5.1`; compare also
[Agazzi, Bruno, Guerra, and Pasqualotto (`arXiv:2608.12298`)](https://arxiv.org/abs/2608.12298)
for scalar-potential Hessian fields on `ℝ^{3×3}_Sym`). Moreover,
[Gammer (`arXiv:2610.35216`, Theorem 1.1)](https://arxiv.org/abs/2610.35216) separated symmetric
quasiconvexity (`SQC`) from polyconvexity at symmetric matrices (`PCS`) in dimensions `n ≥ 2` via
the implicit symmetric quasiconvex envelope of the squared distance to a three-point set.

Here we establish:
1. Coordinate-free equivalence `SymmetricQuasiconvex W ↔ SymmetricRankOneConvex W` for every
   `O(2)`-conjugation-invariant homogeneous degree-4 polynomial `W` on `ℝ^{2×2}_Sym`, together with
   its exact semi-algebraic characterization `SymStrainSRCRegion a b c` for
   `W_{a, b, c}(S) = a (Tr S)⁴ + b (Tr S)² det S + c (det S)²` across all `(a, b, c) ∈ ℝ³`;
2. Exact semi-algebraic characterizations of symmetric polyconvexity (`SPC`, defined via Ball
   polyconvexity of `W ∘ symPart` following [Boussaid, Kreisbeck, and Schlömerkemper
   (`arXiv:1806.06434`, Definition 2.1 and Proposition 2.2)](https://arxiv.org/abs/1806.06434) and
   [Gammer (`arXiv:2610.35216`, Definition 2.2 and Lemma 2.3(ii))](https://arxiv.org/abs/2610.35216))
   across all `(a, b, c) ∈ ℝ³` and of `PCS` within `SQC`, exhibiting the relatively open subcone
   `SymStrainSRCRegion a b c ∧ 16 a + 4 b + c < 0` (with nonempty interior in `ℝ³`) of explicit
   `O(2)`-invariant homogeneous quartic polynomials in `SQC \ PCS`.
-/

@[expose] public section

open Matrix MeasureTheory Set
open TruthMines.Results.MorreyAnisotropicDM

namespace TruthMines.Results.MorreySymmetricStrainQuartic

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

namespace Claim

/-- Coordinate-free planar symmetric Morrey theorem for `O(2)`-invariant homogeneous quartics:
every `O(2)`-conjugation-invariant homogeneous degree-4 polynomial on `ℝ^{2×2}_Sym` is
symmetrically quasiconvex if and only if it is symmetrically rank-one convex. -/
def symmetricQuasiconvex_iff_symmetricRankOneConvex_of_o2Invariant : Prop :=
  ∀ W : Mat2 → ℝ, IsO2InvariantSymQuarticPoly W →
    (SymmetricQuasiconvex W ↔ SymmetricRankOneConvex W)

/-- Sharp closed-form characterization of symmetric rank-one convexity for `symStrainQuartic a b c`
across all `a, b, c ∈ ℝ`. -/
def symmetricRankOneConvex_symStrainQuartic_iff : Prop :=
  ∀ a b c : ℝ,
    SymmetricRankOneConvex (symStrainQuartic a b c) ↔ SymStrainSRCRegion a b c

/-- Sharp closed-form characterization of symmetric quasiconvexity (and lifted Morrey
quasiconvexity on `ℝ^{2×2}`) for `symStrainQuartic a b c` across all `a, b, c ∈ ℝ`. -/
def symmetricQuasiconvex_symStrainQuartic_iff : Prop :=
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
def symmetricPolyconvex_and_polyconvexAtSym_symStrainQuartic_iff : Prop :=
  ∀ a b c : ℝ,
    (SymmetricPolyconvex (symStrainQuartic a b c) ↔
      SymStrainSRCRegion a b c ∧ 0 ≤ 16 * a + 4 * b + c) ∧
    (SymmetricQuasiconvex (symStrainQuartic a b c) →
      (PolyconvexAtSym (symStrainQuartic a b c) ↔ 0 ≤ 16 * a + 4 * b + c))

end Claim

end TruthMines.Results.MorreySymmetricStrainQuartic
