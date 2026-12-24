module

public import TruthMines.Results.MorreyAnisotropicDM.Statement

/-!
# Problem Statements: The Planar Symmetric Morrey Problem and Four-Cone Classification for `O(2)`-Invariant Quartic Strain Energies on `ℝ^{2×2}_Sym`

This module formulates the planar symmetric (linearized-elasticity) Morrey problem and the complete
semi-convexity hierarchy (`SPC`, `Polyconvex ∘ π_S`, `PCS`, `SQC`, `SRC`) for `O(2)`-invariant
homogeneous quartic strain energies on `2 × 2` real symmetric matrices `ℝ^{2×2}_Sym`.

In three dimensions (`ℝ^{3×3}_Sym`), symmetric rank-one convexity fails to imply symmetric
quasiconvexity already for `O(3)`-invariant homogeneous quartic polynomials; see
[Conti, Dolzmann, and Dondl (`arXiv:2610.31886`)](https://arxiv.org/abs/2610.31886) and
[Gammer (`arXiv:2610.35216`, Theorem 1.4 and Lemma 5.1)](https://arxiv.org/abs/2610.35216).
Moreover, [Gammer (`arXiv:2610.35216`, Theorem 1.1)](https://arxiv.org/abs/2610.35216) separated
symmetric quasiconvexity (`SQC`) from polyconvexity at symmetric matrices (`PCS`) in dimensions
`n ≥ 2` only via an implicit non-polynomial relaxation envelope `(dist²(·, K))^{sqc}`.

Here we establish the positive two-dimensional symmetric Morrey equivalence `SQC ↔ SRC` across all
`O(2)`-invariant homogeneous quartic polynomials on `ℝ^{2×2}_Sym`, give exact polynomial criteria
for `SRC`, `SQC`, `SPC` ([Boussaid, Kreisbeck, and Schlömerkemper (`arXiv:1806.06434`,
Theorem 1.1)](https://arxiv.org/abs/1806.06434)), `Polyconvex ∘ symPart`, and `PCS`, exhibit an
open three-dimensional cone of explicit `O(2)`-invariant homogeneous quartic polynomials in
`SQC \ PCS`, and prove exact cone separation of every non-polyconvex `SQC` strain energy from all
linear pullbacks `X ↦ L_k X R_k` of rank-one convex `anisoDM` energies plus polyconvex functions.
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
([Gammer (`arXiv:2610.35216`, Definition 2.1(ii))](https://arxiv.org/abs/2610.35216)). -/
def SymmetricQuasiconvex (W : Mat2 → ℝ) : Prop :=
  ∀ (S : Mat2), IsSymMat2 S → ∀ (φ : (Fin 2 → ℝ) → (Fin 2 → ℝ)),
    ContDiff ℝ 1 φ → tsupport φ ⊆ unitSquare →
      W S ≤ ∫ x in unitSquare, W (S + symGrad φ x)

/-- Symmetric rank-one convexity (`SRC`) on `ℝ^{2×2}_Sym`: convexity along every symmetrized
rank-one line `t ↦ S + t (a ⊙ b)` through any `S ∈ ℝ^{2×2}_Sym`
([Gammer (`arXiv:2610.35216`, Definition 2.1(iii))](https://arxiv.org/abs/2610.35216)). -/
def SymmetricRankOneConvex (W : Mat2 → ℝ) : Prop :=
  ∀ (S : Mat2), IsSymMat2 S → ∀ (a b : Fin 2 → ℝ),
    ConvexOn ℝ Set.univ (fun t : ℝ => W (S + t • symRankOne a b))

/-- Symmetric polyconvexity (`SPC`) on `ℝ^{2×2}_Sym`, characterized in dimension `2` by ordinary
convexity on `ℝ^{2×2}_Sym` ([Boussaid, Kreisbeck, and Schlömerkemper (`arXiv:1806.06434`,
Theorem 1.1)](https://arxiv.org/abs/1806.06434); [Gammer (`arXiv:2610.35216`,
Definition 2.1(i))](https://arxiv.org/abs/2610.35216)). -/
def SymmetricPolyconvex (W : Mat2 → ℝ) : Prop :=
  ConvexOn ℝ {S : Mat2 | IsSymMat2 S} W

/-- Polyconvexity at symmetric matrices (`PCS`): existence of a Ball-polyconvex extension
`F : ℝ^{2×2} → ℝ` agreeing with `W` on `ℝ^{2×2}_Sym`
([Gammer (`arXiv:2610.35216`, Definition 2.1(iv))](https://arxiv.org/abs/2610.35216)). -/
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

/-- Closed-form semi-algebraic domain characterizing `SymmetricPolyconvex` (`ConvexOn` on
`ℝ^{2×2}_Sym`) for `symStrainQuartic a b c` across all `(a, b, c) ∈ ℝ³`. -/
def SymStrainSPCRegion (a b c : ℝ) : Prop :=
  0 ≤ a ∧ b ≤ 0 ∧ 0 ≤ c ∧ b + 2 * c ≤ 0 ∧ b ^ 2 - 8 * b * c - 2 * c ^ 2 ≤ 36 * a * c

namespace Claim

/-- Coordinate-free planar symmetric Morrey theorem for `O(2)`-invariant homogeneous quartics:
every `O(2)`-invariant homogeneous degree-4 polynomial on `ℝ^{2×2}_Sym` is symmetrically
quasiconvex if and only if it is symmetrically rank-one convex. -/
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

/-- Sharp closed-form characterization of symmetric polyconvexity (`SPC`) for
`symStrainQuartic a b c` across all `a, b, c ∈ ℝ`. -/
def symmetricPolyconvex_symStrainQuartic_iff : Prop :=
  ∀ a b c : ℝ,
    SymmetricPolyconvex (symStrainQuartic a b c) ↔ SymStrainSPCRegion a b c

/-- Sharp closed-form characterization of Ball polyconvexity of `symStrainQuarticLift a b c` and of
polyconvexity at symmetric matrices (`PCS`) within `SQC`, showing that the open cone
`SymStrainSRCRegion a b c ∧ 16 a + 4 b + c < 0` consists entirely of explicit `O(2)`-invariant
homogeneous quartic polynomials in `SQC \ PCS` (strengthening
[Gammer (`arXiv:2610.35216`, Theorem 1.1)](https://arxiv.org/abs/2610.35216)). -/
def polyconvex_symStrainQuartic_iff : Prop :=
  ∀ a b c : ℝ,
    (Polyconvex (symStrainQuarticLift a b c) ↔
      SymStrainSRCRegion a b c ∧ 0 ≤ 16 * a + 4 * b + c) ∧
    (SymmetricQuasiconvex (symStrainQuartic a b c) →
      (PolyconvexAtSym (symStrainQuartic a b c) ↔ 0 ≤ 16 * a + 4 * b + c))

/-- Exact cone-membership and cone-separation criterion against the cone generated by arbitrary
linear matrix pullbacks `X ↦ L_k X R_k` (`L_k, R_k ∈ ℝ^{2×2}`) of rank-one convex `anisoDM`
quartics (`|α_k| ≤ 1`, including all `SO(2) × SO(2)`-invariant quartics at `α_k = 0`) plus
arbitrary Ball-polyconvex functions on `ℝ^{2×2}`: a lifted strain quartic lies in this cone if and
only if it is already Ball-polyconvex, so every non-polyconvex `SQC` strain quartic
(`SymStrainSRCRegion a b c ∧ 16 a + 4 b + c < 0`) lies strictly outside this cone. -/
def in_biGL2_anisoDM_plus_polyconvex_cone_iff : Prop :=
  ∀ a b c : ℝ,
    (∃ (m : ℕ) (α γ : Fin m → ℝ) (L R : Fin m → Mat2) (g : Mat2 → ℝ),
      (∀ k : Fin m, |α k| ≤ 1 ∧ RankOneConvex (anisoDM (α k) (γ k))) ∧
      Polyconvex g ∧
      ∀ X : Mat2, symStrainQuarticLift a b c X =
        (∑ k : Fin m, anisoDM (α k) (γ k) (L k * X * R k)) + g X) ↔
    (SymStrainSRCRegion a b c ∧ 0 ≤ 16 * a + 4 * b + c)

end Claim

end TruthMines.Results.MorreySymmetricStrainQuartic
