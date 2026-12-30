module

public import TruthMines.Core.Algebra.Polynomial.PlanarJacobian.LaurentDefinitions
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Coeff
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Tactic.FinCases

/-!
# Statements for the Planar Jacobian Conjecture at Degree Pair `(72, 108)`

Uses the shared bivariate polynomial and polynomial-Laurent Jacobian
infrastructure from Core. Specifies the reduced Newton polygons of GGHV
Proposition 4.3 and the four settled headline claims:

* `Claim.laurentJosephAndCentralTheoremUnconditional`
* `Claim.esquinaThreeDirectionUnconditional`
* `Claim.prop43PolynomialLaurentReductionAndPreInversionAbExclusion`
* `Claim.planarJacobianDegree72And108TwoCornerCaseOneExclusion`
-/

@[expose] public section

set_option autoImplicit false

open TruthMines.Core.Algebra.PlanarJacobian

namespace TruthMines.JacobianConjecture

open MvPolynomial


/-- Lattice points of `conv{(0, 0), (1, 0), (8, 14), (8, 16), (0, 8)}` (Case 1 polygon `N(P)`,
61 lattice points). -/
def inCaseOnePolygonP (i j : ℕ) : Prop :=
  i ≤ 8 ∧ j ≤ i + 8 ∧ 2 * i ≤ j + 2

/-- Lattice points of `conv{(0, 0), (2, 1), (12, 21), (12, 24), (0, 12)}` (Case 1 polygon `N(Q)`,
125 lattice points). -/
def inCaseOnePolygonQ (i j : ℕ) : Prop :=
  i ≤ 12 ∧ j ≤ i + 12 ∧ 2 * i ≤ j + 3 ∧ i ≤ 2 * j

section LemaJosephDef

variable {K : Type*} [Field K]

/-- Recursive commutator sequence `G_0 := G`, `G_{i+1} := [G_i, P]`. -/
noncomputable def iteratedCommutator (P : LaurentPolyY K) : ℕ → LaurentPolyY K → LaurentPolyY K
  | 0, G => G
  | n + 1, G => LaurentPolyY.laurentBracket (iteratedCommutator P n G) P

end LemaJosephDef

/-- Primitive outward direction `dir(u, v) = (-v / gcd(u, v), u / gcd(u, v))` (`[GGV1]`, §1). -/
def primDir (v : ℤ × ℤ) : ℤ × ℤ :=
  (-v.2 / (Int.gcd v.1 v.2 : ℤ), v.1 / (Int.gcd v.1 v.2 : ℤ))

/-- Support containment of a Laurent polynomial `P : LaurentPolyY K` in `S : ℤ → ℕ → Prop`. -/
def LaurentSupportedIn {K : Type*} [Field K] (S : ℤ → ℕ → Prop) (P : LaurentPolyY K) : Prop :=
  ∀ p ∈ P.coeff.support, S p.1 p.2

/-- Exact lattice convex hull `conv{(-1, 0), (0, 0), (48, 14), (56, 16)}` of `N(P₁)` in `ℤ × ℕ`
for GGHV Proposition 4.3 Cases (a) and (b) prior to `Φ_4(x, y) = (x^{-1}, x^4 y)`. -/
def inPreInversionAbP (i : ℤ) (j : ℕ) : Prop :=
  4 * (j : ℤ) - i ≤ 8 ∧ 2 * i ≤ 7 * (j : ℤ) ∧ 7 * (j : ℤ) - 2 * i ≤ 2

/-- Exact lattice convex hull `conv{(0, 0), (2, 1), (72, 21), (84, 24)}` of `N(Q₁)` in `ℤ × ℕ`
for GGHV Proposition 4.3 Cases (a) and (b) prior to `Φ_4(x, y) = (x^{-1}, x^4 y)`. -/
def inPreInversionAbQ (i : ℤ) (j : ℕ) : Prop :=
  4 * (j : ℤ) - i ≤ 12 ∧ 2 * i ≤ 7 * (j : ℤ) ∧ 7 * (j : ℤ) - 2 * i ≤ 3 ∧ 2 * (j : ℤ) ≤ i

end TruthMines.JacobianConjecture

namespace TruthMines.Results.JacobianConjecture

open TruthMines.JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

/-- **Unconditional Homogeneous Joseph (1975) Lemma 2.2 and `[GGV1]` Theorem 2.6 (`central`)**
(`arXiv:1401.1784`, Lemma 2.3 and Theorem 2.6; Joseph, *Amer. J. Math.* 97 (1975), Lemma 2.2;
discharging the open Wave 34–35 targets `Central26` and `JosephData` of McCrary,
`doi:10.5281/zenodo.24646113`):
over every characteristic-zero field `K` and every primitive `(ρ, σ) ∈ ℤ²` with `gcd(ρ, σ) = 1`
and `0 < ρ + σ`:
1. every Laurent Keller pair `[P, Q] = C c` (`c ≠ 0`) in `L^{(1)} = K[x^{±1}, y]` with
   `0 < v_{ρ,σ}(P)` admits `G₀ ∈ K[P, Q] \ {0}` and a nonzero `(ρ, σ)`-homogeneous `F ∈ L^{(1)}` of
   weight `ρ + σ` satisfying `[F, ℓ(P)] = ℓ(P)`, `[ℓ(G₀), ℓ(P)] * F = ℓ(G₀) * ℓ(P)`, polynomial
   preservation `F ∈ K[x, y]` whenever `P, Q ∈ K[x, y]`, endpoint alignment dichotomy (2)–(3),
   non-diagonal endpoints `st(P) ≁ (1, 1) ≁ en(P)` (4), and higher-commutator vanishing (5);
2. the positivity hypothesis `0 < v_{ρ,σ}(B)` in Homogeneous Joseph Lemma 2.2 is sharp (fails at
   `(ρ, σ) = (1, 1)` when `v_{1,1}(B) = -1 < 0`). -/
def Claim.laurentJosephAndCentralTheoremUnconditional : Prop :=
  (∀ (K : Type) [Field K] [CharZero K] (ρ σ : ℤ),
    Int.gcd ρ σ = 1 →
    0 < ρ + σ →
    ∀ (P Q : LaurentPolyY K) (c : K),
      0 < vWeight ρ σ P →
      c ≠ 0 →
      laurentBracket P Q = C c →
      ∃ G₀ ∈ Algebra.adjoin K ({P, Q} : Set (LaurentPolyY K)),
        G₀ ≠ 0 ∧
        ∃ F : LaurentPolyY K,
          F ≠ 0 ∧
          IsWeightedHomog ρ σ (ρ + σ) F ∧
          vWeight ρ σ F = ρ + σ ∧
          laurentBracket F (leadForm ρ σ P) = leadForm ρ σ P ∧
          laurentBracket (leadForm ρ σ G₀) (leadForm ρ σ P) * F =
            leadForm ρ σ G₀ * leadForm ρ σ P ∧
          (IsPolynomialSupport P → IsPolynomialSupport Q → IsPolynomialSupport F) ∧
          (∀ stP enP stF enF : ℤ × ℤ,
            IsFaceEndpoints ρ σ P stP enP → IsFaceEndpoints ρ σ F stF enF →
            (CollinearOrigin stP stF ∨ stF = (1, 1)) ∧
            (CollinearOrigin enP enF ∨ enF = (1, 1))) ∧
          (∀ stP enP : ℤ × ℤ, IsFaceEndpoints ρ σ P stP enP →
            stP.1 ≠ stP.2 ∧ enP.1 ≠ enP.2) ∧
          (∀ i : ℕ, 1 ≤ i →
            laurentBracket (leadForm ρ σ (iteratedCommutator P i G₀)) (leadForm ρ σ P) = 0)) ∧
  (∀ (K : Type) [Field K] [CharZero K],
    ∃ A B : LaurentPolyY K,
      A ≠ 0 ∧ B ≠ 0 ∧
      IsWeightedHomog 1 1 (-1) A ∧
      IsWeightedHomog 1 1 (-1) B ∧
      laurentBracket A B ≠ 0 ∧
      laurentBracket (laurentBracket A B) B = 0 ∧
      ¬ (laurentBracket A B ∣ A * B))

/-- **Unconditional `[GGV1]` Proposition 8.2(3) (`esquina(3)`) direction determination**
(`arXiv:1401.1784`, Proposition 8.2(3); discharging the carried `central(2)(3)(4)` and non-monomial
hypotheses of `esq3_dir_determination` in McCrary, `doi:10.5281/zenodo.24646113`):
over any characteristic-zero field `K`, for every Laurent Keller pair `[P, Q] = C c` (`c ≠ 0`) in
`L^{(1)} = K[x^{±1}, y]`, every integer `m ≥ 1`, and every `(a', b') ∈ ℤ²` with `0 ≤ b' < 3`,
`0 < 8 b' - 3 a'`, and `4 b' - a' < 4`, if `P` has face endpoints `(8 m, 3 m)` and `(m a', m b')`
in direction `primDir (8 - a', 3 - b')`, then `(a', b') ∈ {(5, 2), (2, 1), (-1, 0)}` and
`primDir (8 - a', 3 - b') = (-1, 3)`. -/
def Claim.esquinaThreeDirectionUnconditional : Prop :=
  ∀ (K : Type) [Field K] [CharZero K] (P Q : LaurentPolyY K) (c : K),
    c ≠ 0 →
    laurentBracket P Q = C c →
    ∀ (m a' b' : ℤ),
      1 ≤ m →
      0 ≤ b' →
      b' < 3 →
      0 < 8 * b' - 3 * a' →
      4 * b' - a' < 4 →
      IsFaceEndpoints (primDir (8 - a', 3 - b')).1 (primDir (8 - a', 3 - b')).2
        P (8 * m, 3 * m) (m * a', m * b') →
      (a' = 5 ∧ b' = 2 ∨ a' = 2 ∧ b' = 1 ∨ a' = -1 ∧ b' = 0) ∧
        primDir (8 - a', 3 - b') = (-1, 3)

/-- **Polynomial-Laurent GGHV Proposition 4.3 reduction and unconditional exclusion of
pre-inversion & pre-`φ₃` Cases (a)/(b) Laurent Keller pairs**
(`arXiv:2204.14178`, Proposition 4.3; closing the unformalized §4 polynomial-Laurent layer `R14`
and carried `k ≠ 2` premise of McCrary, `doi:10.5281/zenodo.24646113`):
over every characteristic-zero field `K`:
1. `Φ_c(x, y) = (x^{-1}, x^c y)` (`invPowAut c`) is an involutive `K`-algebra automorphism of
   `L^{(1)} = K[x^{±1}, y]` satisfying `[Φ_c(P₁), Φ_c(Q₁)] = -x^{c - 2} · Φ_c([P₁, Q₁])`;
2. for every Proposition 4.3 candidate `(a, b) ∈ {(24, 7), (17, 5), (10, 3), (3, 1)}`, primitive
   `(ρ, σ) ∈ 𝔙_{>0}`, and `k ≥ 1` with `{en(P₁), en(Q₁)} = {(-k, 0), (k + 1, 1)}`, shared-face
   orthogonality forces `k = 1`, `en(P₁) = (-1, 0)`, `en(Q₁) = (2, 1)`, and `(ρ, σ) = (-2, 7)`;
3. no Laurent Keller pair `[P₁, Q₁] = C κ` (`κ ≠ 0`) exists in the pre-inversion Cases (a)/(b)
   polygons `inPreInversionAbP/Q` with `P₁.coeff (48, 14) ≠ 0` and `P₁.coeff (56, 16) ≠ 0`, and no
   pre-`φ₃` Laurent Keller pair `[P₂, Q₂] = C κ` (`κ ≠ 0`) with `v_{-1,4}(P₂) = 8` and
   `ℓ_{-1,4}(P₂) = λ_P y^2 (x^4 y - α)^{14}` (`λ_P ≠ 0`, `α ≠ 0`) shears under `φ₃ = shearAut 4 α`
   into `inPreInversionAbP/Q`. -/
def Claim.prop43PolynomialLaurentReductionAndPreInversionAbExclusion : Prop :=
  ∀ (K : Type) [Field K] [CharZero K],
    (∀ (c : ℤ) (P₁ Q₁ : LaurentPolyY K),
      invPowAut c (invPowAut c P₁) = P₁ ∧
      laurentBracket (invPowAut c P₁) (invPowAut c Q₁) =
        -monom (c - 2) 0 1 * invPowAut c (laurentBracket P₁ Q₁)) ∧
    (∀ (P₁ Q₁ : LaurentPolyY K) (ρ σ a b k : ℤ) (enP enQ : ℤ × ℤ),
      Int.gcd ρ σ = 1 →
      0 < ρ + σ →
      ((a, b) = (24, 7) ∨ (a, b) = (17, 5) ∨ (a, b) = (10, 3) ∨ (a, b) = (3, 1)) →
      1 ≤ k →
      ((enP = (-k, 0) ∧ enQ = (k + 1, 1)) ∨ (enP = (k + 1, 1) ∧ enQ = (-k, 0))) →
      IsFaceEndpoints ρ σ P₁ (2 * a, 2 * b) enP →
      IsFaceEndpoints ρ σ Q₁ (3 * a, 3 * b) enQ →
      k = 1 ∧ enP = (-1, 0) ∧ enQ = (2, 1) ∧ (ρ, σ) = (-2, 7)) ∧
    (¬ ∃ (P₁ Q₁ : LaurentPolyY K) (κ : K),
      κ ≠ 0 ∧
      LaurentSupportedIn inPreInversionAbP P₁ ∧
      LaurentSupportedIn inPreInversionAbQ Q₁ ∧
      P₁.coeff (48, 14) ≠ 0 ∧
      P₁.coeff (56, 16) ≠ 0 ∧
      laurentBracket P₁ Q₁ = C κ) ∧
    (¬ ∃ (P₂ Q₂ : LaurentPolyY K) (κ lamP α : K),
      κ ≠ 0 ∧
      lamP ≠ 0 ∧
      α ≠ 0 ∧
      laurentBracket P₂ Q₂ = C κ ∧
      vWeight (-1) 4 P₂ = 8 ∧
      leadForm (-1) 4 P₂ = C lamP * Y ^ 2 * (monom 4 1 1 - C α) ^ 14 ∧
      LaurentSupportedIn inPreInversionAbP (shearAut 4 α P₂) ∧
      LaurentSupportedIn inPreInversionAbQ (shearAut 4 α Q₂))

/-- **Two-corner Case 1 / pre-inversion Case (c) exclusion for `(72, 108)`**
(`arXiv:2204.14178`, Proposition 4.3, Case (1)): nonexistence over any characteristic-zero field
`K` of Case 1 solutions `[P, Q] = κ x^2` (`κ ≠ 0`) assuming only support containment in
`inCaseOnePolygonP/Q` and the two `φ₃`-forced right-edge corner conditions `coeffXY P 8 14 ≠ 0`
and `coeffXY P 8 16 ≠ 0` (equivalently, via `exists_preInversionC_laurentKeller_iff_caseOne`,
pre-inversion Case (c) Laurent Keller pairs in `L^{(1)}` without the unforced `(0, 0), (0, 8),
(0, 12)` vertex hypotheses of McCrary's 10-vertex `NewtonNFc`). -/
def Claim.planarJacobianDegree72And108TwoCornerCaseOneExclusion : Prop :=
  ∀ (K : Type) [Field K] [CharZero K],
    ¬ ∃ (P Q : MvPolynomial (Fin 2) K) (κ : K),
        κ ≠ 0 ∧
        SupportedIn inCaseOnePolygonP P ∧
        SupportedIn inCaseOnePolygonQ Q ∧
        coeffXY P 8 14 ≠ 0 ∧
        coeffXY P 8 16 ≠ 0 ∧
        jacobianBracket P Q = MvPolynomial.C κ * MvPolynomial.X 0 ^ 2

end TruthMines.Results.JacobianConjecture
