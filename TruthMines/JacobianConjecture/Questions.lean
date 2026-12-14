import TruthMines.Frontier
import TruthMines.JacobianConjecture.Defs
import TruthMines.JacobianConjecture.SupportAndPuiseux
import TruthMines.JacobianConjecture.DarbouxBands
import TruthMines.JacobianConjecture.QuinticFieldArithmetic
import TruthMines.JacobianConjecture.BelyiMacaulayCertificates
import TruthMines.JacobianConjecture.AdjointNullstellensatzCertificates
import TruthMines.JacobianConjecture.BelyiTopBand
import TruthMines.JacobianConjecture.CaseTwoExclusion
import TruthMines.JacobianConjecture.LaurentWeightedAlgebra
import TruthMines.JacobianConjecture.JosephCentralTheorem
import TruthMines.JacobianConjecture.Proposition43LaurentReduction
import TruthMines.JacobianConjecture.CaseOneDiagonalNormalization
import TruthMines.JacobianConjecture.CaseOneRightEdgePuiseux
import TruthMines.JacobianConjecture.CaseOneQwPoly3
import TruthMines.JacobianConjecture.CaseOneGridP
import TruthMines.JacobianConjecture.CaseOneGridQ
import TruthMines.JacobianConjecture.CaseOneRhsA
import TruthMines.JacobianConjecture.CaseOneRhsB
import TruthMines.JacobianConjecture.CaseOneRhsC
import TruthMines.JacobianConjecture.CaseOneLeftInversesA
import TruthMines.JacobianConjecture.CaseOneLeftInversesB
import TruthMines.JacobianConjecture.CaseOneNullstellensatzCertificates
import TruthMines.JacobianConjecture.CaseOneExclusion
import TruthMines.JacobianConjecture.SectionFiveExclusion
import TruthMines.JacobianConjecture.CaseNineTwentySevenExclusion

/-!
# Frontier Questions for `[GGV1]` Central Algebra and the `(72, 108)` Planar Jacobian Conjecture

Guccione, Guccione, Horruitiner, and Valqui (`arXiv:2204.14178`, Proposition 4.3, building on
`[GGV1]` = Guccione–Guccione–Valqui, *J. Algebra* 471 (2017), 13–74, `arXiv:1401.1784`, and
Joseph, *Amer. J. Math.* 97 (1975), 597–615) reduced the minimal open planar Jacobian Conjecture
degree pair `(72, 108)` (root-corner `(8, 28)` with `(m, n) = (3, 2)`) via Laurent-polynomial
shears in `L^{(1)} = K[x^{±1}, y]` followed by the birational inversion-shear
`Φ_4(x, y) = (x^{-1}, x^4 y)` to two explicit bivariate polynomial normal-form families
(`[P, Q] = κ x^2`, `κ ≠ 0`, Case 1 and Case 2).

Following earlier uncertified computational preprints (Helali, `doi:10.5281/zenodo.21479814`;
Santibáñez-Leal, `doi:10.5281/zenodo.24358296`), Brandon D. McCrary (`doi:10.5281/zenodo.24646113`,
`doi:10.5281/zenodo.23023490`, dataset `doi:10.5281/zenodo.24157382`, public Lean 4 workspace
`brandonmccraryresearch-cloud/2D-Jacobian-Conjecture-Workspace`, 2026-11-29) kernel-verified on
standard axioms the `(7, 10, 4)` Belyi / `K_5` top-band chart classification, the 8-vertex Case 2
normal-form elimination (`NewtonNF2`), and the 10-vertex Case 1 normal-form elimination
(`NewtonNFc`), while leaving explicitly open/unproved in Lean 4:
1. the `[GGV1]` algebraic core (`[GGV1]` Lemma 2.3 `Lema Joseph`, Homogeneous Joseph 1975
   Lemma 2.2, and `[GGV1]` Theorem 2.6 `\label{central}`, tracked as open Wave 34–35 targets
   `Central26` and `JosephData`);
2. unconditional `[GGV1]` Proposition 8.2(3) (`esquina(3)`) direction determination without carried
   `central(2)(3)(4)` and non-monomial hypotheses; and
3. the GGHV §4 polynomial-Laurent layer (`R14`) in `L^{(1)} = K[x^{±1}, y]` (actual polynomial-Laurent
   shears `φ_{k,α}`, top-edge cut `φ₃`, birational inversion-shear `Φ_c` with Jacobian chain rule
   `[Φ_c(P₁), Φ_c(Q₁)] = -x^{c - 2} Φ_c([P₁, Q₁])`, and unconditional discharge of `k ≠ 2`).

Accordingly, `@[open_question]` declarations in this module are reserved strictly for claims that
remained open in the external machine-checked literature as of McCrary (2026-11-29):
- `LaurentJosephAndCentralTheoremUnconditional` (settled): unconditional characteristic-zero
  `[GGV1]` Lemma 2.3, Homogeneous Joseph Lemma 2.2 (with polynomial preservation and negative-weight
  sharpness), and `[GGV1]` Theorem 2.6 (`central`) in `L^{(1)} = K[x^{±1}, y]` and `K[x, y]`;
- `EsquinaThreeDirectionUnconditional` (settled): unconditional `[GGV1]` Proposition 8.2(3)
  direction determination on Laurent Keller pairs `[P, Q] = C c` (`c ≠ 0`);
- `Prop43PolynomialLaurentReductionAndPreInversionAbExclusion` (settled): polynomial-Laurent GGHV
  Proposition 4.3 reduction (`R14`, `φ₃` top-edge cut, unconditional `k = 1` & `((-1, 0), (2, 1))`
  parallel-edge determination, `Φ_4` normal-form equivalence, and unconditional exclusion of
  pre-inversion and pre-`φ₃` Cases (a)/(b) Laurent Keller pairs in `L^{(1)}`);
- `PlanarJacobianDegree72And108TwoCornerCaseOneExclusion` (settled): unconditional exclusion of
  two-corner Case 1 polynomial pairs (and equivalently pre-inversion Case (c) and pre-`φ₃`
  Case (c) Laurent Keller pairs in `L^{(1)}`, unifying all three Proposition 4.3 pre-inversion
  cases `(a)`, `(b)`, and `(c)`) assuming only the `φ₃`-forced right-edge corners `p_{8, 14} ≠ 0`
  and `p_{8, 16} ≠ 0` (without the unforced `(0, 0), (0, 8), (0, 12)` vertex assumptions of
  `NewtonNFc`);
- `PlanarJacobianDegree72And108TwoCornerCase927And924Exclusion` (settled): unconditional two-corner
  elimination of the second `(72, 108)` root-corner family `Case (9, 27)` (`(m, n) = (2, 3)`, GGHV
  Proposition 4.1, Theorem 5.1, and Corollary 5.7) and all three subcases of `Case (9, 24)` at
  `(66, 99)` (GGHV Proposition 4.2), together with polynomial-Laurent face-endpoint determination
  (`k = 1`, `en(P₁) = (2, 1)`, `en(Q₁) = (-1, 0)`, `(ρ, σ) = (-3, 8)`) and unconditional exclusion
  of pre-inversion and pre-`φ₃` `(9, 27)` Laurent Keller pairs in `L^{(1)} = K[x^{±1}, y]`;
- `PlanarJacobianConjectureDegree72And108Unconditional` (open): full unconditional planar Jacobian
  Conjecture at total-degree pair `(72, 108)`.
-/

set_option autoImplicit false

namespace TruthMines.JacobianConjecture

open LaurentPolyY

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
@[open_question, search_keys "Jacobian conjecture" "1401.1784" "Guccione" "Valqui"
  "Joseph lemma" "Theorem 2.6" "Central26"]
def LaurentJosephAndCentralTheoremUnconditional : Prop :=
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

theorem laurentJosephAndCentralTheoremUnconditional_proved :
    LaurentJosephAndCentralTheoremUnconditional :=
  ⟨fun _ _ _ _ _ hgcd hsum _ _ _ hvP hc hPQ =>
      laurent_central_theorem hgcd hsum hvP hc hPQ,
   fun _ _ _ => joseph_lemma_fails_for_negative_weight⟩

/-- **Unconditional `[GGV1]` Proposition 8.2(3) (`esquina(3)`) direction determination**
(`arXiv:1401.1784`, Proposition 8.2(3); discharging the carried `central(2)(3)(4)` and non-monomial
hypotheses of `esq3_dir_determination` in McCrary, `doi:10.5281/zenodo.24646113`):
over any characteristic-zero field `K`, for every Laurent Keller pair `[P, Q] = C c` (`c ≠ 0`) in
`L^{(1)} = K[x^{±1}, y]`, every integer `m ≥ 1`, and every `(a', b') ∈ ℤ²` with `0 ≤ b' < 3`,
`0 < 8 b' - 3 a'`, and `4 b' - a' < 4`, if `P` has face endpoints `(8 m, 3 m)` and `(m a', m b')`
in direction `primDir (8 - a', 3 - b')`, then `(a', b') ∈ {(5, 2), (2, 1), (-1, 0)}` and
`primDir (8 - a', 3 - b') = (-1, 3)`. -/
@[open_question, search_keys "Jacobian conjecture" "1401.1784" "Proposition 8.2"
  "esquina" "Guccione" "Valqui"]
def EsquinaThreeDirectionUnconditional : Prop :=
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

theorem esquinaThreeDirectionUnconditional_proved :
    EsquinaThreeDirectionUnconditional :=
  fun _ _ _ _ _ _ hc hPQ _ _ _ hm hb0 hb3 h1 h2 hendP =>
    esquina3_direction_unconditional hc hPQ hm hb0 hb3 h1 h2 hendP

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
@[open_question, search_keys "Jacobian conjecture" "degree 108" "72 108" "2204.14178"
  "Proposition 4.3" "Laurent reduction" "Guccione" "Horruitiner" "Valqui"]
def Prop43PolynomialLaurentReductionAndPreInversionAbExclusion : Prop :=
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

theorem prop43PolynomialLaurentReductionAndPreInversionAbExclusion_proved :
    Prop43PolynomialLaurentReductionAndPreInversionAbExclusion := by
  intro K _ _
  refine ⟨fun c P₁ Q₁ => ⟨invPowAut_involutive c P₁, laurentBracket_invPowAut c P₁ Q₁⟩,
    fun P₁ Q₁ ρ σ a b k enP enQ hgcd hsum hab hk hpair hendP hendQ => ?_,
    not_exists_preInversionAb_laurentKeller_pair,
    not_exists_preShearAb_laurentKeller_pair⟩
  obtain ⟨hk1, henP, henQ, hρσ, _, _⟩ :=
    prop43_laurent_face_endpoint_determination hgcd hsum hab hk hpair hendP hendQ
  exact ⟨hk1, henP, henQ, hρσ⟩

/-- **Two-corner Case 1 / pre-inversion Case (c) exclusion for `(72, 108)`**
(`arXiv:2204.14178`, Proposition 4.3, Case (1)): nonexistence over any characteristic-zero field
`K` of Case 1 solutions `[P, Q] = κ x^2` (`κ ≠ 0`) assuming only support containment in
`inCaseOnePolygonP/Q` and the two `φ₃`-forced right-edge corner conditions `coeffXY P 8 14 ≠ 0`
and `coeffXY P 8 16 ≠ 0` (equivalently, via `exists_preInversionC_laurentKeller_iff_caseOne`,
pre-inversion Case (c) Laurent Keller pairs in `L^{(1)}` without the unforced `(0, 0), (0, 8),
(0, 12)` vertex hypotheses of McCrary's 10-vertex `NewtonNFc`). -/
@[open_question, search_keys "Jacobian conjecture" "degree 108" "72 108" "2204.14178"
  "Proposition 4.3" "two-corner Case 1"]
def PlanarJacobianDegree72And108TwoCornerCaseOneExclusion : Prop :=
  ∀ (K : Type) [Field K] [CharZero K],
    ¬ ∃ (P Q : MvPolynomial (Fin 2) K) (κ : K),
        κ ≠ 0 ∧
        SupportedIn inCaseOnePolygonP P ∧
        SupportedIn inCaseOnePolygonQ Q ∧
        coeffXY P 8 14 ≠ 0 ∧
        coeffXY P 8 16 ≠ 0 ∧
        jacobianBracket P Q = MvPolynomial.C κ * MvPolynomial.X 0 ^ 2

theorem planarJacobianDegree72And108TwoCornerCaseOneExclusion_proved :
    PlanarJacobianDegree72And108TwoCornerCaseOneExclusion :=
  fun _ _ _ => not_exists_caseOne_twoCorner_jacobian_counterexample

/-- **Unconditional two-corner exclusion of the second `(72, 108)` root-corner family `Case (9, 27)`
(`(m, n) = (2, 3)`, GGHV Proposition 4.1, Theorem 5.1, and Corollary 5.7) and all three subcases of
`Case (9, 24)` at `(66, 99)` (GGHV Proposition 4.2)**
(`arXiv:2204.14178`, Propositions 4.1–4.2, Theorem 5.1, and Corollary 5.7; discharging the
conditional Phase 4 targets `thm51_conditional`, `cor52_conditional`, `prop41_conditional`,
`prop42_conditional`, and the §5 9-equation derivation left open in McCrary,
`doi:10.5281/zenodo.24646113`):
over every characteristic-zero field `K`:
1. no shifted pair `P, Q ∈ K[x, y]` supported in `inSectionFivePolygonP × inSectionFivePolygonQ`
   with `coeffXY P 6 16 ≠ 0` and `coeffXY P 6 18 ≠ 0` satisfies `[P, Q] = c x + g_Y(y)` (`c ≠ 0`);
2. no `Case (9, 27)` pair `P, Q ∈ K[x, y]` supported in `inCase927PolygonP × inCase927PolygonQ`
   (nor in any of the three `Case (9, 24)` subcase polygon pairs of Proposition 4.2) with
   `coeffXY P 6 16 ≠ 0` and `coeffXY P 6 18 ≠ 0` satisfies `[P, Q] = κ x` (`κ ≠ 0`), proved purely
   inside `K[x, y]` without passing to fractional Laurent rings `L^{(2)} = K[x^{±1/2}, y]`;
3. for every Proposition 4.1 candidate `(a, b) ∈ {(21, 8), (13, 5), (5, 2)}`, primitive
   `(ρ, σ) ∈ ℤ²` with `gcd(ρ, σ) = 1` and `0 < ρ + σ`, and `k ≥ 1` with
   `{en(P₁), en(Q₁)} = {(-k, 0), (k + 1, 1)}`, shared-face orthogonality forces `k = 1`,
   `en(P₁) = (2, 1)`, `en(Q₁) = (-1, 0)`, and `(ρ, σ) = (-3, 8)`, and no pre-inversion or pre-`φ₃`
   `(9, 27)` Laurent Keller pair `[P₁, Q₁] = C κ` (`κ ≠ 0`) exists in `L^{(1)} = K[x^{±1}, y]`. -/
@[open_question, search_keys "Jacobian conjecture" "degree 108" "72 108" "66 99" "2204.14178"
  "Proposition 4.1" "Proposition 4.2" "Theorem 5.1" "Corollary 5.7" "Case 9 27"]
def PlanarJacobianDegree72And108TwoCornerCase927And924Exclusion : Prop :=
  ∀ (K : Type) [Field K] [CharZero K],
    (¬ ∃ (P Q : MvPolynomial (Fin 2) K) (c : K) (g_Y : Polynomial K),
      c ≠ 0 ∧
      SupportedIn inSectionFivePolygonP P ∧
      SupportedIn inSectionFivePolygonQ Q ∧
      coeffXY P 6 16 ≠ 0 ∧
      coeffXY P 6 18 ≠ 0 ∧
      jacobianBracket P Q = MvPolynomial.C c * MvPolynomial.X 0 + liftY g_Y) ∧
    (¬ ∃ (P Q : MvPolynomial (Fin 2) K) (κ : K),
      κ ≠ 0 ∧
      SupportedIn inCase927PolygonP P ∧
      SupportedIn inCase927PolygonQ Q ∧
      coeffXY P 6 16 ≠ 0 ∧
      coeffXY P 6 18 ≠ 0 ∧
      jacobianBracket P Q = MvPolynomial.C κ * MvPolynomial.X 0) ∧
    ((¬ ∃ (P Q : MvPolynomial (Fin 2) K) (κ : K),
        κ ≠ 0 ∧ SupportedIn inProp42Subcase1P P ∧ SupportedIn inProp42Subcase1Q Q ∧
        coeffXY P 6 16 ≠ 0 ∧ coeffXY P 6 18 ≠ 0 ∧
        jacobianBracket P Q = MvPolynomial.C κ * MvPolynomial.X 0) ∧
     (¬ ∃ (P Q : MvPolynomial (Fin 2) K) (κ : K),
        κ ≠ 0 ∧ SupportedIn inProp42Subcase2P P ∧ SupportedIn inProp42Subcase2Q Q ∧
        coeffXY P 6 16 ≠ 0 ∧ coeffXY P 6 18 ≠ 0 ∧
        jacobianBracket P Q = MvPolynomial.C κ * MvPolynomial.X 0) ∧
     (¬ ∃ (P Q : MvPolynomial (Fin 2) K) (κ : K),
        κ ≠ 0 ∧ SupportedIn inProp42Subcase3P P ∧ SupportedIn inProp42Subcase3Q Q ∧
        coeffXY P 6 16 ≠ 0 ∧ coeffXY P 6 18 ≠ 0 ∧
        jacobianBracket P Q = MvPolynomial.C κ * MvPolynomial.X 0)) ∧
    (∀ (P₁ Q₁ : LaurentPolyY K) (ρ σ a b k : ℤ) (enP enQ : ℤ × ℤ),
      Int.gcd ρ σ = 1 →
      0 < ρ + σ →
      ((a, b) = (21, 8) ∨ (a, b) = (13, 5) ∨ (a, b) = (5, 2)) →
      1 ≤ k →
      ((enP = (-k, 0) ∧ enQ = (k + 1, 1)) ∨ (enP = (k + 1, 1) ∧ enQ = (-k, 0))) →
      IsFaceEndpoints ρ σ P₁ (2 * a, 2 * b) enP →
      IsFaceEndpoints ρ σ Q₁ (3 * a, 3 * b) enQ →
      k = 1 ∧ enP = (2, 1) ∧ enQ = (-1, 0) ∧ (ρ, σ) = (-3, 8)) ∧
    (¬ ∃ (P₁ Q₁ : LaurentPolyY K) (κ : K),
      κ ≠ 0 ∧
      LaurentSupportedIn inPreInversion927P P₁ ∧
      LaurentSupportedIn inPreInversion927Q Q₁ ∧
      P₁.coeff (42, 16) ≠ 0 ∧
      P₁.coeff (48, 18) ≠ 0 ∧
      laurentBracket P₁ Q₁ = C κ) ∧
    (¬ ∃ (P₂ Q₂ : LaurentPolyY K) (κ lamP α : K),
      κ ≠ 0 ∧
      lamP ≠ 0 ∧
      α ≠ 0 ∧
      laurentBracket P₂ Q₂ = C κ ∧
      vWeight (-1) 3 P₂ = 6 ∧
      leadForm (-1) 3 P₂ = C lamP * Y ^ 2 * (monom 3 1 1 - C α) ^ 16 ∧
      LaurentSupportedIn inPreInversion927P (shearAut 3 α P₂) ∧
      LaurentSupportedIn inPreInversion927Q (shearAut 3 α Q₂))

theorem planarJacobianDegree72And108TwoCornerCase927And924Exclusion_proved :
    PlanarJacobianDegree72And108TwoCornerCase927And924Exclusion := by
  intro K _ _
  refine ⟨not_exists_sectionFive_twoCorner_shifted_pair,
    not_exists_case927_twoCorner_counterexample,
    not_exists_case924_subcases_counterexample,
    fun P₁ Q₁ ρ σ a b k enP enQ hgcd hsum hab hk hpair hendP hendQ => ?_,
    not_exists_preInversion927_laurentKeller_pair,
    not_exists_preShear927_laurentKeller_pair⟩
  obtain ⟨hk1, henP, henQ, hρσ, _, _⟩ :=
    prop41_laurent_face_endpoint_determination hgcd hsum hab hk hpair hendP hendQ
  exact ⟨hk1, henP, henQ, hρσ⟩

/-- **Full unconditional planar Jacobian Conjecture at total-degree pair `(72, 108)`**
(Keller 1939; Guccione–Guccione–Horruitiner–Valqui, `arXiv:2204.14178`): over any field `K` of
characteristic zero, no planar Keller pair `(P₀, Q₀)` in `MvPolynomial (Fin 2) K` has total degrees
`(deg P₀, deg Q₀) = (72, 108)`. -/
@[open_question, search_keys "planar Jacobian conjecture" "degree 72 108" "Keller pair"
  "2204.14178" "Guccione" "Valqui"]
def PlanarJacobianConjectureDegree72And108Unconditional : Prop :=
  ∀ (K : Type) [Field K] [CharZero K],
    ¬ ∃ P₀ Q₀ : MvPolynomial (Fin 2) K,
        IsPlanarKellerPair P₀ Q₀ ∧
        P₀.totalDegree = 72 ∧
        Q₀.totalDegree = 108

end TruthMines.JacobianConjecture
