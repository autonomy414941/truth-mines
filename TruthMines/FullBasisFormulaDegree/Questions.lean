import TruthMines.FullBasisFormulaDegree.SuperQuadraticDepthReduction
import TruthMines.FullBasisFormulaDegree.UniformDegreeError

/-!
# Named Questions and Frontier for Full-Binary-Basis (`B₂`) Formula Probabilistic Degree and Super-Quadratic Depth-3 Reductions

Registers our settled theorems on full-binary-basis (`B₂`, all `16` binary Boolean gates including
`XOR` and `XNOR`) Boolean formulas together with the sharpest remaining open frontier questions:

* **Settled results**:
  - `FullBasisFormulaFourteenFifteenthsProbabilisticDegree`
    (`fullBasisFormulaFourteenFifteenthsProbabilisticDegree_proved`): over **every** commutative
    ring `R`, every `B₂`-formula `F` of leaf size `s ≥ 1` has probabilistic degree
    `D^R_{1/1024}(F) ≤ 2 · s^(14/15)`, improving both Obuchi's 2026 commutative-ring De-Morgan-only
    exponents `489 / 500` (`PROOF.md` Corollary 2, saving `11 / 500`, Python-verified, not in Lean)
    and `49 / 50` (Lean-formalized `DMF.probDegree_le`, saving `1 / 50`) by about `3×` in exponent
    saving, as well as this repository's earlier `B₂` exponent `79 / 80`, toward the `O(√s)`
    target conjectured in Golovnev, Kulikov, and Williams (*ITCS 2021*, `arXiv:1811.04828`,
    Open Problem 5.2, originally posed for De Morgan formulas over `𝔽₂`).
  - `FullBasisFormulaSublinearProbabilisticDegree` and
    `SuperQuadraticFullBasisFormulaDepth3AndCorrelation` (retained baseline `79 / 80` and
    `0 ≤ α < 1 / 79` formulations).
* **Open frontier questions**:
  - `FullBasisFormulaHalfExponentProbabilisticDegree`: does `D^{𝔽₂}_{1/3}(F) ≤ s^(1/2 + ε)` hold
    for all `ε > 0` and sufficiently large `B₂`-formulas `F` of leaf size `s`?
  - `NearCubicFullBasisFormulaDepth3Reduction`: does subexponential depth-3 `SUM ∘ MOD₂ ∘ AND`
    uniform approximation with sublinear `𝔽₂`-degree extend up to `B₂`-formula size `n^(2 + α)` for
    all `0 ≤ α < 1`?
-/

set_option autoImplicit false

namespace TruthMines.FullBasisFormulaDegree

open MvPolynomial
open TruthMines.Core.ProbabilisticPolynomials

/-! ## Settled full-binary-basis (`B₂`) formula theorems -/

/-- **General-Ring `2 · s^(14/15)` Probabilistic Degree for Full-Binary-Basis (`B₂`) Formulas**:
for every commutative ring `R`, every variable count `n`, and every `B₂`-formula `F : B2Formula n`
(allowing all `16` binary Boolean gates including `XOR` and `XNOR`), `F` admits a probabilistic
polynomial over `R` of error `≤ 1 / 1024` and degree `≤ 2 · |F|^(14/15)`. -/
def FullBasisFormulaFourteenFifteenthsProbabilisticDegree : Prop :=
  ∀ (R : Type) [CommRing R] (n : ℕ) (F : B2Formula n),
    ∃ P : ProbPoly R n, P.Computes F.eval (1 / 1024) ∧
      (P.degree : ℝ) ≤ 2 * (F.size : ℝ) ^ (14 / 15 : ℝ)

theorem fullBasisFormulaFourteenFifteenthsProbabilisticDegree_proved :
    FullBasisFormulaFourteenFifteenthsProbabilisticDegree :=
  fun R _ _ F => F.probDegree_inv1024_le_pow_14_15 R

/-- **Sublinear Probabilistic Degree of Full-Binary-Basis (`B₂`) Formulas Over Every Commutative
Ring (`79 / 80` Baseline)**:
for every commutative ring `R`, every variable count `n`, and every `B₂`-formula `F : B2Formula n`,
`F` admits a probabilistic polynomial over `R` of error `≤ 1 / 8` and degree `≤ 2^(1/8) · |F|^(79/80)`,
as well as error `≤ 1 / 3` and unit-constant degree `≤ |F|^(99/100)`. -/
def FullBasisFormulaSublinearProbabilisticDegree : Prop :=
  ∀ (R : Type) [CommRing R] (n : ℕ) (F : B2Formula n),
    (∃ P : ProbPoly R n, P.Computes F.eval (1 / 8) ∧
      (P.degree : ℝ) ≤ 2 ^ (1 / 8 : ℝ) * (F.size : ℝ) ^ (79 / 80 : ℝ)) ∧
    (∃ Q : ProbPoly R n, Q.Computes F.eval (1 / 3) ∧
      (Q.degree : ℝ) ≤ (F.size : ℝ) ^ (99 / 100 : ℝ))

theorem fullBasisFormulaSublinearProbabilisticDegree_proved :
    FullBasisFormulaSublinearProbabilisticDegree :=
  fun R _ _ F => ⟨F.probDegree_one_eighth_le R, F.probDegree_one_third_le_pow_99 R⟩

/-- **Unconditional Super-Quadratic `B₂`-Formula Depth-3 (`SUM ∘ MOD₂ ∘ AND`) Reduction and
Low-Degree `𝔽₂`-Polynomial Walsh Correlation Theorem (`0 ≤ α < 1 / 79`)**:
for every `0 ≤ α < 1 / 79`, setting `γ = superquadSaving α > 0`, every `n`-variable `B₂`-formula
`F` (`n ≥ superquadThreshold α`) of leaf size `|F| ≤ n^(2 + α)` admits a deterministic depth-3
`SUM ∘ MOD₂ ∘ AND` representation uniformly approximating `(-1)^(F(x))` within `±1/3` with at most
`2^(n^(1 - γ))` terms, bottom `𝔽₂`-degree `≤ n^(1 - γ)`, and `ℓ₁`-weight `≤ 2^(n^(1 - γ))`, and has
Walsh correlation `≥ 2^(-n^(1 - γ))` with some `𝔽₂`-polynomial of total degree `≤ n^(1 - γ)`. -/
def SuperQuadraticFullBasisFormulaDepth3AndCorrelation : Prop :=
  ∀ (α : ℝ), 0 ≤ α → α < 1 / 79 →
    ∀ (n : ℕ), superquadThreshold α ≤ n →
      ∀ (F : B2Formula n), (F.size : ℝ) ≤ (n : ℝ) ^ (2 + α) →
        let γ := superquadSaving α
        (∃ A : ParitySumApprox n,
          A.Approximates F.eval (1 / 3) ∧
          (A.m : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 - γ)) ∧
          (A.maxDegree : ℝ) ≤ (n : ℝ) ^ (1 - γ) ∧
          A.l1Weight ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 - γ))) ∧
        (∃ q : MvPolynomial (Fin n) (ZMod 2),
          (q.totalDegree : ℝ) ≤ (n : ℝ) ^ (1 - γ) ∧
          (2 : ℝ) ^ (-((n : ℝ) ^ (1 - γ))) ≤ f2PolyCorrelation F.eval q)

theorem superQuadraticFullBasisFormulaDepth3AndCorrelation_proved :
    SuperQuadraticFullBasisFormulaDepth3AndCorrelation :=
  fun _ hα0 hα _ hn F hF =>
    ⟨F.superquadratic_paritySumApprox hα0 hα hn hF,
     F.superquadratic_f2PolyCorrelation hα0 hα hn hF⟩

/-! ## Open frontier questions -/

/-- **Square-Root Probabilistic Degree Conjecture for Full-Binary-Basis (`B₂`) Formulas**:
for every `ε > 0`, does there exist `S₀ : ℕ` such that every `B₂`-formula `F` of leaf size
`s ≥ S₀` admits an `𝔽₂`-probabilistic polynomial of error `≤ 1 / 3` and degree `≤ s^(1/2 + ε)`? -/
def FullBasisFormulaHalfExponentProbabilisticDegree : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ S₀ : ℕ, ∀ (n : ℕ) (F : B2Formula n), S₀ ≤ F.size →
    ∃ P : ProbPoly (ZMod 2) n, P.Computes F.eval (1 / 3) ∧
      (P.degree : ℝ) ≤ (F.size : ℝ) ^ (1 / 2 + ε)

/-- **Near-Cubic `B₂`-Formula Subexponential Depth-3 (`SUM ∘ MOD₂ ∘ AND`) Reduction Question**:
for every `0 ≤ α < 1`, does there exist `0 < γ < 1` and `N₀ : ℕ` such that every `n ≥ N₀` and every
full-binary-basis (`B₂`) formula `F : B2Formula n` of leaf size `|F| ≤ n^(2 + α)` admits a
uniform `±1/3` depth-3 `SUM ∘ MOD₂ ∘ AND` representation with `≤ 2^(n^(1 - γ))` terms and bottom
`𝔽₂`-polynomial degree `≤ n^(1 - γ)`? -/
def NearCubicFullBasisFormulaDepth3Reduction : Prop :=
  ∀ α : ℝ, 0 ≤ α → α < 1 → ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∃ N₀ : ℕ,
    ∀ (n : ℕ), N₀ ≤ n → ∀ (F : B2Formula n), (F.size : ℝ) ≤ (n : ℝ) ^ (2 + α) →
      ∃ A : ParitySumApprox n,
        A.Approximates F.eval (1 / 3) ∧
        (A.m : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 - γ)) ∧
        (A.maxDegree : ℝ) ≤ (n : ℝ) ^ (1 - γ)

end TruthMines.FullBasisFormulaDegree
