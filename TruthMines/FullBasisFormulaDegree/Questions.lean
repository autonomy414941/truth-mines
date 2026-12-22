import TruthMines.FullBasisFormulaDegree.SuperQuadraticDepthReduction

/-!
# Named Questions and Frontier for Full-Binary-Basis (`B₂`) Formula Probabilistic Degree and Super-Quadratic Depth-3 Reductions

Registers our settled theorems on full-binary-basis (`B₂`, all `16` binary Boolean gates including
`XOR` and `XNOR`) Boolean formulas together with the sharpest remaining open frontier questions:

* **Settled results**:
  - `FullBasisFormulaFourteenFifteenthsProbabilisticDegree`
    (`fullBasisFormulaFourteenFifteenthsProbabilisticDegree_proved`): over **every** commutative
    ring `R`, every `B₂`-formula `F` of leaf size `s ≥ 1` has probabilistic degree
    `D^R_{1/1024}(F) ≤ 2 · s^(14/15)`, and for every confidence parameter `L ≥ 1`,
    `D^R_{(1/2)^L}(F) ≤ min(s, 64 · s^(14/15) · L^(1/15))` (replacing the linear majority-boosting
    overhead `O(s^θ · L)` by sublinear `L^(1/15)` and improving both the previous general-ring `B₂`
    record `79 / 80` and Obuchi's 2026 De-Morgan-only `49 / 50` record on Golovnev–Kulikov–Williams
    *ITCS 2021*, `arXiv:1811.04828`, Open Problem 5.2).
  - `SuperQuadraticFullBasisFormulaDepth3AndCorrelation14`
    (`superQuadraticFullBasisFormulaDepth3AndCorrelation14_proved`): as an unconditional
    depth-reduction application via Boolean Walsh–Fourier top expansion, for every
    `0 ≤ α < 1 / 14` (`γ = (1 / 14 - α) / 60 > 0`), every `n ≥ superquadThreshold14 α`, and every
    `B₂`-formula `F` on `n` variables of leaf size `|F| ≤ n^(2 + α)`, `F` admits an explicit
    uniform `±1/3` depth-3 `SUM ∘ MOD₂ ∘ AND` representation of size `≤ 2^(n^(1 - γ))`,
    `ℓ₁`-weight `≤ 2^(n^(1 - γ))`, and `𝔽₂`-degree `≤ n^(1 - γ)`, and hence achieves Walsh
    correlation `≥ 2^(-n^(1 - γ))` with some `𝔽₂`-polynomial of degree `≤ n^(1 - γ)` (expanding
    the unconditional super-quadratic regime beyond Nechiporuk's 1966 `Ω(n² / log n)` barrier from
    `0 ≤ α < 1 / 79` to `0 ≤ α < 1 / 14`).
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

/-- **General-Ring `2 · s^(14/15)` Probabilistic Degree and Uniform `64 · s^(14/15) · L^(1/15)`
Confidence–Degree Tradeoff for Full-Binary-Basis (`B₂`) Formulas**:
for every commutative ring `R`, every variable count `n`, and every `B₂`-formula `F : B2Formula n`
(allowing all `16` binary Boolean gates including `XOR` and `XNOR`):
1. `F` admits a probabilistic polynomial over `R` of error `≤ 1 / 1024` and degree
   `≤ 2 · |F|^(14/15)`, and
2. for every `L ≥ 1`, `F` admits a probabilistic polynomial over `R` of error `≤ (1 / 2)^L` and
   degree `≤ min(|F|, 64 · |F|^(14/15) · L^(1/15))`. -/
def FullBasisFormulaFourteenFifteenthsProbabilisticDegree : Prop :=
  ∀ (R : Type) [CommRing R] (n : ℕ) (F : B2Formula n),
    (∃ P : ProbPoly R n, P.Computes F.eval (1 / 1024) ∧
      (P.degree : ℝ) ≤ 2 * (F.size : ℝ) ^ (14 / 15 : ℝ)) ∧
    (∀ (L : ℕ), 1 ≤ L → ∃ Q : ProbPoly R n, Q.Computes F.eval ((1 / 2 : ℝ) ^ L) ∧
      (Q.degree : ℝ) ≤
        min (F.size : ℝ) (64 * (F.size : ℝ) ^ (14 / 15 : ℝ) * (L : ℝ) ^ (1 / 15 : ℝ)))

theorem fullBasisFormulaFourteenFifteenthsProbabilisticDegree_proved :
    FullBasisFormulaFourteenFifteenthsProbabilisticDegree :=
  fun R _ _ F =>
    ⟨F.probDegree_inv1024_le_pow_14_15 R,
     fun L hL => F.probDegree_two_pow_neg_le_pow_14_15 R L hL⟩

/-- **Unconditional Super-Quadratic `B₂`-Formula Depth-3 (`SUM ∘ MOD₂ ∘ AND`) Reduction and
Low-Degree `𝔽₂`-Polynomial Walsh Correlation Theorem (`0 ≤ α < 1 / 14`)**:
for every `0 ≤ α < 1 / 14` (`γ = (1 / 14 - α) / 60 > 0`), every `n ≥ superquadThreshold14 α`, and
every full-binary-basis (`B₂`) formula `F : B2Formula n` of leaf size `|F| ≤ n^(2 + α)`, `F`
admits a uniform `±1/3` depth-3 `SUM ∘ MOD₂ ∘ AND` approximation with `≤ 2^(n^(1 - γ))` terms,
`ℓ₁`-weight `≤ 2^(n^(1 - γ))`, and `𝔽₂`-degree `≤ n^(1 - γ)`, and correlates at least
`2^(-n^(1 - γ))` with an `𝔽₂`-polynomial of degree `≤ n^(1 - γ)`. -/
def SuperQuadraticFullBasisFormulaDepth3AndCorrelation14 : Prop :=
  ∀ (α : ℝ), 0 ≤ α → α < 1 / 14 →
    ∀ (n : ℕ), superquadThreshold14 α ≤ n →
      ∀ (F : B2Formula n), (F.size : ℝ) ≤ (n : ℝ) ^ (2 + α) →
        let γ := superquadSaving14 α
        (∃ A : ParitySumApprox n,
          A.Approximates F.eval (1 / 3) ∧
          (A.m : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 - γ)) ∧
          (A.maxDegree : ℝ) ≤ (n : ℝ) ^ (1 - γ) ∧
          A.l1Weight ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 - γ))) ∧
        (∃ q : MvPolynomial (Fin n) (ZMod 2),
          (q.totalDegree : ℝ) ≤ (n : ℝ) ^ (1 - γ) ∧
          (2 : ℝ) ^ (-((n : ℝ) ^ (1 - γ))) ≤ f2PolyCorrelation F.eval q)

theorem superQuadraticFullBasisFormulaDepth3AndCorrelation14_proved :
    SuperQuadraticFullBasisFormulaDepth3AndCorrelation14 :=
  fun _ hα0 hα _ hn F hF =>
    ⟨F.superquadratic_paritySumApprox_pow_14_15 hα0 hα hn hF,
     F.superquadratic_f2PolyCorrelation_pow_14_15 hα0 hα hn hF⟩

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
Low-Degree `𝔽₂`-Polynomial Walsh Correlation Theorem (`0 ≤ α < 1 / 79` Baseline)**. -/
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
