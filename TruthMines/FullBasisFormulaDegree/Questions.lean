import TruthMines.Frontier
import TruthMines.FullBasisFormulaDegree.SuperQuadraticDepthReduction

/-!
# Named Questions and Frontier for Full-Binary-Basis (`B₂`) Formula Probabilistic Degree and Super-Quadratic Depth-3 Reductions

Registers our two main settled theorems on full-binary-basis (`B₂`, all `16` binary Boolean gates
including `XOR` and `XNOR`) Boolean formulas together with the sharpest remaining open frontier
questions:

* **Settled results**:
  - `FullBasisFormulaSublinearProbabilisticDegree`
    (`fullBasisFormulaSublinearProbabilisticDegree_proved`): over **every** commutative ring `R`,
    every `B₂`-formula `F` of leaf size `s ≥ 1` has probabilistic degree
    `D^R_{1/8}(F) ≤ 2^(1/8) · s^(79/80)` and `D^R_{1/3}(F) ≤ s^(99/100)`, strengthening and
    generalizing the first half of Golovnev, Kulikov, and Williams (*ITCS 2021*,
    `arXiv:1811.04828`, Open Problem 5.2, originally posed for De Morgan formulas over `𝔽₂`) to the
    full binary basis `B₂` and arbitrary commutative rings across the 4-letter non-monotone spine
    obstruction noted as uncovered in Obuchi (2026).
  - `SuperQuadraticFullBasisFormulaDepth3AndCorrelation`
    (`superQuadraticFullBasisFormulaDepth3AndCorrelation_proved`): as an unconditional
    depth-reduction application of `FullBasisFormulaSublinearProbabilisticDegree` via Boolean
    Walsh–Fourier top expansion, for every `0 ≤ α < 1 / 79` (`γ = (1 / 79 - α) / 200 > 0`), every
    `n ≥ superquadThreshold α`, and every `B₂`-formula `F` on `n` variables of leaf size
    `|F| ≤ n^(2 + α)`, `F` admits an explicit uniform `±1/3` depth-3 `SUM ∘ MOD₂ ∘ AND`
    representation of size `≤ 2^(n^(1 - γ))`, `ℓ₁`-weight `≤ 2^(n^(1 - γ))`, and `𝔽₂`-degree
    `≤ n^(1 - γ)`, and hence achieves Walsh correlation `≥ 2^(-n^(1 - γ))` with some
    `𝔽₂`-polynomial of degree `≤ n^(1 - γ)` (extending Seto–Tamaki 2013 and the unconditional `B₂`
    counterpart of Golovnev–Kulikov–Williams Theorem 3.4 into the super-quadratic `B₂` regime
    beyond Nechiporuk's 1966 `Ω(n² / log n)` lower-bound barrier).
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

/-- **Sublinear Probabilistic Degree of Full-Binary-Basis (`B₂`) Formulas Over Every Commutative
Ring**:
for every commutative ring `R`, every variable count `n`, and every `B₂`-formula `F : B2Formula n`
(allowing all `16` binary Boolean gates including `XOR` and `XNOR`), `F` admits a probabilistic
polynomial over `R` of error `≤ 1 / 8` and degree `≤ 2^(1/8) · |F|^(79/80)`, as well as a
probabilistic polynomial over `R` of error `≤ 1 / 3` and unit-constant degree `≤ |F|^(99/100)`. -/
@[open_question, search_keys "probabilistic degree" "full binary basis" "B2 formula" "Golovnev Kulikov Williams" "Open Problem 5.2" "1811.04828"]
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
Low-Degree `𝔽₂`-Polynomial Walsh Correlation Theorem**:
for every `0 ≤ α < 1 / 79` (`γ = (1 / 79 - α) / 200 > 0`), every `n ≥ superquadThreshold α`, and
every full-binary-basis (`B₂`) formula `F : B2Formula n` of leaf size `|F| ≤ n^(2 + α)`, `F`
admits a uniform `±1/3` depth-3 `SUM ∘ MOD₂ ∘ AND` approximation with `≤ 2^(n^(1 - γ))` terms,
`ℓ₁`-weight `≤ 2^(n^(1 - γ))`, and `𝔽₂`-degree `≤ n^(1 - γ)`, and correlates at least
`2^(-n^(1 - γ))` with an `𝔽₂`-polynomial of degree `≤ n^(1 - γ)`. -/
@[open_question, search_keys "Circuit Depth Reductions" "super-quadratic formula" "full binary basis B2" "SUM MOD2 AND" "Nechiporuk barrier" "1811.04828"]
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
@[open_question, search_keys "probabilistic degree B2 formula" "square-root probabilistic degree" "Golovnev Kulikov Williams" "1811.04828"]
def FullBasisFormulaHalfExponentProbabilisticDegree : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ S₀ : ℕ, ∀ (n : ℕ) (F : B2Formula n), S₀ ≤ F.size →
    ∃ P : ProbPoly (ZMod 2) n, P.Computes F.eval (1 / 3) ∧
      (P.degree : ℝ) ≤ (F.size : ℝ) ^ (1 / 2 + ε)

/-- **Near-Cubic `B₂`-Formula Subexponential Depth-3 (`SUM ∘ MOD₂ ∘ AND`) Reduction Question**:
for every `0 ≤ α < 1`, does there exist `0 < γ < 1` and `N₀ : ℕ` such that every `n ≥ N₀` and every
full-binary-basis (`B₂`) formula `F : B2Formula n` of leaf size `|F| ≤ n^(2 + α)` admits a
uniform `±1/3` depth-3 `SUM ∘ MOD₂ ∘ AND` representation with `≤ 2^(n^(1 - γ))` terms and bottom
`𝔽₂`-polynomial degree `≤ n^(1 - γ)`? -/
@[open_question, search_keys "cubic B2 formula depth reduction" "SUM MOD2 AND B2 formula" "Circuit Depth Reductions" "1811.04828"]
def NearCubicFullBasisFormulaDepth3Reduction : Prop :=
  ∀ α : ℝ, 0 ≤ α → α < 1 → ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧ ∃ N₀ : ℕ,
    ∀ (n : ℕ), N₀ ≤ n → ∀ (F : B2Formula n), (F.size : ℝ) ≤ (n : ℝ) ^ (2 + α) →
      ∃ A : ParitySumApprox n,
        A.Approximates F.eval (1 / 3) ∧
        (A.m : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ (1 - γ)) ∧
        (A.maxDegree : ℝ) ≤ (n : ℝ) ^ (1 - γ)

end TruthMines.FullBasisFormulaDegree
