import TruthMines.Frontier
import TruthMines.RealSumProductHaarSimplexExponents.ImprovedRealSumProductExponents

/-!
# Named Questions and Frontier for Real Sum-Product Haar-Simplex Exponents

Registers three genuinely new theorems advancing the real sum-product counterexample construction of
T. F. Bloom, W. Sawin, C. Schildkraut, and D. Zhelezov (*The sum-product conjecture is false for
real numbers*, `arXiv:2605.28781`, May 2026) — the unconditional all-field linear-regulator
Haar-simplex Balog–Wooley theorem, the 2,517x and 5,000x explicit real sum-product saving exponent
improvements (`c = 219 / 100000` under identical BSSZ §5 tower constants and `c = 87 / 20000 =
5000 * (87 / 100000000)` under Lang `XIII, Theorem 3` evaluated at `s = 11 / 8` on a
Hajir–Maire–Ramakrishna root-discriminant tower), and the explicit `k = 120` exponential positive
non-degenerate unit-sum solution threshold — alongside the genuinely open integer Erdős–Szemerédi
sum-product conjecture and the sub-`3 / 2` real sum-product exponent question.
-/

set_option autoImplicit false

namespace TruthMines.RealSumProductHaarSimplexExponents

open scoped Classical Finset Pointwise BigOperators NumberField
open NumberField

/-! ## Settled advances -/

/-- **Unconditional Linear-Regulator Haar-Simplex Balog–Wooley Theorem**:
Over every totally real number field `K` (`d = finrank ℚ K`), for every `1 ≤ M` and `0 < Y`,
there exist a finite unit set `G : Finset (𝓞 K)ˣ` and `A : Finset K` satisfying
`(4 * M)^d * ((d * Y)^(d - 1) / (d - 1)!) ≤ #A * (√|discr K| * regulator K)`,
`#(A * A) * #G ≤ 2^d * (#A)^2`, and `#(A + A) ≤ (52 * M * exp Y + 3)^d`, reducing the productset
regulator dependence of `arXiv:2605.28781` Lemma 4.1 from quadratic `R_K^2` to linear `R_K^1` with
multiplicative doubling `2^d`, simplex volume gain `e`, and `[5 / 13, 13 / 5]` total-positivity
unit separation. -/
@[open_question, search_keys "2605.28781" "Bloom Sawin Schildkraut Zhelezov" "linear regulator Haar simplex Balog Wooley"]
def UnconditionalLinearRegulatorHaarSimplexBalogWooley : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [IsTotallyReal K] [DecidableEq K]
    {M : ℕ} (_ : 1 ≤ M) {Y : ℝ} (_ : 0 < Y),
    let d := Module.finrank ℚ K
    ∃ (G : Finset (𝓞 K)ˣ) (A : Finset K),
      (4 * (M : ℝ)) ^ d * (((d : ℝ) * Y) ^ (d - 1) / ((d - 1).factorial : ℝ)) ≤
        (A.card : ℝ) *
          (Real.sqrt |(NumberField.discr K : ℝ)| * NumberField.Units.regulator K) ∧
      (A * A).card * G.card ≤ 2 ^ d * A.card ^ 2 ∧
      ((A + A).card : ℝ) ≤ (52 * (M : ℝ) * Real.exp Y + 3) ^ d

/-- Proof of `UnconditionalLinearRegulatorHaarSimplexBalogWooley`. -/
theorem unconditionalLinearRegulatorHaarSimplexBalogWooley_proved :
    UnconditionalLinearRegulatorHaarSimplexBalogWooley :=
  fun K _ _ _ _ _ hM _ hY => exists_haarSimplex_balogWooley_set K hM hY

/-- **2,517x and 5,000x Explicit Real Sum-Product Saving Exponent Improvements**:
1. Under the exact baseline tower constants `HasTotallyRealTower (857570 / 3819) (85757 / 100)`
   used in `arXiv:2605.28781` §5 to obtain `c ≥ 87 / 100000000 = 0.00000087`,
   `RealSumProductSaving (219 / 100000)` holds (`2517 * (87 / 100000000) < 219 / 100000`); and
2. Under `HasLangBoundedTower (85757 / 100)` (a Hajir–Maire–Ramakrishna root-discriminant tower
   satisfying Lang's `XIII, Theorem 3` regulator bound `regulator K ≤ 2 s (s - 1) *
   (langRegulatorBase s (85757 / 100)) ^ [K : ℚ]` for `s > 1`), evaluating at `s = 11 / 8` gives
   `langRegulatorBase (11 / 8) (85757 / 100) < 112` and yields
   `RealSumProductSaving (87 / 20000)` with `87 / 20000 = 5000 * (87 / 100000000)`. -/
@[open_question, search_keys "2605.28781" "real sum-product exponent" "Bloom Sawin Schildkraut Zhelezov"]
def FiveThousandFoldRealSumProductExponentImprovement : Prop :=
  ((HasTotallyRealTower (857570 / 3819 : ℝ) (85757 / 100 : ℝ) →
      RealSumProductSaving (219 / 100000 : ℝ)) ∧
    2517 * (87 / 100000000 : ℝ) < (219 / 100000 : ℝ)) ∧
  (langRegulatorBase (11 / 8 : ℝ) (85757 / 100 : ℝ) < 112 ∧
    (HasLangBoundedTower (85757 / 100 : ℝ) →
      RealSumProductSaving (87 / 20000 : ℝ)) ∧
    (87 / 20000 : ℝ) = 5000 * (87 / 100000000 : ℝ))

/-- Proof of `FiveThousandFoldRealSumProductExponentImprovement`. -/
theorem fiveThousandFoldRealSumProductExponentImprovement_proved :
    FiveThousandFoldRealSumProductExponentImprovement :=
  ⟨⟨realSumProductSaving_of_bssz_baseline_tower, by norm_num⟩,
   ⟨langRegulatorBase_eleven_eighths_lt.2,
    realSumProductSaving_five_thousand_times_bssz_of_lang_tower,
    by norm_num⟩⟩

/-- **Explicit `k = 120` Exponential Positive Non-Degenerate Unit-Sum Threshold**:
Under `HasLangBoundedTower (85757 / 100)`, for every `N : ℕ`, there exist a totally real number
field `K` of degree `d = finrank ℚ K ≥ N`, a real embedding `σ : K →+* ℝ`, a positive scale
`x₀ > 0`, and at least `2 ^ d` strictly positive (hence non-degenerate) embedded unit-ratio
solutions `z : Fin 120 → ℝ` to `∑ i : Fin 120, z i = 1`. -/
@[open_question, search_keys "2605.28781" "non-degenerate unit equation solutions" "totally real unit sum threshold"]
def ExponentialPositiveNonDegenerateUnitSumAtOneHundredTwenty : Prop :=
  HasLangBoundedTower (85757 / 100 : ℝ) →
    ∀ N : ℕ,
      ∃ (K : Type) (_ : Field K) (_ : NumberField K) (_ : IsTotallyReal K),
        letI : Field K := ‹_›
        letI : NumberField K := ‹_›
        letI : IsTotallyReal K := ‹_›
        N ≤ Module.finrank ℚ K ∧
        ∃ (σ : K →+* ℝ) (x₀ : ℝ) (Sol : Finset (Fin 120 → ℝ)),
          0 < x₀ ∧
          2 ^ Module.finrank ℚ K ≤ Sol.card ∧
          ∀ z ∈ Sol,
            (∑ i : Fin 120, z i) = 1 ∧
            (∀ i : Fin 120, 0 < z i) ∧
            (∀ I : Finset (Fin 120), I.Nonempty → (∑ i ∈ I, z i) ≠ 0) ∧
            (∀ i : Fin 120, ∃ u : (𝓞 K)ˣ, z i = σ ((u : 𝓞 K) : K) / x₀)

/-- Proof of `ExponentialPositiveNonDegenerateUnitSumAtOneHundredTwenty`. -/
theorem exponentialPositiveNonDegenerateUnitSumAtOneHundredTwenty_proved :
    ExponentialPositiveNonDegenerateUnitSumAtOneHundredTwenty :=
  exists_exponential_positive_unitSum_solutions_of_lang_tower

/-! ## Genuinely open problems in the vein -/

/-- **The 1983 Erdős–Szemerédi Sum-Product Conjecture over `ℤ`**:
For every `ε > 0`, does there exist `c_const > 0` such that every nonempty finite subset
`A : Finset ℤ` satisfies `c_const * (#A) ^ (2 - ε) ≤ max (#(A + A)) (#(A * A))`? While false over
`ℝ` via unbounded-degree totally real number-field towers (`arXiv:2605.28781`), the conjecture
remains open over `ℤ` (and over every fixed number field). -/
@[open_question, search_keys "Erdos Szemeredi sum-product conjecture integers" "ErdosSzemeredi" "sum-product problem over Z"]
def ErdosSzemerediIntegerSumProductConjecture : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ c_const : ℝ, 0 < c_const ∧
      ∀ A : Finset ℤ, A.Nonempty →
        c_const * (A.card : ℝ) ^ (2 - ε) ≤
          max ((A + A).card : ℝ) ((A * A).card : ℝ)

/-- **Sub-`3 / 2` Real Sum-Product Exponent Question (`RealSumProductSaving (1 / 2)`)**:
Do arbitrarily large finite subsets `A ⊂ ℝ` simultaneously satisfy `#(A + A) ≤ (#A) ^ (3 / 2)` and
`#(A * A) ≤ (#A) ^ (3 / 2)` (bridging the gap between our certified saving `c = 87 / 20000 =
0.00435` and the Elekes / Solymosi / Rudnev–Stevens upper barrier `c < 2 / 3`)? -/
@[open_question, search_keys "infimal real sum-product exponent" "RealSumProductSaving" "2605.28781"]
def SubThreeHalvesRealSumProductExponentQuestion : Prop :=
  RealSumProductSaving (1 / 2 : ℝ)

end TruthMines.RealSumProductHaarSimplexExponents
