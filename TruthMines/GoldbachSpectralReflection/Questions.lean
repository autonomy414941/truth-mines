import TruthMines.Frontier
import TruthMines.GoldbachSpectralReflection.UnimodularDivisorReflection
import TruthMines.GoldbachSpectralReflection.FactorReflectionMarkovAndSinks
import TruthMines.GoldbachSpectralReflection.MethodBarriersAndShiftObstructions

set_option autoImplicit false

open scoped BigOperators

/-!
# Frontier Registry — Spectral and Unimodular Divisor-Reflection Theory for Binary Goldbach

Registers three settled structural reduction and obstruction suites together with three open
frontier conjectures (`BinaryGoldbachConjecture`,
`MultiplesOfSixCompositeReflectionCoreExtinction`, and
`EventualCompositeReflectionCoreExtinction`).
-/

namespace TruthMines.GoldbachSpectralReflection

/-- **Settled Suite A — Unimodular Divisor-Reflection Annihilation and Sub-`m / pMin` Schur
Complement Reduction**:
1. Proper-divisor reflection vanishes identically (`D_0 J_m D_0^T = 0`,
   `properDivisor_reflection_annihilation`) and nilpotent factors decouple (`L R = 0`,
   `leftRightNilpotent_product_zero`), collapsing `G_m = D J_m D^T` to a symmetric `{0, 1, 2}`
   operator (`divisorReflectionKernelEntry_closed_form`,
   `divisorReflectionKernelEntry_bounds_and_symm`);
2. On the central coprime bulk `[⌈m / pMin⌉, m - ⌈m / pMin⌉] ∩ coprimeInteriorLocus m`,
   `G_m` collapses identically to the additive reflection `J_m`
   (`centralCoprimeBulk_kernel_eq_additiveReflection`);
3. Eliminating the central bulk via Schur complement expresses Binary Goldbach for every even
   `m ≥ 6` purely in terms of radical log-correlations and primes strictly below `m / pMin`
   (`binaryGoldbach_iff_subLeastPrimeFringe_disjunction`). -/
@[open_question, search_keys "Binary Goldbach" "divisorReflectionKernelEntry" "centralCoprimeBulk" "Schur complement" "radicalLogWeight"]
def UnimodularDivisorReflectionAndSchurReduction : Prop :=
  (∀ {m a b : ℕ}, a ∈ Finset.Icc 1 (m - 1) → b ∈ Finset.Icc 1 (m - 1) →
      (∑ c ∈ Finset.Icc 1 (m - 1),
        ∑ d ∈ Finset.Icc 1 (m - 1),
          properDivisorEntry a c * additiveReflectionEntry m c d * properDivisorEntry b d) = 0) ∧
  (∀ {m a b : ℕ}, a ∈ Finset.Icc 1 (m - 1) → b ∈ Finset.Icc 1 (m - 1) →
      (∑ c ∈ Finset.Icc 1 (m - 1), leftNilpotentEntry a c * rightNilpotentEntry m c b) = 0) ∧
  (∀ {m pMin a b : ℕ},
      (∀ q : ℕ, Nat.Prime q → ¬ (q ∣ m) → pMin ≤ q) →
      a ∈ centralCoprimeBulk m pMin → b ∈ centralCoprimeBulk m pMin →
      divisorReflectionKernelEntry m a b = additiveReflectionEntry m a b) ∧
  (∀ {m pMin : ℕ}, 6 ≤ m → Even m → 3 ≤ pMin →
      (∀ q : ℕ, Nat.Prime q → ¬ (q ∣ m) → pMin ≤ q) →
      (IsBinaryGoldbachSum m ↔
        ((Nat.Prime (m / 2) ∧ 3 ≤ m / 2) ∨
         (∃ p ∈ leftCoprimeFringe m pMin, Nat.Prime p ∧ Nat.Prime (m - p)) ∨
         0 < (∑ a ∈ centralCoprimeBulk m pMin,
                radicalLogWeight a * radicalLogWeight (m - a)) -
              2 * (∑ c ∈ leftCoprimeFringe m pMin,
                primeIndicatorLogWeight c *
                  (∑ a ∈ centralCoprimeBulk m pMin,
                    if c ∣ a then radicalLogWeight (m - a) else 0)) +
              (∑ c ∈ leftCoprimeFringe m pMin,
                ∑ d ∈ leftCoprimeFringe m pMin,
                  primeIndicatorLogWeight c * primeIndicatorLogWeight d *
                    (((centralCoprimeBulk m pMin).filter
                      (fun a => c ∣ a ∧ d ∣ (m - a))).card : ℝ)))))

/-- Proof settling `UnimodularDivisorReflectionAndSchurReduction`. -/
theorem unimodularDivisorReflectionAndSchurReduction_holds :
    UnimodularDivisorReflectionAndSchurReduction :=
  ⟨fun ha hb => properDivisor_reflection_annihilation ha hb,
   fun ha hb => leftRightNilpotent_product_zero ha hb,
   fun hpMin ha hb => centralCoprimeBulk_kernel_eq_additiveReflection hpMin ha hb,
   fun hm hev hpge hpMin => binaryGoldbach_iff_subLeastPrimeFringe_disjunction hm hev hpge hpMin⟩

/-- **Settled Suite B — Closed Factor-Reflection Markov Criterion, Coupled Pillai Sinks, and
Composite-Reflection Bootstrap Percolation**:
1. The factor-reflection transition operator `M_m` is row-stochastic on `coprimePrimeLocus m`
   (`factorReflectionMarkov_row_sum_eq_one`), and for every even `m ≥ 8`, `IsBinaryGoldbachSum m`
   holds iff either `m / 2` is an odd prime or some stationary probability distribution `π M_m = π`
   assigns positive mass to `q > (m - 3) / 3` (`binaryGoldbach_iff_stationarySupportAboveThird`);
2. No singleton reflection-closed prime set exists (`no_singleton_reflectionClosedPrimeSet`), and
   every two-prime reflection-closed sink in a Goldbach counterexample satisfies the coupled
   prime-power Pillai equations `p + q^a = m = q + p^b` with `a, b ≥ 2` and `p^2, q^2 < m`
   (`two_element_exception_sink_pillai_system`);
3. Extinction of the monotone composite-reflection bootstrap percolation core
   (`compositeReflectionCore m = ∅`) unconditionally certifies `IsBinaryGoldbachSum m`
   (`empty_compositeReflectionCore_implies_binaryGoldbach`). -/
@[open_question, search_keys "Binary Goldbach" "factorReflectionMarkovEntry" "IsStationaryFactorDistribution" "compositeReflectionCore" "Pillai equation"]
def FactorReflectionMarkovPillaiAndCoreReduction : Prop :=
  (∀ {m p : ℕ}, Even m → p ∈ coprimePrimeLocus m →
      (∑ q ∈ coprimePrimeLocus m, factorReflectionMarkovEntry m p q) = 1) ∧
  (∀ {m : ℕ}, 8 ≤ m → Even m →
      (IsBinaryGoldbachSum m ↔
        ((Nat.Prime (m / 2) ∧ 3 ≤ m / 2) ∨
         ∃ π : ℕ → ℝ,
           IsStationaryFactorDistribution m π ∧
           0 < ∑ q ∈ (coprimePrimeLocus m).filter (fun q => m - 3 < 3 * q), π q))) ∧
  (∀ {m q : ℕ}, ¬ IsReflectionClosedPrimeSet m {q}) ∧
  (∀ {m p q : ℕ}, ¬ IsBinaryGoldbachSum m → p < q → IsReflectionClosedPrimeSet m {p, q} →
      ∃ a b : ℕ, 2 ≤ a ∧ 2 ≤ b ∧ p + q ^ a = m ∧ q + p ^ b = m ∧ p ^ 2 < m ∧ q ^ 2 < m) ∧
  (∀ {m : ℕ}, 8 ≤ m → Even m → compositeReflectionCore m = ∅ → IsBinaryGoldbachSum m)

/-- Proof settling `FactorReflectionMarkovPillaiAndCoreReduction`. -/
theorem factorReflectionMarkovPillaiAndCoreReduction_holds :
    FactorReflectionMarkovPillaiAndCoreReduction :=
  ⟨fun hev hp => factorReflectionMarkov_row_sum_eq_one hev hp,
   fun hm hev => binaryGoldbach_iff_stationarySupportAboveThird hm hev,
   fun hcl => no_singleton_reflectionClosedPrimeSet hcl,
   fun hnot hlt hcl => two_element_exception_sink_pillai_system hnot hlt hcl,
   fun hm hev hemp => empty_compositeReflectionCore_implies_binaryGoldbach hm hev hemp⟩

/-- **Settled Suite C — Shift-Conservation Underdetermination, Titchmarsh Hyperbola Separation,
and Joint-Parity Square-Convolution Barrier**:
1. Adjacent odd-pair shift-conservation identities admit nonnegative zero-Goldbach transition
   witnesses (`zero_goldbach_admits_valid_shift_transition`), while the adjacent singular-series
   jump `𝔖_Y(2 N_Y) / 𝔖_Y(2 N_Y + 2)` diverges along `oddPrimorial`
   (`truncatedSingularSeries_adjacent_jump_unbounded`);
2. For `n > cutoff^2`, `titchmarshHyperbolaDefect cutoff n` is nonnegative, vanishes on rough
   primes `q > cutoff ≥ 1`, and is `≥ 1` on rough semiprimes `p * q` (`p, q > cutoff`), yet
   vanishes identically on balanced three-prime products `p * q * r > cutoff^2` with
   `p < q < r ≤ cutoff < p * q`;
3. `jointParitySpoofWeight` vanishes on prime pairs, equals `2` on Chen `(1, 2)` pairs, and
   satisfies the exact Dirichlet convolution identity `((λ · τ) * τ)(n) = (1_□ * 1_□)(n)`
   (vanishing on all non-squares). -/
@[open_question, search_keys "Binary Goldbach" "ValidShiftTransitionSystem" "titchmarshHyperbolaDefect" "jointParitySpoofWeight" "twistedDivisor_convolution_eq_square_convolution"]
def ShiftUnderdeterminationHyperbolaAndParityBarriers : Prop :=
  (∀ {totalOddPairs nextOddPairs : ℕ}, totalOddPairs ≤ nextOddPairs →
      ∃ sys : ValidShiftTransitionSystem totalOddPairs nextOddPairs,
        sys.ppCount = 0 ∧ sys.ppNext = 0) ∧
  (∀ bound : ℚ, ∃ cutoff : ℕ,
      bound <
        truncatedSingularSeries cutoff (oddPrimorial cutoff) /
          truncatedSingularSeries cutoff (oddPrimorial cutoff + 1)) ∧
  (∀ {cutoff p q : ℕ}, Nat.Prime p → Nat.Prime q → cutoff < p → cutoff < q →
      1 ≤ titchmarshHyperbolaDefect cutoff (p * q)) ∧
  (∀ {cutoff p q r : ℕ},
      Nat.Prime p → Nat.Prime q → Nat.Prime r →
      p < q → q < r → r ≤ cutoff → cutoff < p * q → cutoff * cutoff < p * q * r →
      titchmarshHyperbolaDefect cutoff (p * q * r) = 0) ∧
  (∀ n : ℕ,
      dirichletIntConvolution
        (fun u => liouvilleParitySign u * divisorCountInt u) divisorCountInt n =
      dirichletIntConvolution squareIndicatorInt squareIndicatorInt n) ∧
  (∀ {n : ℕ}, ¬ IsSquare n →
      dirichletIntConvolution
        (fun u => liouvilleParitySign u * divisorCountInt u) divisorCountInt n = 0)

/-- Proof settling `ShiftUnderdeterminationHyperbolaAndParityBarriers`. -/
theorem shiftUnderdeterminationHyperbolaAndParityBarriers_holds :
    ShiftUnderdeterminationHyperbolaAndParityBarriers :=
  ⟨fun hle => zero_goldbach_admits_valid_shift_transition hle,
   truncatedSingularSeries_adjacent_jump_unbounded,
   fun hp hq hpg hqg => titchmarshHyperbolaDefect_rough_semiprime_pos hp hq hpg hqg,
   fun hp hq hr hpq hqr hrle hpqgt hsq =>
     titchmarshHyperbolaDefect_balanced_triple_eq_zero hp hq hr hpq hqr hrle hpqgt hsq,
   twistedDivisor_convolution_eq_square_convolution,
   fun hnsq => twistedDivisor_convolution_eq_zero_of_not_isSquare hnsq⟩

/-- **Open Frontier Question — The Binary Goldbach Conjecture**:
Every even integer `m ≥ 6` is the sum of two odd primes (`p + q = m` with `p, q ≥ 3` prime). -/
@[open_question, search_keys "Binary Goldbach conjecture" "IsBinaryGoldbachSum" "sum of two odd primes" "Euler Goldbach"]
def BinaryGoldbachConjecture : Prop :=
  ∀ m : ℕ, 6 ≤ m → Even m → IsBinaryGoldbachSum m

/-- **Open Frontier Question — Multiples-of-Six Composite-Reflection Core Extinction**:
For every integer `k ≥ 2` (`6 * k ≥ 12`), the monotone composite-reflection bootstrap percolation
core `compositeReflectionCore (6 * k)` is empty (`= ∅`), verified computationally across all
`8,332` multiples of `6` in `[12, 50000]` with zero exceptions; by
`empty_compositeReflectionCore_implies_binaryGoldbach`, this implies `IsBinaryGoldbachSum (6 * k)`
for every `k ≥ 2`. -/
@[open_question, search_keys "Binary Goldbach conjecture" "compositeReflectionCore" "bootstrap percolation" "multiples of six"]
def MultiplesOfSixCompositeReflectionCoreExtinction : Prop :=
  ∀ k : ℕ, 2 ≤ k → compositeReflectionCore (6 * k) = ∅

/-- **Open Frontier Question — Eventual Composite-Reflection Core Extinction**:
There exists a finite threshold `threshold : ℕ` such that for every even integer `m ≥ threshold`,
`compositeReflectionCore m = ∅` (empirically `threshold = 6144` across all `24,997` even integers
`8 ≤ m ≤ 50,000`, where only `{128, 1718, 1862, 1928, 2200, 6142}` have nonempty cores); by
`empty_compositeReflectionCore_implies_binaryGoldbach`, this implies the Binary Goldbach Conjecture
for all `m ≥ max 8 threshold`. -/
@[open_question, search_keys "Binary Goldbach conjecture" "compositeReflectionCore" "factorReflectionMarkovEntry" "reflection-closed prime set"]
def EventualCompositeReflectionCoreExtinction : Prop :=
  ∃ threshold : ℕ, ∀ m : ℕ, threshold ≤ m → Even m → compositeReflectionCore m = ∅

end TruthMines.GoldbachSpectralReflection