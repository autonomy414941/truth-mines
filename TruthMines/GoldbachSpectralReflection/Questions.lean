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
`MultiplesOf6CompositeReflectionCoreExtinction`, and
`EventualCompositeReflectionCoreExtinction`).
-/

namespace TruthMines.GoldbachSpectralReflection

/-- **Settled Suite A — Unimodular Divisor-Reflection Annihilation, Schur Complement, and Genuine
Sub-Threshold Reductions**:
1. Proper-divisor reflection vanishes identically (`D_0 J_m D_0^T = 0`,
   `properDivisor_reflection_annihilation`) and nilpotent factors decouple (`L R = 0`,
   `leftRightNilpotent_product_zero`), collapsing `G_m = D J_m D^T` to a symmetric `{0, 1, 2}`
   operator (`divisorReflectionKernelEntry_closed_form`,
   `divisorReflectionKernelEntry_bounds_and_symm`);
2. On the central coprime bulk `[⌈m / pMin⌉, m - ⌈m / pMin⌉] ∩ coprimeInteriorLocus m`,
   `G_m` collapses identically to the additive reflection `J_m`
   (`centralCoprimeBulk_kernel_eq_additiveReflection`);
3. Trial-division reflection (`binaryGoldbach_iff_sqrtOddPrimeWindow_sieve`) reduces
   `IsBinaryGoldbachSum m` exclusively to primes in `sqrtOddPrimeWindow m` (`3 ≤ r ≤ ⌊√(m - 3)⌋`),
   and genuine sub-fringe reduction (`binaryGoldbach_iff_trueSubFringe_reduction`) eliminates
   `Nat.Prime (m - p)`, `Nat.Prime (m / 2)`, and `radicalLogWeight` (`a.primeFactors`), querying
   only primes in `sqrtOddPrimeWindow m` (`≤ ⌊√(m - 3)⌋`) and `subFringePrimes m pMin`
   (`< m / pMin`). -/
@[open_question, search_keys "Binary Goldbach" "divisorReflectionKernelEntry" "centralCoprimeBulk" "subFringePrimes" "trueSubFringePrimeLog"]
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
  (∀ {m : ℕ}, 6 ≤ m → Even m →
      (IsBinaryGoldbachSum m ↔
        ∃ a ∈ Finset.Icc 3 (m / 2),
          Odd a ∧
          (∀ r ∈ sqrtOddPrimeWindow m, r * r ≤ a → ¬ (r ∣ a)) ∧
          (∀ r ∈ sqrtOddPrimeWindow m, r * r ≤ m - a → ¬ (r ∣ (m - a))))) ∧
  (∀ {m pMin : ℕ}, 6 ≤ m → Even m → 3 ≤ pMin →
      (∀ q : ℕ, Nat.Prime q → ¬ (q ∣ m) → pMin ≤ q) →
      (IsBinaryGoldbachSum m ↔
        ((Odd (m / 2) ∧ 3 ≤ m / 2 ∧
            ∀ r ∈ sqrtOddPrimeWindow m, r * r ≤ m / 2 → ¬ (r ∣ (m / 2))) ∨
         (∃ p ∈ subFringePrimes m pMin,
            ∀ q ∈ subFringePrimes m pMin, ¬ (q ∣ (m - p))) ∨
         0 < ∑ a ∈ centralCoprimeBulk m pMin,
                trueSubFringePrimeLog m pMin a * trueSubFringePrimeLog m pMin (m - a))))

/-- Proof settling `UnimodularDivisorReflectionAndSchurReduction`. -/
theorem unimodularDivisorReflectionAndSchurReduction_holds :
    UnimodularDivisorReflectionAndSchurReduction :=
  ⟨fun ha hb => properDivisor_reflection_annihilation ha hb,
   fun ha hb => leftRightNilpotent_product_zero ha hb,
   fun hpMin ha hb => centralCoprimeBulk_kernel_eq_additiveReflection hpMin ha hb,
   fun hm hev => binaryGoldbach_iff_sqrtOddPrimeWindow_sieve hm hev,
   fun hm hev hpge hpMin => binaryGoldbach_iff_trueSubFringe_reduction hm hev hpge hpMin⟩

/-- **Settled Suite B — Closed Factor-Reflection Markov Criterion, Coupled Pillai Sinks, and
Composite-Reflection Bootstrap Percolation Sufficiency**:
1. The factor-reflection transition operator `M_m` is row-stochastic on `coprimePrimeLocus m`
   (`factorReflectionMarkov_row_sum_eq_one`), and for every even `m ≥ 8`, `IsBinaryGoldbachSum m`
   holds iff either `m / 2` is an odd prime or some stationary probability distribution `π M_m = π`
   assigns positive mass to `q > (m - 3) / 3` (`binaryGoldbach_iff_stationarySupportAboveThird`;
   proving existence of such positive stationary mass above `(m - 3) / 3` remains equivalent to the
   open Goldbach problem);
2. No singleton reflection-closed prime set exists (`no_singleton_reflectionClosedPrimeSet`), and
   every two-prime reflection-closed sink in a Goldbach counterexample satisfies the coupled
   prime-power Pillai equations `p + q^a = m = q + p^b` with `a, b ≥ 2` and `p^2, q^2 < m`
   (`two_element_exception_sink_pillai_system`);
3. Extinction of the monotone composite-reflection bootstrap percolation core
   (`compositeReflectionCore m = ∅`) provides a sufficient condition for `IsBinaryGoldbachSum m`
   (`empty_compositeReflectionCore_implies_binaryGoldbach`), whose general validity is registered
   below as an open frontier problem. -/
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

/-- **Settled Suite C — Prime-Marginal-Preserving Shift Obstruction, Titchmarsh Hyperbola
Separation, and Joint-Parity Square-Convolution Identity**:
1. Along every `n = 105 * m + 3` (`m ≥ 1`), the explicit odd subset
   `S = initialOddSubset (oddPrimeMarginal (2 * n))` retains the exact true odd-prime marginals and
   satisfies Qazaqzeh–Rawashdeh Lemma 2.4 equations (2)–(3) on all three levels
   `2(n - 1), 2n, 2(n + 1)` with `(3, 2x - 3) ∈ K_S(2x)`, while achieving **zero Goldbach pairs**
   (`G_S = 0` on all three levels) and `(R_1, R_2, R_3, R_4) = (0, 0, 0, 1)` (`R_3 ≠ R_4`,
   `qr_primeMarginal_preserving_shift_obstruction`), and the adjacent singular-series ratio
   `𝔖_Y(2 N_Y) / 𝔖_Y(2 N_Y + 2)` diverges along `oddPrimorial`
   (`truncatedSingularSeries_adjacent_jump_unbounded`);
2. For `n > cutoff^2`, `titchmarshHyperbolaDefect cutoff n` is nonnegative, vanishes on rough
   primes `q > cutoff ≥ 1`, and is `≥ 1` on rough semiprimes `p * q` (`p, q > cutoff`), yet
   vanishes identically on balanced three-prime products `p * q * r > cutoff^2` with
   `p < q < r ≤ cutoff < p * q`;
3. `jointParitySpoofWeight` vanishes on prime pairs, equals `2` on Chen `(1, 2)` pairs, is not
   Chen-supported (`jointParitySpoofWeight 3 81 = 2` with `Ω(81) = 4`), and satisfies the exact
   finite Dirichlet convolution identity `((λ · τ) * τ)(n) = (1_□ * 1_□)(n)` (vanishing on all
   non-squares). -/
@[open_question, search_keys "Binary Goldbach" "qr_primeMarginal_preserving_shift_obstruction" "titchmarshHyperbolaDefect" "jointParitySpoofWeight" "twistedDivisor_convolution_eq_square_convolution"]
def ShiftUnderdeterminationHyperbolaAndParityBarriers : Prop :=
  (∀ {m : ℕ}, 1 ≤ m →
      let n := 105 * m + 3
      let S := initialOddSubset (oddPrimeMarginal (2 * n))
      (∀ x ∈ ({n - 1, n, n + 1} : Finset ℕ),
        ((oddAntidiagonalFirsts (2 * x)).filter (· ∈ S)).card = oddPrimeMarginal (2 * x) ∧
        qrPairCountG (2 * x) S + qrPairCountH (2 * x) S = oddPrimeMarginal (2 * x) ∧
        qrPairCountD (2 * x) S + qrPairCountK (2 * x) S = (x - 2) - oddPrimeMarginal (2 * x) ∧
        3 ∈ S ∧ (2 * x - 3) ∉ S ∧ qrPairCountG (2 * x) S = 0) ∧
      qrShiftR1 n S = 0 ∧ qrShiftR2 n S = 0 ∧ qrShiftR3 n S = 0 ∧ qrShiftR4 n S = 1) ∧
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
  (Nat.Prime 3 ∧ bigOmegaCount 81 = 4 ∧ jointParitySpoofWeight 3 81 = 2) ∧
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
  ⟨fun hm => qr_primeMarginal_preserving_shift_obstruction hm,
   truncatedSingularSeries_adjacent_jump_unbounded,
   fun hp hq hpg hqg => titchmarshHyperbolaDefect_rough_semiprime_pos hp hq hpg hqg,
   fun hp hq hr hpq hqr hrle hpqgt hsq =>
     titchmarshHyperbolaDefect_balanced_triple_eq_zero hp hq hr hpq hqr hrle hpqgt hsq,
   jointParitySpoofWeight_3_81_nonChen_witness,
   twistedDivisor_convolution_eq_square_convolution,
   fun hnsq => twistedDivisor_convolution_eq_zero_of_not_isSquare hnsq⟩

/-- **Open Frontier Question — The Binary Goldbach Conjecture**:
Every even integer `m ≥ 6` is the sum of two odd primes (`p + q = m` with `p, q ≥ 3` prime). -/
@[open_question, search_keys "Binary Goldbach conjecture" "IsBinaryGoldbachSum" "sum of two odd primes" "Euler Goldbach"]
def BinaryGoldbachConjecture : Prop :=
  ∀ m : ℕ, 6 ≤ m → Even m → IsBinaryGoldbachSum m

set_option maxRecDepth 20000 in
/-- Concrete machine-checked odd prime-power collision witness `(p, q, a, b) = (3, 13, 7, 3)`
satisfying the coupled exponential Pillai equations `3 + 13 ^ 3 = 2200 = 13 + 3 ^ 7`
(`3 ^ 7 - 3 = 2184 = 13 ^ 3 - 13`), together with an explicit odd Goldbach decomposition
`47 + 2153 = 2200` showing that `m = 2200` is itself a binary Goldbach sum. -/
theorem pillai_odd_prime_power_collision_example :
    Nat.Prime 3 ∧ Nat.Prime 13 ∧
    3 + 13 ^ 3 = 2200 ∧ 13 + 3 ^ 7 = 2200 ∧
    Nat.Prime 47 ∧ Nat.Prime 2153 ∧ 47 + 2153 = 2200 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- **Open Frontier Question — Multiples-of-Six Composite-Reflection Core Extinction**:
For every integer `k ≥ 2` (`6 * k ≥ 12`), the monotone composite-reflection bootstrap percolation
core `compositeReflectionCore (6 * k)` is empty (`= ∅`); by
`empty_compositeReflectionCore_implies_binaryGoldbach`, this sufficient hypothesis would imply
`IsBinaryGoldbachSum (6 * k)` for every `k ≥ 2`. -/
@[open_question, search_keys "Binary Goldbach conjecture" "compositeReflectionCore" "bootstrap percolation" "multiples of six"]
def MultiplesOf6CompositeReflectionCoreExtinction : Prop :=
  ∀ k : ℕ, 2 ≤ k → compositeReflectionCore (6 * k) = ∅

/-- **Open Frontier Question — Eventual Composite-Reflection Core Extinction**:
There exists a finite threshold `threshold : ℕ` such that for every even integer `m ≥ threshold`,
`compositeReflectionCore m = ∅`; by
`empty_compositeReflectionCore_implies_binaryGoldbach`, this sufficient hypothesis would imply the
Binary Goldbach Conjecture for all `m ≥ max 8 threshold`. -/
@[open_question, search_keys "Binary Goldbach conjecture" "compositeReflectionCore" "factorReflectionMarkovEntry" "reflection-closed prime set"]
def EventualCompositeReflectionCoreExtinction : Prop :=
  ∃ threshold : ℕ, ∀ m : ℕ, threshold ≤ m → Even m → compositeReflectionCore m = ∅

end TruthMines.GoldbachSpectralReflection
