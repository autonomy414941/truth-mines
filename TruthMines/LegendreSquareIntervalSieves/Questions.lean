import TruthMines.Frontier
import TruthMines.LegendreSquareIntervalSieves.Defs
import TruthMines.LegendreSquareIntervalSieves.DivisorScalingCeiling
import TruthMines.LegendreSquareIntervalSieves.SylvesterSchurAmplification
import TruthMines.LegendreSquareIntervalSieves.WeightedSieveBarrier
import TruthMines.LegendreSquareIntervalSieves.PrimorialPhaseTransition

/-!
# Named Questions and Frontier for Legendre's Conjecture and Square-Interval Sieves

Registers the open frontier targets for **Legendre's Conjecture** (1798; Landau's 1912 ICM
Problem #3) and `P_2` almost-primes between consecutive squares alongside four unconditional
pure-kernel reduction, amplification, phase-transition, and weighted-sieve barrier theorems in
`TruthMines.LegendreSquareIntervalSieves`:

* **Settled questions**:
  - `PrimorialSieveExactPhaseTransition`: translation-invariant primorial sifting refutes covering
    (`¬ PrimorialCoversLength n`, yielding a pure primorial-sieve proof of `LegendreConjectureAt n`)
    for every `1 ≤ n ≤ 42`, fails first at **`n = 43`** (`j(P(43)) = 90 > 86`), and fails
    permanently (`PrimorialCoversLength n`) for **every** `n ≥ 67`.
  - `SylvesterSchurSuperlinearLegendreAmplification`: every interval `(n^2, (n + 1)^2)` (`n ≥ 1`)
    contains an integer divisible by a prime `p > 2 * n`, and for every multiplier `K : ℕ` and
    `n ≥ max 16 (2 ^ (10 + 2 * K) + 1)`, `(n^2, (n + 1)^2)` contains an integer divisible by a
    prime `p > K * n`.
  - `CampbellDivisorScalingExtensionAndCeiling`: a 13-prime Pierpont-certified scaling ladder
    extends Campbell's Lemma 2.1 (`arXiv:2603.10356v2`, *J. Number Theory* 2026) `P_2` bound by
    `622×` in `n^2` to `1 ≤ n ≤ 78,802,782,088,716,054` (`n^2 > 6.209 × 10^33`) from the identical
    Sorenson–Webster and maximal prime-gap inputs `(N_0 = 7.05 · 10^13, X_max = 6.8 · 10^19,
    G = 1724)`, nearly saturating the continuous scaling ceiling `n ≥ 78,886,310,904,872,390`.
  - `LevelHalfWeightedLinearSieveBarrier`: at distribution level `θ ≤ 1 / 2`, every `P_2`-admissible
    non-negative additive weight profile `ψ` that is continuous on `[1 / k_1, θ]` and
    subinterval-integrable against the Jurkat–Richert upper sieve kernel—together with every
    jump-permitting subinterval-integrable Kuhn step weight `kuhnWeight uCut c`
    (`1 / 3 < uCut ≤ θ`, `c > 0`), and unconditionally every interior-cutoff Kuhn step weight
    (`1 / 3 < uCut < θ`, where `uCut = θ` is excluded due to the `1 / (θ - u)` endpoint
    divergence)—has Jurkat–Richert linear-sieve main term `≤ 0` across `0 < k_1 * θ ≤ 4`,
    contrasting with strict positivity `(3 / 2) * log 3 - log (12288 / 3125) > 0` at the cube
    distribution level `θ = 2 / 3`.
* **Open frontier questions**:
  - `LegendreConjectureQuestion`: existence of a prime in `(n^2, (n + 1)^2)` for every `n ≥ 1`.
  - `AlmostPrimeTwoBetweenSquaresQuestion`: existence of a `P_2` integer (`1 ≤ Ω(a) ≤ 2`) in
    `(n^2, (n + 1)^2)` for every `n ≥ 1` (strengthening Campbell's unconditional `Ω(a) ≤ 3`).
  - `ThreeHalfPowerPrimeDivisorLegendreQuestion`: existence of a prime factor `p > n^(3/2)`
    (`n^3 < p^2`) in `(n^2, (n + 1)^2)` for all sufficiently large `n` (beyond Jutila and
    Baker–Harman's exponent `< 3 / 2`).
-/

set_option autoImplicit false

namespace TruthMines.LegendreSquareIntervalSieves

open MeasureTheory

/-! ## Open frontier questions -/

/-- **Legendre's Conjecture (1798; Landau's 1912 ICM Problem #3)**:
For every integer `n ≥ 1`, there exists a prime `p` strictly between `n^2` and `(n + 1)^2`. -/
@[open_question, search_keys "Legendre conjecture" "prime between consecutive squares" "Landau problems" "A014085"]
def LegendreConjectureQuestion : Prop :=
  LegendreConjecture

/-- **Two-Almost-Primes (`P_2`) Between Consecutive Squares**:
For every integer `n ≥ 1`, `(n^2, (n + 1)^2)` contains an integer `a` with `Ω(a) ≤ 2`
(strengthening Campbell's unconditional `P_3` theorem, `arXiv:2603.10356v2`, and bypassing the
level-`1/2` continuous and interior-Kuhn weighted linear-sieve barriers
`weightedSieveMainTerm_nonpos_le_half` and `kuhn_weightedSieveMainTerm_nonpos_le_half`). -/
@[open_question, search_keys "almost primes between consecutive squares" "P_2 between consecutive squares" "2603.10356" "2501.18048"]
def AlmostPrimeTwoBetweenSquaresQuestion : Prop :=
  ∀ n : ℕ, 1 ≤ n → AlmostPrimeInSquareInterval 2 n

/-- **Greatest Prime Factor Exceeding `n^(3/2)` in Legendre Intervals**:
Does there exist `N₀ : ℕ` such that for every `n ≥ N₀`, `(n^2, (n + 1)^2)` contains an integer `a`
divisible by a prime `p` with `n ^ 3 < p ^ 2` (`P^+((n^2, (n + 1)^2)) > n^(3/2)`, strengthening
`exists_prime_dvd_gt_mul_of_ge` and current exponential-sum bounds `p > x^0.738 = n^1.476`)? -/
@[open_question, search_keys "largest prime factor between consecutive squares" "greatest prime factor short intervals" "Jutila largest prime factor" "Baker Harman largest prime factor"]
def ThreeHalfPowerPrimeDivisorLegendreQuestion : Prop :=
  ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
    ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ n ^ 3 < p ^ 2

/-! ## Settled questions -/

/-- **Exact Phase Transition of Translation-Invariant Primorial Sifting**:
`PrimorialCoversLength n` fails for every `1 ≤ n ≤ 42`, holds first at `n = 43`, and holds
permanently for every `n ≥ 67`. -/
@[open_question, search_keys "Jacobsthal function primorial" "A048670" "Legendre conjecture primorial sieve"]
def PrimorialSieveExactPhaseTransition : Prop :=
  (∀ n : ℕ, 1 ≤ n → n ≤ 42 → ¬ PrimorialCoversLength n) ∧
  PrimorialCoversLength 43 ∧
  (∀ n : ℕ, 67 ≤ n → PrimorialCoversLength n)

theorem primorialSieveExactPhaseTransition_proved :
    PrimorialSieveExactPhaseTransition :=
  ⟨fun _ hn1 hn42 => not_primorialCoversLength_of_le_42 hn1 hn42,
   exact_first_primorial_covering.1,
   fun _ hn67 => primorialCoversLength_of_ge_67 hn67⟩

/-- **Sylvester–Schur and Superlinear Greatest-Prime-Factor Amplification on `(n^2, (n + 1)^2)`**:
Every Legendre interval `(n^2, (n + 1)^2)` (`n ≥ 1`) contains an integer divisible by a prime
`p > 2 * n`, and for every `K : ℕ` and `n ≥ max 16 (2 ^ (10 + 2 * K) + 1)` contains an integer
divisible by a prime `p > K * n`. -/
@[open_question, search_keys "Sylvester Schur theorem consecutive squares" "largest prime factor between consecutive squares" "Legendre conjecture"]
def SylvesterSchurSuperlinearLegendreAmplification : Prop :=
  (∀ n : ℕ, 1 ≤ n →
    ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ 2 * n < p) ∧
  (∀ K n : ℕ, max 16 (2 ^ (10 + 2 * K) + 1) ≤ n →
    ∃ a : ℕ, n ^ 2 < a ∧ a < (n + 1) ^ 2 ∧ ∃ p : ℕ, p.Prime ∧ p ∣ a ∧ K * n < p)

theorem sylvesterSchurSuperlinearLegendreAmplification_proved :
    SylvesterSchurSuperlinearLegendreAmplification :=
  ⟨fun _ hn => exists_prime_dvd_gt_two_mul hn,
   fun K _ hn => exists_prime_dvd_gt_mul_of_ge K hn⟩

/-- **`622×` Extension and Continuous Ceiling of Campbell's Prime-Divisor Scaling Lemma**:
From the identical Sorenson–Webster (`N_0 = 7.05 · 10^13`) and maximal prime-gap
(`X_max = 6.8 · 10^19, G = 1724`) inputs of Campbell (2026, `arXiv:2603.10356v2`, Lemma 2.1),
every interval `(n^2, (n + 1)^2)` for `1 ≤ n ≤ 78,802,782,088,716,054` contains a `P_2` integer,
while no divisor `d` satisfies continuous single-window scaling for `n ≥ 78,886,310,904,872,390`. -/
@[open_question, search_keys "2603.10356" "almost primes between consecutive squares" "Sorenson Webster Legendre" "maximal prime gap 1724"]
def CampbellDivisorScalingExtensionAndCeiling : Prop :=
  (∀ n : ℕ,
    (∀ m : ℕ, 1 ≤ m → m ≤ 70500000000000 → LegendreConjectureAt m) →
    MaximalPrimeGapBound 68000000000000000000 1724 →
    1 ≤ n → n ≤ 78802782088716054 →
    AlmostPrimeInSquareInterval 2 n) ∧
  (∀ d n : ℕ, 78886310904872390 ≤ n → d * 1724 < 2 * n + 1 →
    ¬ ((n + 1) ^ 2 ≤ d * 68000000000000000000))

theorem campbellDivisorScalingExtensionAndCeiling_proved :
    CampbellDivisorScalingExtensionAndCeiling :=
  ⟨fun _ hsw hgap hn1 hnhi => almostPrimeTwo_of_campbell_inputs hsw hgap hn1 hnhi,
   fun _ _ hn hlen => campbell_window_no_continuous_scaling hn hlen⟩

/-- **Level-`1/2` Jurkat–Richert Weighted Linear-Sieve Barrier (Continuous & Interior-Kuhn Profiles)
and Cube Dichotomy**:
At distribution level `θ ≤ 1 / 2` across `0 < k_1 * θ ≤ 4`:
1. Every non-negative `P_2`-admissible additive weight profile `ψ` that is continuous on
   `[1 / k_1, θ]` and subinterval-integrable against `F (k_1 * (θ - u)) / u` has nonpositive
   Jurkat–Richert linear-sieve main term `≤ 0`.
2. Permitting the jump discontinuity at `uCut`, every subinterval-integrable Kuhn step weight
   `kuhnWeight uCut c` (`1 / 3 < uCut ≤ θ`, `c > 0`)—and unconditionally every interior Kuhn cutoff
   `1 / 3 < uCut < θ` whenever `F` is continuous on `(0, ∞)` (including `jrUpperExplicit eGamma`)—has
   nonpositive main term `≤ 0`.
3. By contrast, at the cube distribution level `θ = 2 / 3`, Richert's parameters `(k_1, k_2) = (6, 5 / 2)`
   achieve strict positivity across `3 / 2 ≤ e^γ ≤ 9 / 5`. -/
@[open_question, search_keys "Jurkat Richert weighted sieve" "Richert P_2 weighted sieve" "2501.18048" "2603.10356" "distribution level 1/2"]
def LevelHalfWeightedLinearSieveBarrier : Prop :=
  (∀ (eGamma θ k₁ lam : ℝ) (F f ψ : ℝ → ℝ),
    JurkatRichertEnvelope eGamma F f →
    IsPTwoAdmissibleWeight k₁ θ lam ψ →
    0 < k₁ → 0 < θ → θ ≤ 1 / 2 → 1 / k₁ ≤ θ → k₁ * θ ≤ 4 → 0 < lam →
    ContinuousOn ψ (Set.Icc (1 / k₁) θ) →
    IntervalIntegrable (fun u => ψ u * F (k₁ * (θ - u)) / u) volume
      (1 / k₁) (max (1 / k₁) (θ - 1 / k₁)) →
    IntervalIntegrable (fun u => ψ u * F (k₁ * (θ - u)) / u) volume
      (max (1 / k₁) (θ - 1 / k₁)) θ →
    weightedSieveMainTerm eGamma F f θ k₁ lam ψ ≤ 0) ∧
  (∀ (eGamma θ k₁ uCut c : ℝ) (F f : ℝ → ℝ),
    JurkatRichertEnvelope eGamma F f →
    0 < k₁ → 0 < θ → θ ≤ 1 / 2 → 1 / k₁ ≤ θ → k₁ * θ ≤ 4 → 0 < c →
    (1 : ℝ) / 3 < uCut → uCut ≤ θ →
    IntervalIntegrable (fun u => kuhnWeight uCut c u * F (k₁ * (θ - u)) / u) volume
      (1 / k₁) (max (1 / k₁) (θ - 1 / k₁)) →
    IntervalIntegrable (fun u => kuhnWeight uCut c u * F (k₁ * (θ - u)) / u) volume
      (max (1 / k₁) (θ - 1 / k₁)) θ →
    weightedSieveMainTerm eGamma F f θ k₁ c (kuhnWeight uCut c) ≤ 0) ∧
  (∀ (eGamma θ k₁ uCut c : ℝ) (F f : ℝ → ℝ),
    JurkatRichertEnvelope eGamma F f →
    ContinuousOn F (Set.Ioi 0) →
    0 < k₁ → 0 < θ → θ ≤ 1 / 2 → 1 / k₁ ≤ θ → k₁ * θ ≤ 4 → 0 < c →
    (1 : ℝ) / 3 < uCut → uCut < θ →
    IntervalIntegrable (fun u => kuhnWeight uCut c u * F (k₁ * (θ - u)) / u) volume (1 / k₁) θ ∧
    weightedSieveMainTerm eGamma F f θ k₁ c (kuhnWeight uCut c) ≤ 0) ∧
  (∀ eGamma : ℝ, (3 : ℝ) / 2 ≤ eGamma → eGamma ≤ 9 / 5 →
    0 < weightedSieveMainTerm eGamma (jrUpperExplicit eGamma) (jrLowerExplicit eGamma)
      (2 / 3) 6 (3 - 5 / 2) (richertWeight (5 / 2)))

theorem levelHalfWeightedLinearSieveBarrier_proved :
    LevelHalfWeightedLinearSieveBarrier :=
  ⟨fun _ _ _ _ _ _ _ hJR hAdm hk₁ hθ_pos hθ_half hlo hs4 hlam hcont hIm hIt =>
    weightedSieveMainTerm_nonpos_le_half hJR hAdm hk₁ hθ_pos hθ_half hlo hs4 hlam hcont hIm hIt,
   fun _ _ _ _ _ _ _ hJR hk₁ hθ_pos hθ_half hlo hs4 hc hClo hChi hIm hIt =>
    kuhn_weightedSieveMainTerm_nonpos_le_half hJR hk₁ hθ_pos hθ_half hlo hs4 hc hClo hChi hIm hIt,
   fun _ _ _ _ _ _ _ hJR hFc hk₁ hθ_pos hθ_half hlo hs4 hc hClo hClt =>
    kuhn_interior_weightedSieveMainTerm_nonpos_le_half hJR hFc hk₁ hθ_pos hθ_half hlo hs4 hc hClo hClt,
   fun _ hlo hhi => richert_cube_level_two_thirds_pos hlo hhi⟩

end TruthMines.LegendreSquareIntervalSieves
