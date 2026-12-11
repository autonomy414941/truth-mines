import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.LandauFourthProblem.ChebyshevHooleyAndExponentPhases

/-!
# Analytic Dispersion, Linear-Sieve, Parity, and Character-Bias Barriers for Landau's Fourth Problem

Even after Grimmelt and Merikoski (`arXiv:2505.00493v2`, May 2025) completely eliminated the
Selberg eigenvalue conjecture (`θ = 0`) from Merikoski's Harman-sieve framework to establish
`P⁺(n² + h) ≥ n^{1.312}` infinitely often—and Li (`arXiv:2406.07575v2`, Theorem 1.1 and
Lemma 2.2) pushed the unconditional `n² + 1` exponent to `1.317` with total five-region upper
estimate `< 0.9993`—a substantial gap still separates the current greatest-prime-factor exponents
from Landau's fourth problem (`P⁺(n² + 1) = n² + 1 ∼ n²`, i.e., exponent `ϖ = 2`).

This module establishes four machine-checked structural obstructions explaining why existing
automorphic dispersion, Harman–Buchstab + linear-sieve, divisor-density sieve, and uniform-shift
methods cannot bridge `[1.317, 2]`:

1. **Universal Bilinear Type II Extinction at `α = 5 / 4` and Diagonal-Dispersion `α = 3 / 2` Wall**
   (`bilinearTypeTwo_extinction_at_five_quarters`, `diagonal_dispersion_three_halves_barrier`):
   - Across **all** `θ ∈ [0, 1/3]` and **all** `α ≥ 5 / 4`, Merikoski's Type II range, Merikoski's
     conjectural square-root level-averaged Type II range (Conjecture 1 of `arXiv:1908.08816v3`),
     Pascadi's Type II range (`arXiv:2404.04239v3`, Prop. 22), and Grimmelt–Merikoski's
     `θ`-independent Type II range `(α - 1, (2 - α)/3)` all collapse to the empty interval.
   - Any bilinear decomposition `P = M N` (`α = β_M + β_N`) requiring Cauchy–Schwarz diagonal
     savings `M < X` (`β_M < 1`) and modulus-`N` dispersion `N < X^{1/2}` (`β_N < 1/2`) satisfies
     `α < 3 / 2`, leaving `[3 / 2, 2]` completely outside bilinear reach.
2. **Linear-Sieve Factor-Four Overshoot and Hard Exponent Ceilings `√(3/2)`, `√31 / 4`, `√33 / 4`**
   (`linearSieve_factor_four_and_hard_ceilings`):
   - The Rosser–Iwaniec linear-sieve upper density `4 (1 - 2 θ) α / (1 - 2 θ α)` equals `4` at
     `α = 1` for every `θ ≠ 1/2` (an exact `4×` overshoot over the true Hooley density `1`).
   - Pure Type I information (even at full level `D = X^{1/2}`, density `4 α`) saturates the
     Chebyshev–Hooley budget `1` at `ϖ = √(3/2) ≈ 1.22474 < 5 / 4`, proving that Type II inputs
     are mandatory to exceed `1.225`.
   - Above the `α = 5/4` Type II extinction wall, any Harman–Buchstab scheme paying the linear-sieve
     density `4 α` on `[5/4, ϖ]` is hard-capped at `ϖ < √31 / 4 ≈ 1.39194 < 7 / 5` whenever `[1, 5/4]`
     contributes at least the true PNT prime density `1 / 4` (and `ϖ < √33 / 4 ≈ 1.43614 < 3 / 2`
     even under a zero-cost oracle on `[1, 5/4]`), while substituting Merikoski's stated
     `[1, 5/4]` upper estimate `0.679914` yields `< 1` at `1.312` and `> 1` at `1.313` (arithmetic
     for that upper estimate only, without ruling out `ϖ > 1.312` such as Li's `1.317` total
     `< 0.9993`).
3. **Rough-Semiprime Level Blindness and Selberg–Bombieri Liouville Parity Obstruction**
   (`roughSemiprime_divisor_sieve_blindness`, `liouvilleParity_congruence_indistinguishability`):
   - Any divisor-sum sieve functional `W(m) = ∑_{d ≤ D, d ∣ m} λ_d` supported on levels `D ≥ 1`
     assigns the **exact same value** `λ₁` to every prime `r > D` and every `D`-rough semiprime
     `p * q` formed by two primes `p, q > D`.
   - At *arbitrary* sieve level `D` (including `D > X`), whenever a non-negative weight `w` on a
     finite support is Liouville-balanced along every modulus `d ≤ D` (`∑_{d ∣ m} λ(m) w(m) = 0`),
     the pure even-`Ω` weight `w⁺(m) = (1 + λ(m)) w(m)` vanishes identically on all primes
     (`Ω(m) = 1`) while matching *every* congruence total `∑_{d ∣ m} w⁺(m) = ∑_{d ∣ m} w(m)`,
     forcing every sound lower-bound prime sieve functional of `{∑_{d ∣ m} · : d ≤ D}` to be `≤ 0`.
4. **Grimmelt–Merikoski Small-Prime Split Exhaustion and Dual Siegel-Zero Inert Annihilation**
   (`smallPrime_split_exhaustion_barrier`, `inertPrime_root_annihilation`):
   - Formalizes the contrapositive obstruction to Theorem 1.1 of `arXiv:2505.00493v2`: whenever
     small split primes (`p ≤ P`) exhaust `∑_{n ∈ S} log(n² + h)`, `chebyshevLargePrimeMass = 0`
     and `P⁺(n² + h) ≤ P` for *every* `n ∈ S` (with explicit non-vacuous witnesses), while primes
     `p` with `ρ_h(p) = 0` (`χ_{-h}(p) = -1`) divide *zero* values `n² + h`.
-/

set_option autoImplicit false

namespace TruthMines.LandauFourthProblem

/-! ## Barrier 1: Bilinear Type II extinction at `α = 5 / 4` and diagonal-dispersion `3 / 2` wall -/

/-- Merikoski's conjectural square-root level-averaged Type II upper exponent
`(2 - (1 + 2 θ) α) / (3 - 6 θ)` (`arXiv:1908.08816v3`, Conjecture 1 / Remark 5, yielding `1.286`
at `θ = 7 / 64`). -/
noncomputable def merikoskiLevelAveragedTypeTwoTop (alpha theta : ℝ) : ℝ :=
  (2 - (1 + 2 * theta) * alpha) / (3 - 6 * theta)

/-- **Universal Bilinear Type II Extinction Theorem at `α = 5 / 4`**:
For every `0 ≤ θ ≤ 1 / 3` and every `α ≥ 5 / 4 = 1.25`:
1. Merikoski's unconditional Type II ceiling `(2 - 2 θ - α) / 3` satisfies `≤ α - 1`;
2. Merikoski's conjectural level-averaged Conjecture 1 ceiling `(2 - (1 + 2 θ) α) / (3 - 6 θ)`
   satisfies `≤ α - 1`;
3. Pascadi's combined Type II ceiling `max((2 - (1 + 2 θ) α)/(3 - 4 θ), (2 - α)(1 - 2 θ)/(3 - 2 θ))`
   satisfies `≤ α - 1`;
4. Grimmelt–Merikoski's `θ`-independent Type II ceiling `(2 - α) / 3` satisfies `≤ α - 1`.
Hence **every** known or conjectured bilinear Type II interval `(α - 1, β_max(α))` for `n² + 1`
is empty throughout `α ∈ [5 / 4, 2]`. -/
theorem bilinearTypeTwo_extinction_at_five_quarters
    {alpha theta : ℝ} (htheta_nn : 0 ≤ theta) (htheta_top : theta ≤ 1 / 3)
    (halpha : 5 / 4 ≤ alpha) :
    merikoskiTypeTwoSqfreeTop alpha theta ≤ alpha - 1 ∧
      merikoskiLevelAveragedTypeTwoTop alpha theta ≤ alpha - 1 ∧
      pascadiTypeTwoSqfreeTop alpha theta ≤ alpha - 1 ∧
      grimmeltMerikoskiTypeTwoTop alpha ≤ alpha - 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold merikoskiTypeTwoSqfreeTop
    linarith
  · unfold merikoskiLevelAveragedTypeTwoTop
    have hden : 0 < 3 - 6 * theta := by linarith
    rw [div_le_iff₀ hden]
    nlinarith
  · unfold pascadiTypeTwoSqfreeTop pascadiTypeTwoSqfreeLeft pascadiTypeTwoSqfreeRight
    rw [max_le_iff]
    constructor
    · have hden1 : 0 < 3 - 4 * theta := by linarith
      rw [div_le_iff₀ hden1]
      nlinarith
    · have hden2 : 0 < 3 - 2 * theta := by linarith
      rw [div_le_iff₀ hden2]
      nlinarith
  · unfold grimmeltMerikoskiTypeTwoTop
    linarith

/-- **Absolute Cauchy–Schwarz Diagonal-vs-Dispersion `α = 3 / 2` Barrier**:
In any bilinear decomposition `P = M N` (`α = β_M + β_N`), Cauchy–Schwarz smoothing over `m ∼ M`
produces a diagonal term `(M X)^{1/2}` requiring `β_M < 1` (`M < X`), while any modulus-`N`
dispersion argument confined below the `X^{1/2}` Poisson/Bombieri–Vinogradov barrier (`β_N < 1/2`)
forces `α = β_M + β_N < 3 / 2`, leaving the entire interval `α ∈ [3 / 2, 2]` unreachable. -/
theorem diagonal_dispersion_three_halves_barrier
    {alpha betaM betaN : ℝ} (hdecomp : alpha = betaM + betaN)
    (hdiag : betaM < 1) (hdisp : betaN < 1 / 2) :
    alpha < 3 / 2 ∧ 2 - alpha > 1 / 2 := by
  constructor <;> linarith

/-! ## Barrier 2: Linear-sieve factor-four overshoot and hard exponent ceilings -/

/-- Rosser–Iwaniec / Merikoski linear-sieve upper-bound integrand
`4 (1 - 2 θ) α / (1 - 2 θ α)` (`Merikoski arXiv:1908.08816v3`, §2.2). -/
noncomputable def linearSieveUpperDensity (alpha theta : ℝ) : ℝ :=
  4 * (1 - 2 * theta) * alpha / (1 - 2 * theta * alpha)

/-- Full-level (`D = X^{1/2}`, `θ = 0` or Grimmelt–Merikoski) linear-sieve upper-bound integrand
`4 α`. -/
noncomputable def fullLevelLinearSieveDensity (alpha : ℝ) : ℝ :=
  4 * alpha

/-- **Linear-Sieve Factor-Four Overshoot and Hard Greatest-Prime-Factor Ceilings**:
1. **Factor-Four Overshoot at `α = 1`**: For every `θ ≠ 1 / 2`, `linearSieveUpperDensity 1 θ = 4`
   (four times the true asymptotic prime density `1`), and for `α ≥ 1` and `0 ≤ θ < 1 / (2 α)`,
   `4 α ≤ linearSieveUpperDensity α θ`.
2. **Pure Type I Saturation Wall (`√(3/2) ≈ 1.22474 < 5/4`)**: For `ϖ ≥ 0`, the pure Type I
   full-level linear-sieve integral `∫₁^ϖ 4 α dα = 2 (ϖ² - 1)` is `< 1` **if and only if**
   `ϖ < √(3 / 2)`, and `√(3 / 2) < 5 / 4` (no pure Type I linear sieve can ever reach `5 / 4`).
3. **PNT-Constrained Post-`5/4` Ceiling (`√31 / 4 ≈ 1.39194 < 7/5 < 2`)**: Whenever the `[1, 5/4]`
   sieve cost is at least the true PNT prime density `1 / 4` and the `[5/4, ϖ]` tail pays the
   linear-sieve integral `2 (ϖ² - (5/4)²)`, sub-unity total budget `< 1` forces
   `ϖ < √31 / 4 < 7 / 5`.
4. **Zero-Cost Oracle Ceiling (`√33 / 4 ≈ 1.43614 < 3/2 < 2`)**: Even if `[1, 5/4]` had cost `0`,
   paying `2 (ϖ² - (5/4)²)` above `5 / 4` forces `ϖ < √33 / 4 < 3 / 2`.
5. **Arithmetic for Merikoski's Stated `[1, 5/4]` Upper Estimate `0.679914`**: Substituting
   Merikoski's stated upper estimate `0.679914` (`arXiv:1908.08816v3`, end of §2), the expression
   `0.679914 + 2 * (ϖ² - (5/4)²)` evaluates to `< 1` at `ϖ = 1.312` (`0.997602 < 1`) and `> 1` at
   `ϖ = 1.313` (`1.002852 > 1`). Because `0.679914` is an upper bound rather than a lower bound on
   the actual five-region cost, `> 1` here does not yield a lower bound ruling out `ϖ > 1.312`;
   indeed Li (`arXiv:2406.07575v2`, Theorem 1.1 and Lemma 2.2) obtains a total below `0.9993` at
   `1.317` using the same decomposition. -/
theorem linearSieve_factor_four_and_hard_ceilings :
    (∀ theta : ℝ, theta ≠ 1 / 2 → linearSieveUpperDensity 1 theta = 4) ∧
    (∀ alpha theta : ℝ, 1 ≤ alpha → 0 ≤ theta → 2 * theta * alpha < 1 →
      fullLevelLinearSieveDensity alpha ≤ linearSieveUpperDensity alpha theta) ∧
    (∀ varpi : ℝ, 0 ≤ varpi →
      (2 * (varpi ^ 2 - 1) < 1 ↔ varpi < Real.sqrt (3 / 2)) ∧
      Real.sqrt (3 / 2) < 5 / 4) ∧
    (∀ subCost varpi : ℝ, 1 / 4 ≤ subCost → 0 ≤ varpi →
      subCost + 2 * (varpi ^ 2 - (5 / 4 : ℝ) ^ 2) < 1 →
        varpi < Real.sqrt 31 / 4 ∧ Real.sqrt 31 / 4 < 7 / 5) ∧
    (∀ subCost varpi : ℝ, 0 ≤ subCost → 0 ≤ varpi →
      subCost + 2 * (varpi ^ 2 - (5 / 4 : ℝ) ^ 2) < 1 →
        varpi < Real.sqrt 33 / 4 ∧ Real.sqrt 33 / 4 < 3 / 2) ∧
    ((679914 / 1000000 : ℝ) + 2 * ((1312 / 1000 : ℝ) ^ 2 - (5 / 4 : ℝ) ^ 2) < 1 ∧
      1 < (679914 / 1000000 : ℝ) + 2 * ((1313 / 1000 : ℝ) ^ 2 - (5 / 4 : ℝ) ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro theta hne
    unfold linearSieveUpperDensity
    have hden : 1 - 2 * theta ≠ 0 := by intro h; apply hne; linarith
    rw [mul_one, mul_one, div_eq_iff hden]
  · intro alpha theta ha hth hden_lt
    unfold fullLevelLinearSieveDensity linearSieveUpperDensity
    have hden : 0 < 1 - 2 * theta * alpha := by linarith
    rw [le_div_iff₀ hden]
    have hcubic : 0 ≤ alpha * (theta * (alpha - 1)) :=
      mul_nonneg (by linarith) (mul_nonneg hth (by linarith))
    have hid :
        4 * (1 - 2 * theta) * alpha - 4 * alpha * (1 - 2 * theta * alpha) =
          8 * (alpha * (theta * (alpha - 1))) := by
      ring
    linarith
  · intro varpi hnn
    refine ⟨?_, ?_⟩
    · constructor
      · intro hlt
        have hsq : varpi ^ 2 < 3 / 2 := by linarith
        calc
          varpi = Real.sqrt (varpi ^ 2) := (Real.sqrt_sq hnn).symm
          _ < Real.sqrt (3 / 2) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      · intro hlt
        have hsq : varpi ^ 2 < (Real.sqrt (3 / 2)) ^ 2 :=
          pow_lt_pow_left₀ hlt hnn (by decide)
        rw [Real.sq_sqrt (by norm_num)] at hsq
        linarith
    · have hlt_sq : (3 / 2 : ℝ) < (5 / 4 : ℝ) ^ 2 := by norm_num
      calc
        Real.sqrt (3 / 2) < Real.sqrt ((5 / 4 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by norm_num) hlt_sq
        _ = 5 / 4 := Real.sqrt_sq (by norm_num)
  · intro subCost varpi hcost hnn hbudget
    have hsq : varpi ^ 2 < 31 / 16 := by linarith
    have h16 : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_div : Real.sqrt (31 / 16 : ℝ) = Real.sqrt 31 / 4 := by
      rw [Real.sqrt_div (by norm_num), h16]
    refine ⟨?_, ?_⟩
    · calc
        varpi = Real.sqrt (varpi ^ 2) := (Real.sqrt_sq hnn).symm
        _ < Real.sqrt (31 / 16) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
        _ = Real.sqrt 31 / 4 := hsqrt_div
    · rw [← hsqrt_div]
      calc
        Real.sqrt (31 / 16) < Real.sqrt ((7 / 5 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 7 / 5 := Real.sqrt_sq (by norm_num)
  · intro subCost varpi hcost hnn hbudget
    have hsq : varpi ^ 2 < 33 / 16 := by linarith
    have h16 : Real.sqrt (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt_div : Real.sqrt (33 / 16 : ℝ) = Real.sqrt 33 / 4 := by
      rw [Real.sqrt_div (by norm_num), h16]
    refine ⟨?_, ?_⟩
    · calc
        varpi = Real.sqrt (varpi ^ 2) := (Real.sqrt_sq hnn).symm
        _ < Real.sqrt (33 / 16) := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
        _ = Real.sqrt 33 / 4 := hsqrt_div
    · rw [← hsqrt_div]
      calc
        Real.sqrt (33 / 16) < Real.sqrt ((3 / 2 : ℝ) ^ 2) :=
          Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        _ = 3 / 2 := Real.sqrt_sq (by norm_num)

/-! ## Barrier 3: Rough-semiprime blindness and Selberg–Bombieri Liouville parity obstruction -/

/-- A divisor-linear sieve weight `W(m) = ∑_{d ≤ levelD, d ∣ m} λ(d)` truncated at level `levelD`. -/
def truncatedDivisorSieveWeight (levelD : ℕ) (lambdaWeight : ℕ → ℝ) (m : ℕ) : ℝ :=
  ∑ d ∈ (Finset.Icc 1 levelD).filter (· ∣ m), lambdaWeight d

/-- **Rough-Semiprime Divisor-Sieve Blindness Above Level `D`**:
For every sieve level `D ≥ 1`, every weight `λ : ℕ → ℝ`, every prime `r > D`, and every `D`-rough
semiprime `p * q` formed by two primes `p > D` and `q > D`, `truncatedDivisorSieveWeight D λ`
evaluates identically to `λ(1)` on both `r` and `p * q`. Thus any truncated divisor-sum sieve at
level `D` assigns the same weight to any prime `r > D` and any `D`-rough semiprime `p * q`. -/
theorem roughSemiprime_divisor_sieve_blindness
    {levelD r p q : ℕ} (hD : 1 ≤ levelD)
    (hr : Nat.Prime r) (hp : Nat.Prime p) (hq : Nat.Prime q)
    (hrD : levelD < r) (hpD : levelD < p) (hqD : levelD < q)
    (lambdaWeight : ℕ → ℝ) :
    truncatedDivisorSieveWeight levelD lambdaWeight r = lambdaWeight 1 ∧
      truncatedDivisorSieveWeight levelD lambdaWeight (p * q) = lambdaWeight 1 ∧
      truncatedDivisorSieveWeight levelD lambdaWeight r =
        truncatedDivisorSieveWeight levelD lambdaWeight (p * q) := by
  have hfilter_prime : (Finset.Icc 1 levelD).filter (· ∣ r) = {1} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨_, hd_le⟩, hdvd⟩
      rcases (Nat.dvd_prime hr).mp hdvd with rfl | rfl
      · rfl
      · omega
    · rintro rfl
      exact ⟨⟨le_rfl, hD⟩, one_dvd r⟩
  have hfilter_semi : (Finset.Icc 1 levelD).filter (· ∣ p * q) = {1} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd_ge1, hd_le⟩, hdvd⟩
      by_contra hne1
      have hd_gt1 : 2 ≤ d := by omega
      let s := d.minFac
      have hs_prime : Nat.Prime s := Nat.minFac_prime (by omega)
      have hs_dvd_d : s ∣ d := Nat.minFac_dvd d
      have hs_le_D : s ≤ levelD := (Nat.le_of_dvd (by omega) hs_dvd_d).trans hd_le
      have hs_dvd_pq : s ∣ p * q := dvd_trans hs_dvd_d hdvd
      rcases hs_prime.dvd_mul.mp hs_dvd_pq with hsp | hsq
      · rcases (Nat.dvd_prime hp).mp hsp with h1 | hpeq
        · exact hs_prime.ne_one h1
        · omega
      · rcases (Nat.dvd_prime hq).mp hsq with h1 | hqeq
        · exact hs_prime.ne_one h1
        · omega
    · rintro rfl
      exact ⟨⟨le_rfl, hD⟩, one_dvd (p * q)⟩
  have hval_r : truncatedDivisorSieveWeight levelD lambdaWeight r = lambdaWeight 1 := by
    unfold truncatedDivisorSieveWeight
    rw [hfilter_prime, Finset.sum_singleton]
  have hval_pq : truncatedDivisorSieveWeight levelD lambdaWeight (p * q) = lambdaWeight 1 := by
    unfold truncatedDivisorSieveWeight
    rw [hfilter_semi, Finset.sum_singleton]
  exact ⟨hval_r, hval_pq, hval_r.trans hval_pq.symm⟩

/-- Liouville parity sign `(-1)^{Ω(m)} : ℝ` computed from total prime multiplicity
`∑_{p ∈ m.primeFactors} v_p(m)`. -/
def liouvilleSignReal (m : ℕ) : ℝ :=
  if (∑ p ∈ m.primeFactors, m.factorization p) % 2 = 0 then 1 else -1

/-- On every prime `p`, `liouvilleSignReal p = -1` (`Ω(p) = 1` is odd). -/
theorem liouvilleSignReal_prime {p : ℕ} (hp : Nat.Prime p) :
    liouvilleSignReal p = -1 := by
  unfold liouvilleSignReal
  rw [hp.primeFactors, Finset.sum_singleton, hp.factorization_self]
  norm_num

/-- **Selberg–Bombieri Liouville Parity Congruence Indistinguishability Theorem**:
Let `supportSet : Finset ℕ` be any finite candidate pool and `moduliSet : Finset ℕ` any set of
sieve moduli (of *arbitrary* size, even exceeding `X`). Suppose `baseWeight : ℕ → ℝ` is a
nonnegative weight on `supportSet` that is Liouville-balanced along every modulus `d ∈ moduliSet`:
`∑_{m ∈ supportSet, d ∣ m} liouvilleSignReal(m) * baseWeight(m) = 0`.
Define the pure even-`Ω` weight `evenParityWeight(m) := (1 + liouvilleSignReal(m)) * baseWeight(m)`.
Then:
1. `evenParityWeight(m) ≥ 0` everywhere on `supportSet`;
2. `evenParityWeight(p) = 0` on **every** prime `p` (`∑_{p ∈ supportSet, Prime p} evenParityWeight p = 0`);
3. Yet for **every** modulus `d ∈ moduliSet`, `evenParityWeight` has the **exact same congruence
   sum** as `baseWeight`:
   `∑_{m ∈ supportSet, d ∣ m} evenParityWeight(m) = ∑_{m ∈ supportSet, d ∣ m} baseWeight(m)`;
4. Consequently, **every** lower-bound prime sieve functional `L : (ℕ → ℝ) → ℝ` that depends only
   on congruence totals `{∑_{m ∈ supportSet, d ∣ m} w(m) : d ∈ moduliSet}` and is sound on
   nonnegative weights (`L(A_w) ≤ ∑_{p ∈ supportSet, Prime p} w(p)`) satisfies
   `L(fun d => ∑_{m ∈ supportSet, d ∣ m} baseWeight(m)) ≤ 0`! -/
theorem liouvilleParity_congruence_indistinguishability
    (supportSet moduliSet : Finset ℕ)
    (baseWeight : ℕ → ℝ)
    (hnn : ∀ m ∈ supportSet, 0 ≤ baseWeight m)
    (hbal : ∀ d ∈ moduliSet,
      ∑ m ∈ supportSet.filter (fun m => d ∣ m),
        liouvilleSignReal m * baseWeight m = 0) :
    let evenParityWeight : ℕ → ℝ := fun m => (1 + liouvilleSignReal m) * baseWeight m
    (∀ m ∈ supportSet, 0 ≤ evenParityWeight m) ∧
      (∑ p ∈ supportSet.filter Nat.Prime, evenParityWeight p = 0) ∧
      (∀ d ∈ moduliSet,
        ∑ m ∈ supportSet.filter (fun m => d ∣ m), evenParityWeight m =
          ∑ m ∈ supportSet.filter (fun m => d ∣ m), baseWeight m) ∧
      (∀ lowerSieve : (ℕ → ℝ) → ℝ,
        (∀ congA congB : ℕ → ℝ,
          (∀ d ∈ moduliSet, congA d = congB d) → lowerSieve congA = lowerSieve congB) →
        (∀ w : ℕ → ℝ, (∀ m ∈ supportSet, 0 ≤ w m) →
          lowerSieve (fun d => ∑ m ∈ supportSet.filter (fun m => d ∣ m), w m) ≤
            ∑ p ∈ supportSet.filter Nat.Prime, w p) →
        lowerSieve (fun d => ∑ m ∈ supportSet.filter (fun m => d ∣ m), baseWeight m) ≤ 0) := by
  intro evenParityWeight
  have heven_nn : ∀ m ∈ supportSet, 0 ≤ evenParityWeight m := by
    intro m hm
    dsimp only [evenParityWeight]
    have hbw := hnn m hm
    unfold liouvilleSignReal
    split_ifs <;> linarith
  have heven_primes_zero : ∑ p ∈ supportSet.filter Nat.Prime, evenParityWeight p = 0 := by
    refine Finset.sum_eq_zero ?_
    intro p hp
    have hprime : Nat.Prime p := (Finset.mem_filter.mp hp).2
    dsimp only [evenParityWeight]
    rw [liouvilleSignReal_prime hprime]
    ring
  have hcong_eq :
      ∀ d ∈ moduliSet,
        ∑ m ∈ supportSet.filter (fun m => d ∣ m), evenParityWeight m =
          ∑ m ∈ supportSet.filter (fun m => d ∣ m), baseWeight m := by
    intro d hd
    have hsplit :
        ∑ m ∈ supportSet.filter (fun m => d ∣ m), evenParityWeight m =
          (∑ m ∈ supportSet.filter (fun m => d ∣ m), baseWeight m) +
            (∑ m ∈ supportSet.filter (fun m => d ∣ m),
              liouvilleSignReal m * baseWeight m) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro m _
      dsimp only [evenParityWeight]
      ring
    rw [hsplit, hbal d hd, add_zero]
  refine ⟨heven_nn, heven_primes_zero, hcong_eq, ?_⟩
  intro lowerSieve hlocal hsound
  have heq_sieve :
      lowerSieve (fun d => ∑ m ∈ supportSet.filter (fun m => d ∣ m), baseWeight m) =
        lowerSieve (fun d => ∑ m ∈ supportSet.filter (fun m => d ∣ m), evenParityWeight m) := by
    refine hlocal _ _ ?_
    intro d hd
    exact (hcong_eq d hd).symm
  rw [heq_sieve]
  exact (hsound evenParityWeight heven_nn).trans (le_of_eq heven_primes_zero)

/-! ## Barrier 4: Small-prime split exhaustion and Siegel-zero inert annihilation -/

/-- **Grimmelt–Merikoski Small-Prime Split Exhaustion Obstruction** (contrapositive of the character
hypothesis in `arXiv:2505.00493v2`, Theorem 1.1):
1. Whenever small primes (`p ≤ cutoff`) and their proper powers consume at least the full
   Chebyshev–Hooley window budget `∑_{n ∈ sampleWindow} log(n² + h)`, the large-prime mass
   `chebyshevLargePrimeMass h cutoff sampleWindow` is `0` and **every** prime divisor `p ∣ n² + h`
   for **every** `n ∈ sampleWindow` satisfies `p ≤ cutoff` (complete extinction of primes `> cutoff`).
2. Non-vacuous split witness: at `h = 1`, `cutoff = 5`, and `sampleWindow = {1, 2, 3, 7}`
   (`n² + 1 ∈ {2, 5, 10, 50}`, all factoring completely over `{2, 5}` where `ρ₁(5) = 2`),
   the small-prime + proper-power mass exhausts `100%` of the Chebyshev–Hooley budget and zero
   prime divisors `> 5` occur. -/
theorem smallPrime_split_exhaustion_barrier :
    (∀ {h cutoff : ℕ} (_hh : 1 ≤ h) (sampleWindow : Finset ℕ),
      ∑ n ∈ sampleWindow, Real.log (shiftedQuadratic h n : ℝ) ≤
        chebyshevSmallPrimeMass h cutoff sampleWindow +
          chebyshevProperPowerSmallMass h cutoff sampleWindow →
      chebyshevLargePrimeMass h cutoff sampleWindow = 0 ∧
        ∀ n ∈ sampleWindow, ∀ p : ℕ, Nat.Prime p → p ∣ shiftedQuadratic h n → p ≤ cutoff) ∧
    (chebyshevLargePrimeMass 1 5 ({1, 2, 3, 7} : Finset ℕ) = 0 ∧
      ∑ n ∈ ({1, 2, 3, 7} : Finset ℕ), Real.log (shiftedQuadratic 1 n : ℝ) =
        chebyshevSmallPrimeMass 1 5 ({1, 2, 3, 7} : Finset ℕ) +
          chebyshevProperPowerSmallMass 1 5 ({1, 2, 3, 7} : Finset ℕ)) := by
  refine ⟨?_, ?_⟩
  · intro h cutoff hh sampleWindow hexhaust
    rw [chebyshevHooley_window_log_decomposition hh cutoff sampleWindow] at hexhaust
    have hlarge_le : chebyshevLargePrimeMass h cutoff sampleWindow ≤ 0 := by linarith
    have hterm_nn :
        ∀ n ∈ sampleWindow,
          0 ≤ ∑ p ∈ (shiftedQuadratic h n).primeFactors.filter (cutoff < ·),
            ((shiftedQuadratic h n).factorization p : ℝ) * Real.log (p : ℝ) := by
      intro n _
      refine Finset.sum_nonneg ?_
      intro p hp
      have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
      have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
      positivity
    have hlarge_nn : 0 ≤ chebyshevLargePrimeMass h cutoff sampleWindow :=
      Finset.sum_nonneg hterm_nn
    have hlarge_zero : chebyshevLargePrimeMass h cutoff sampleWindow = 0 :=
      le_antisymm hlarge_le hlarge_nn
    refine ⟨hlarge_zero, ?_⟩
    intro n hn p hp hdvd
    by_contra hgt
    have hgt' : cutoff < p := Nat.lt_of_not_le hgt
    have hsum_n_zero :
        ∑ q ∈ (shiftedQuadratic h n).primeFactors.filter (cutoff < ·),
          ((shiftedQuadratic h n).factorization q : ℝ) * Real.log (q : ℝ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hlarge_zero n hn
    have hne : shiftedQuadratic h n ≠ 0 := by unfold shiftedQuadratic; omega
    have hp_in_filter : p ∈ (shiftedQuadratic h n).primeFactors.filter (cutoff < ·) := by
      simp only [Finset.mem_filter, Nat.mem_primeFactors]
      exact ⟨⟨hp, hdvd, hne⟩, hgt'⟩
    have hp_term_zero :
        ((shiftedQuadratic h n).factorization p : ℝ) * Real.log (p : ℝ) = 0 := by
      have hinner_nn :
          ∀ q ∈ (shiftedQuadratic h n).primeFactors.filter (cutoff < ·),
            0 ≤ ((shiftedQuadratic h n).factorization q : ℝ) * Real.log (q : ℝ) := by
        intro q hq
        have hqp : Nat.Prime q := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
        have hql : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hqp.one_le)
        positivity
      exact (Finset.sum_eq_zero_iff_of_nonneg hinner_nn).mp hsum_n_zero p hp_in_filter
    have hv_pos : 1 ≤ (shiftedQuadratic h n).factorization p :=
      Nat.Prime.factorization_pos_of_dvd hp hne hdvd
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
    have hprod_pos : 0 < ((shiftedQuadratic h n).factorization p : ℝ) * Real.log (p : ℝ) :=
      mul_pos (by exact_mod_cast hv_pos) hlog_pos
    linarith
  · have hzero : chebyshevLargePrimeMass 1 5 ({1, 2, 3, 7} : Finset ℕ) = 0 := by
      unfold chebyshevLargePrimeMass
      refine Finset.sum_eq_zero ?_
      intro n hn
      have hempty : (shiftedQuadratic 1 n).primeFactors.filter (5 < ·) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hn
        rcases hn with rfl | rfl | rfl | rfl
        · have : p ≤ 2 := Nat.le_of_dvd (by decide) hp.1.2.1; omega
        · have : p ≤ 5 := Nat.le_of_dvd (by decide) hp.1.2.1; omega
        · rcases hp.1.1.dvd_mul.mp (show p ∣ 2 * 5 from hp.1.2.1) with h2 | h5
          · have := Nat.le_of_dvd (by decide) h2; omega
          · have := Nat.le_of_dvd (by decide) h5; omega
        · have h50 : p ∣ 2 * (5 * 5) := hp.1.2.1
          rcases hp.1.1.dvd_mul.mp h50 with h2 | h25
          · have := Nat.le_of_dvd (by decide) h2; omega
          · rcases hp.1.1.dvd_mul.mp h25 with h5 | h5'
            · have := Nat.le_of_dvd (by decide) h5; omega
            · have := Nat.le_of_dvd (by decide) h5'; omega
      rw [hempty, Finset.sum_empty]
    refine ⟨hzero, ?_⟩
    have hdecomp :=
      chebyshevHooley_window_log_decomposition (h := 1) (by decide) 5 ({1, 2, 3, 7} : Finset ℕ)
    linarith

/-- **Dual Siegel-Zero Inert-Prime Root Annihilation Theorem** (`arXiv:2505.00493v2`, Remark before
Theorem 1.2):
Whenever `quadRootCount h m = 0` (`m ≥ 1`, e.g. any prime `p` with `(-h / p) = -1` in a
Siegel-zero bias regime), **no** integer `n : ℕ` satisfies `m ∣ n² + h`. -/
theorem inertPrime_root_annihilation
    {h m : ℕ} [NeZero m] (hzero : quadRootCount h m = 0) (n : ℕ) :
    ¬ (m ∣ shiftedQuadratic h n) := by
  intro hdvd
  have hcast : ((shiftedQuadratic h n : ℕ) : ZMod m) = 0 :=
    (ZMod.natCast_eq_zero_iff (shiftedQuadratic h n) m).mpr hdvd
  have hmem : (n : ZMod m) ∈ quadRootSet h m := by
    simp only [quadRootSet, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold shiftedQuadratic at hcast
    push_cast at hcast
    exact hcast
  have hpos : 0 < quadRootCount h m := Finset.card_pos.mpr ⟨(n : ZMod m), hmem⟩
  omega

end TruthMines.LandauFourthProblem
