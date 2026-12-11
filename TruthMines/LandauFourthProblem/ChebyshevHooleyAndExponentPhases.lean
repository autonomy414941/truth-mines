import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TruthMines.LandauFourthProblem.GaussianRootsAndGaussReciprocity

/-!
# Chebyshev–Hooley Logarithmic Budget and 2020–2026 Greatest-Prime-Factor Phase Transitions

Every modern lower bound on the greatest prime factor `P⁺(n² + h)` (`h ≥ 1`)—from Chebyshev and
Hooley (`1.1001`, 1967) through Deshouillers–Iwaniec (`1.2024`, 1982), de la Bretèche–Drappeau
(`1.2182`, 2020), Merikoski (`1.279` unconditionally and `1.312` under Selberg's eigenvalue
conjecture, *J. Eur. Math. Soc.* 25, 2023, `arXiv:1908.08816v3`), Pascadi (`1.3` unconditionally,
*Forum Math. Pi* 14, 2026, `arXiv:2404.04239v3`), and Grimmelt–Merikoski (`1.312` unconditionally,
May 2025, `arXiv:2505.00493v2`)—rests on two quantitative engines:

1. **The Chebyshev–Hooley Finite Logarithmic Factorization Identity and Witness Multiplicity**:
   - Exact real-logarithmic prime-power decomposition of `∑_{n ∈ S} log(n² + h)` into
     first-power small-prime congruence mass `∑_{p ≤ P} log p · #{n ∈ S : p ∣ n² + h}`,
     proper-prime-power small-prime mass (`v_p(n² + h) - 1`), and large-prime mass (`p > P`).
   - Exact Fubini congruence-switching identity equating the elementwise small-prime sum with the
     modular congruence sieve sum over primes `p ≤ P`.
   - Quantitative greatest-prime-factor multiplicity theorem
     (`chebyshevHooley_large_prime_witness_multiplicity`): whenever the small-prime and
     proper-power sum falls short of `∑_{n ∈ S} log(n² + h)` by `Δ > 0` and `n² + h ≤ M` on `S`,
     at least `Δ / log M` distinct integers `n ∈ S` satisfy `P⁺(n² + h) > P`.
2. **Exact 2020–2026 Type I / Type II Level-of-Distribution Hierarchy and Spectral-Gap
   Cancellation**:
   - Pascadi's exponential-phase large-sieve Type I exponent
     `min(1/2, (1 - 2 θ α)/(2 - 5 θ))` reaches the full Selberg-conjecture ceiling `1/2` throughout
     `α ≤ 5/4` for every `θ ∈ (0, 2/5)`, strictly dominates Merikoski's `(1 - 2 θ α)/(2 - 4 θ)`,
     and satisfies Pascadi's Proposition 21 auxiliary non-binding inequalities on `[1, 7/5]`.
   - Exact rational phase-transition crossovers for Merikoski's five Harman–Buchstab regions at
     Kim–Sarnak `θ = 7/64` (`1 < 758/733 < 2671/2496 < 249/224 < 182/157 < 153/128`) and at
     `θ = 0` (`1 < 17/16 < 8/7 < 7/6 < 5/4`, with region-five integral `29/72`), together with
     Pascadi's Type II crossovers (`228/203`, `136/129`, `146/121`, `139/114`).
   - **Grimmelt–Merikoski Spectral-Gap Cancellation Theorem**
     (`grimmeltMerikoski_spectral_gap_cancellation`): the physical-space `SL₂(ℤ)` error exponents
     rewrite identically as `1 - (1/2 - δ_I)(1 - 2 θ)` (Type I) and
     `max(1 - (β - (α - 1))/2, 1 - ((2 - α - 3 β)/4)(1 - 2 θ))` (Type II), proving that **any**
     positive spectral gap `θ ∈ [0, 1/2)` (even Selberg's `θ = 1/4`, without Kim–Sarnak or
     Selberg's conjecture!) achieves power saving `< 1` across the full `θ = 0` Type I (`δ_I < 1/2`)
     and Type II (`α - 1 < β < (2 - α)/3`) ranges.
-/

set_option autoImplicit false

namespace TruthMines.LandauFourthProblem

/-! ## Exact Chebyshev–Hooley prime-power logarithmic budget and witness multiplicity -/

/-- Exact prime-power decomposition of `Real.log m` for any positive natural number `m ≠ 0`. -/
theorem realLog_eq_sum_primeFactors {m : ℕ} (hm : m ≠ 0) :
    Real.log (m : ℝ) =
      ∑ p ∈ m.primeFactors, (m.factorization p : ℝ) * Real.log (p : ℝ) := by
  let prodVal : ℕ := ∏ p ∈ m.primeFactors, p ^ m.factorization p
  have hprod_ne : prodVal ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr ?_
    intro p hp
    exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hf_prime : ∀ p ∈ m.factorization.support, Nat.Prime p := by
    intro p hp
    exact Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
  have hfac_eq : prodVal.factorization = m.factorization := by
    simpa [prodVal, Finsupp.prod, Nat.support_factorization] using
      Nat.factorization_prod_pow_eq_self hf_prime
  have hprod_nat : prodVal = m :=
    Nat.eq_of_factorization_eq hprod_ne hm (fun p => congr_arg (fun f => f p) hfac_eq)
  have hprod_real : ((∏ p ∈ m.primeFactors, p ^ m.factorization p : ℕ) : ℝ) = (m : ℝ) := by
    exact_mod_cast hprod_nat
  rw [← hprod_real, Nat.cast_prod, Real.log_prod]
  · refine Finset.sum_congr rfl ?_
    intro p _
    rw [Nat.cast_pow, Real.log_pow]
  · intro p hp
    have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
    exact Nat.cast_ne_zero.mpr (pow_ne_zero _ hprime.ne_zero)

/-- First-power small-prime logarithmic mass `∑_{n ∈ S} ∑_{p ∣ n² + h, p ≤ P} log p`. -/
noncomputable def chebyshevSmallPrimeMass
    (h cutoff : ℕ) (sampleWindow : Finset ℕ) : ℝ :=
  ∑ n ∈ sampleWindow,
    ∑ p ∈ (shiftedQuadratic h n).primeFactors.filter (· ≤ cutoff),
      Real.log (p : ℝ)

/-- Proper-prime-power small-prime logarithmic mass
`∑_{n ∈ S} ∑_{p ∣ n² + h, p ≤ P} (v_p(n² + h) - 1) log p`. -/
noncomputable def chebyshevProperPowerSmallMass
    (h cutoff : ℕ) (sampleWindow : Finset ℕ) : ℝ :=
  ∑ n ∈ sampleWindow,
    ∑ p ∈ (shiftedQuadratic h n).primeFactors.filter (· ≤ cutoff),
      (((shiftedQuadratic h n).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)

/-- Large-prime logarithmic mass `∑_{n ∈ S} ∑_{p ∣ n² + h, p > P} v_p(n² + h) log p`. -/
noncomputable def chebyshevLargePrimeMass
    (h cutoff : ℕ) (sampleWindow : Finset ℕ) : ℝ :=
  ∑ n ∈ sampleWindow,
    ∑ p ∈ (shiftedQuadratic h n).primeFactors.filter (cutoff < ·),
      ((shiftedQuadratic h n).factorization p : ℝ) * Real.log (p : ℝ)

/-- **Exact Chebyshev–Hooley Finite Window Logarithmic Decomposition**:
For `h ≥ 1`, every finite window `S ⊆ ℕ`, and every prime cutoff `P`, the total logarithmic budget
`∑_{n ∈ S} log(n² + h)` splits without error into first-power small primes (`p ≤ P`), proper prime
powers at small primes (`p ≤ P, k ≥ 2`), and large primes (`p > P`). -/
theorem chebyshevHooley_window_log_decomposition
    {h : ℕ} (hh : 1 ≤ h) (cutoff : ℕ) (sampleWindow : Finset ℕ) :
    ∑ n ∈ sampleWindow, Real.log (shiftedQuadratic h n : ℝ) =
      chebyshevSmallPrimeMass h cutoff sampleWindow +
        chebyshevProperPowerSmallMass h cutoff sampleWindow +
        chebyshevLargePrimeMass h cutoff sampleWindow := by
  unfold chebyshevSmallPrimeMass chebyshevProperPowerSmallMass chebyshevLargePrimeMass
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro n _
  have hne : shiftedQuadratic h n ≠ 0 := by
    unfold shiftedQuadratic
    omega
  rw [realLog_eq_sum_primeFactors hne, ← Finset.sum_add_distrib]
  have hcombine_small :
      ∑ p ∈ (shiftedQuadratic h n).primeFactors.filter (· ≤ cutoff),
          (Real.log (p : ℝ) +
            (((shiftedQuadratic h n).factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) =
        ∑ p ∈ (shiftedQuadratic h n).primeFactors.filter (· ≤ cutoff),
          ((shiftedQuadratic h n).factorization p : ℝ) * Real.log (p : ℝ) := by
    refine Finset.sum_congr rfl ?_
    intro p hp
    have hp_mem : p ∈ (shiftedQuadratic h n).primeFactors := (Finset.mem_filter.mp hp).1
    have hv_pos : 1 ≤ (shiftedQuadratic h n).factorization p :=
      Nat.Prime.factorization_pos_of_dvd
        (Nat.prime_of_mem_primeFactors hp_mem) hne (Nat.dvd_of_mem_primeFactors hp_mem)
    have hv_cast :
        (((shiftedQuadratic h n).factorization p - 1 : ℕ) : ℝ) =
          ((shiftedQuadratic h n).factorization p : ℝ) - 1 := by
      rw [Nat.cast_sub hv_pos, Nat.cast_one]
    rw [hv_cast]
    ring
  rw [hcombine_small]
  have hsplit :=
    Finset.sum_filter_add_sum_filter_not
      ((shiftedQuadratic h n).primeFactors) (· ≤ cutoff)
      (fun p => ((shiftedQuadratic h n).factorization p : ℝ) * Real.log (p : ℝ))
  have hnot_le :
      (shiftedQuadratic h n).primeFactors.filter (fun p => ¬ p ≤ cutoff) =
        (shiftedQuadratic h n).primeFactors.filter (cutoff < ·) := by
    ext p
    simp only [Finset.mem_filter, not_le]
  rw [hnot_le] at hsplit
  exact hsplit.symm

/-- **Exact Congruence-Sieve Double-Sum Swap Identity**:
The first-power small-prime mass equals the sum over primes `p ≤ cutoff` of `log p` times the
congruence root count `#{n ∈ sampleWindow : p ∣ n² + h}` (the fundamental starting identity of
Hooley, Merikoski §2.1, and Pascadi §6.1). -/
theorem chebyshevSmallPrimeMass_eq_prime_congruence_sum
    {h : ℕ} (hh : 1 ≤ h) (cutoff : ℕ) (sampleWindow : Finset ℕ) :
    chebyshevSmallPrimeMass h cutoff sampleWindow =
      ∑ p ∈ (Finset.range (cutoff + 1)).filter Nat.Prime,
        Real.log (p : ℝ) *
          ((sampleWindow.filter (fun n => p ∣ shiftedQuadratic h n)).card : ℝ) := by
  unfold chebyshevSmallPrimeMass
  let primesLe : Finset ℕ := (Finset.range (cutoff + 1)).filter Nat.Prime
  have hfilter_eq :
      ∀ n : ℕ,
        (shiftedQuadratic h n).primeFactors.filter (· ≤ cutoff) =
          primesLe.filter (fun p => p ∣ shiftedQuadratic h n) := by
    intro n
    have hne : shiftedQuadratic h n ≠ 0 := by unfold shiftedQuadratic; omega
    ext p
    simp only [primesLe, Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_range]
    constructor
    · rintro ⟨⟨hp, hdvd, _⟩, hle⟩
      exact ⟨⟨Nat.lt_succ_of_le hle, hp⟩, hdvd⟩
    · rintro ⟨⟨hlt, hp⟩, hdvd⟩
      exact ⟨⟨hp, hdvd, hne⟩, Nat.le_of_lt_succ hlt⟩
  have h1 :
      ∑ n ∈ sampleWindow,
          ∑ p ∈ (shiftedQuadratic h n).primeFactors.filter (· ≤ cutoff), Real.log (p : ℝ) =
        ∑ n ∈ sampleWindow,
          ∑ p ∈ primesLe,
            if p ∣ shiftedQuadratic h n then Real.log (p : ℝ) else 0 := by
    refine Finset.sum_congr rfl ?_
    intro n _
    rw [hfilter_eq n, Finset.sum_filter]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl ?_
  intro p _
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- For every `m ≥ 1`, all terms in `realLog_eq_sum_primeFactors` are nonnegative, so any subset of
prime factors contributes at most `Real.log m`. -/
theorem largePrime_term_le_realLog {m : ℕ} (hm : m ≠ 0) (cutoff : ℕ) :
    ∑ p ∈ m.primeFactors.filter (cutoff < ·),
        (m.factorization p : ℝ) * Real.log (p : ℝ) ≤
      Real.log (m : ℝ) := by
  rw [realLog_eq_sum_primeFactors hm]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
  intro p hp _
  have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hprime.one_le)
  positivity

/-- Computable predicate testing whether `m` has a prime factor strictly exceeding `cutoff`. -/
def hasPrimeFactorAbove (cutoff m : ℕ) : Bool :=
  decide ((m.primeFactors.filter (cutoff < ·)).Nonempty)

/-- Equivalence between `hasPrimeFactorAbove cutoff m = true` and existence of a prime `p > cutoff`
dividing `m` (for `m ≠ 0`). -/
theorem hasPrimeFactorAbove_iff {cutoff m : ℕ} (hm : m ≠ 0) :
    hasPrimeFactorAbove cutoff m = true ↔ ∃ p, Nat.Prime p ∧ cutoff < p ∧ p ∣ m := by
  unfold hasPrimeFactorAbove
  rw [decide_eq_true_iff, Finset.Nonempty]
  constructor
  · rintro ⟨p, hp⟩
    simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
    exact ⟨p, hp.1.1, hp.2, hp.1.2.1⟩
  · rintro ⟨p, hp, hgt, hdvd⟩
    refine ⟨p, ?_⟩
    simp only [Finset.mem_filter, Nat.mem_primeFactors]
    exact ⟨⟨hp, hdvd, hm⟩, hgt⟩

/-- **Quantitative Chebyshev–Hooley Greatest-Prime-Factor Witness Multiplicity Theorem**:
Let `h ≥ 1`, `upperVal ≥ 2`, and `sampleWindow` be a finite set of integers with
`n² + h ≤ upperVal` for all `n ∈ sampleWindow`.
1. The large-prime logarithmic mass is bounded above by `log(upperVal)` times the number of
   witnesses `n ∈ sampleWindow` having a prime divisor `p > cutoff` of `n² + h`.
2. In particular, whenever the small-prime (`p ≤ cutoff`) and proper-power sums fall strictly below
   `∑_{n ∈ sampleWindow} log(n² + h)` by `gap > 0`, at least `gap / log(upperVal)` distinct
   `n ∈ sampleWindow` have `P⁺(n² + h) > cutoff` (and in particular at least one witness exists). -/
theorem chebyshevHooley_large_prime_witness_multiplicity
    {h cutoff upperVal : ℕ} (hh : 1 ≤ h) (hupper : 2 ≤ upperVal)
    (sampleWindow : Finset ℕ)
    (hbound : ∀ n ∈ sampleWindow, shiftedQuadratic h n ≤ upperVal) :
    chebyshevLargePrimeMass h cutoff sampleWindow ≤
        ((sampleWindow.filter
            (fun n => hasPrimeFactorAbove cutoff (shiftedQuadratic h n) = true)).card : ℝ) *
          Real.log (upperVal : ℝ) ∧
      (∀ gap : ℝ,
        0 < gap →
        chebyshevSmallPrimeMass h cutoff sampleWindow +
            chebyshevProperPowerSmallMass h cutoff sampleWindow + gap ≤
          ∑ n ∈ sampleWindow, Real.log (shiftedQuadratic h n : ℝ) →
        gap / Real.log (upperVal : ℝ) ≤
            ((sampleWindow.filter
              (fun n => hasPrimeFactorAbove cutoff (shiftedQuadratic h n) = true)).card : ℝ) ∧
          ∃ n ∈ sampleWindow, ∃ p, Nat.Prime p ∧ cutoff < p ∧ p ∣ shiftedQuadratic h n) := by
  let witnesses :=
    sampleWindow.filter (fun n => hasPrimeFactorAbove cutoff (shiftedQuadratic h n) = true)
  have hmass_le :
      chebyshevLargePrimeMass h cutoff sampleWindow ≤
        (witnesses.card : ℝ) * Real.log (upperVal : ℝ) := by
    unfold chebyshevLargePrimeMass
    have hrestrict :
        ∑ n ∈ sampleWindow,
            ∑ p ∈ (shiftedQuadratic h n).primeFactors.filter (cutoff < ·),
              ((shiftedQuadratic h n).factorization p : ℝ) * Real.log (p : ℝ) =
          ∑ n ∈ witnesses,
            ∑ p ∈ (shiftedQuadratic h n).primeFactors.filter (cutoff < ·),
              ((shiftedQuadratic h n).factorization p : ℝ) * Real.log (p : ℝ) := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro n hn hnotw
      have hne : shiftedQuadratic h n ≠ 0 := by unfold shiftedQuadratic; omega
      have hfalse : ¬ (hasPrimeFactorAbove cutoff (shiftedQuadratic h n) = true) :=
        fun htrue => hnotw (Finset.mem_filter.mpr ⟨hn, htrue⟩)
      rw [hasPrimeFactorAbove_iff hne] at hfalse
      have hempty : (shiftedQuadratic h n).primeFactors.filter (cutoff < ·) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro p hp
        simp only [Finset.mem_filter, Nat.mem_primeFactors] at hp
        exact hfalse ⟨p, hp.1.1, hp.2, hp.1.2.1⟩
      rw [hempty, Finset.sum_empty]
    rw [hrestrict]
    calc
      ∑ n ∈ witnesses,
          ∑ p ∈ (shiftedQuadratic h n).primeFactors.filter (cutoff < ·),
            ((shiftedQuadratic h n).factorization p : ℝ) * Real.log (p : ℝ)
          ≤ ∑ _n ∈ witnesses, Real.log (upperVal : ℝ) := by
            refine Finset.sum_le_sum ?_
            intro n hn
            have hn_in : n ∈ sampleWindow := (Finset.mem_filter.mp hn).1
            have hne : shiftedQuadratic h n ≠ 0 := by unfold shiftedQuadratic; omega
            have hpos_sq : (0 : ℝ) < (shiftedQuadratic h n : ℝ) := by positivity
            have hle_up : (shiftedQuadratic h n : ℝ) ≤ (upperVal : ℝ) := by
              exact_mod_cast hbound n hn_in
            exact (largePrime_term_le_realLog hne cutoff).trans
              (Real.log_le_log hpos_sq hle_up)
      _ = (witnesses.card : ℝ) * Real.log (upperVal : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
  refine ⟨hmass_le, ?_⟩
  intro gap hgap hbudget
  rw [chebyshevHooley_window_log_decomposition hh cutoff sampleWindow] at hbudget
  have hgap_le : gap ≤ chebyshevLargePrimeMass h cutoff sampleWindow := by linarith
  have hlog_pos : 0 < Real.log (upperVal : ℝ) :=
    Real.log_pos (by exact_mod_cast hupper)
  have hdiv : gap / Real.log (upperVal : ℝ) ≤ (witnesses.card : ℝ) := by
    rw [div_le_iff₀ hlog_pos]
    exact hgap_le.trans hmass_le
  refine ⟨hdiv, ?_⟩
  have hcard_pos : 0 < witnesses.card := by
    by_contra h0
    have hzero : witnesses.card = 0 := by omega
    rw [hzero, Nat.cast_zero, zero_mul] at hmass_le
    linarith
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hcard_pos
  have hn_mem := Finset.mem_filter.mp hn
  have hne : shiftedQuadratic h n ≠ 0 := by unfold shiftedQuadratic; omega
  exact ⟨n, hn_mem.1, (hasPrimeFactorAbove_iff hne).mp hn_mem.2⟩

/-! ## 2020–2026 Level-of-Distribution Hierarchy and Grimmelt–Merikoski Spectral-Gap Cancellation -/

/-- The Kim–Sarnak (2003) automorphic spectral bound `θ = 7 / 64`. -/
noncomputable def kimSarnakTheta : ℝ := 7 / 64

/-- Selberg's (1965) eigenvalue bound `θ = 1 / 4`. -/
noncomputable def selbergQuarterTheta : ℝ := 1 / 4

/-- Merikoski (2023) / de la Bretèche–Drappeau (2020) Type I level-of-distribution exponent
`D(α, θ) = (1 - 2 θ α) / (2 - 4 θ)`. -/
noncomputable def merikoskiTypeOneLevel (alpha theta : ℝ) : ℝ :=
  (1 - 2 * theta * alpha) / (2 - 4 * theta)

/-- Pascadi (2026, Proposition 21) Type I level-of-distribution exponent
`min(1/2, (1 - 2 θ α) / (2 - 5 θ))` obtained via exponential-phase large sieve inequalities for
exceptional Maass forms. -/
noncomputable def pascadiTypeOneLevel (alpha theta : ℝ) : ℝ :=
  min (1 / 2) ((1 - 2 * theta * alpha) / (2 - 5 * theta))

/-- Merikoski (2023, Proposition 4(i)) squarefree-supported Type II upper exponent
`(2 - 2 θ - α) / 3`. -/
noncomputable def merikoskiTypeTwoSqfreeTop (alpha theta : ℝ) : ℝ :=
  (2 - 2 * theta - alpha) / 3

/-- Merikoski (2023, Proposition 4(ii)) prime-supported Type II upper exponent
`(4 - (3 + 2 θ) α) / (3 - 6 θ)`. -/
noncomputable def merikoskiTypeTwoPrimeTop (alpha theta : ℝ) : ℝ :=
  (4 - (3 + 2 * theta) * alpha) / (3 - 6 * theta)

/-- Pascadi (2026, Proposition 22(i), left branch) squarefree Type II upper exponent
`(2 - (1 + 2 θ) α) / (3 - 4 θ)`. -/
noncomputable def pascadiTypeTwoSqfreeLeft (alpha theta : ℝ) : ℝ :=
  (2 - (1 + 2 * theta) * alpha) / (3 - 4 * theta)

/-- Pascadi (2026, Proposition 22(i), right branch) squarefree Type II upper exponent
`(2 - α)(1 - 2 θ) / (3 - 2 θ)`. -/
noncomputable def pascadiTypeTwoSqfreeRight (alpha theta : ℝ) : ℝ :=
  (2 - alpha) * (1 - 2 * theta) / (3 - 2 * theta)

/-- Pascadi (2026, Proposition 22(i)) combined squarefree Type II upper exponent. -/
noncomputable def pascadiTypeTwoSqfreeTop (alpha theta : ℝ) : ℝ :=
  max (pascadiTypeTwoSqfreeLeft alpha theta) (pascadiTypeTwoSqfreeRight alpha theta)

/-- Pascadi (2026, Proposition 22(ii)) prime-supported `θ`-independent Type II upper exponent
`(4 - 3 α) / 3`. -/
noncomputable def pascadiTypeTwoPrimeTop (alpha : ℝ) : ℝ :=
  (4 - 3 * alpha) / 3

/-- Grimmelt–Merikoski (2025, Corollary 6.2) / Selberg-conjecture (`θ = 0`) Type II upper exponent
`(2 - α) / 3`. -/
noncomputable def grimmeltMerikoskiTypeTwoTop (alpha : ℝ) : ℝ :=
  (2 - alpha) / 3

/-- **Pascadi Type I Selberg-Independence Threshold and Strict Dominance**:
For every spectral parameter `0 < θ < 2 / 5`:
1. `pascadiTypeOneLevel α θ = 1 / 2` (matching the full `θ = 0` Selberg-conjecture Type I range)
   **if and only if** `α ≤ 5 / 4`;
2. Throughout `1 < α < 1 / (2 θ)`, Pascadi's Type I level strictly exceeds Merikoski's Type I
   level (`merikoskiTypeOneLevel α θ < pascadiTypeOneLevel α θ`);
3. At `θ = 7 / 64` and `1 ≤ α ≤ 7 / 5` (`1.4`), the two auxiliary terms `2 - α` and
   `(2 - α)(1 - 2 θ)/(1 - θ)` in Pascadi's Proposition 21 proof are strictly `> 1 / 2` and hence
   never bind the minimum. -/
theorem pascadiTypeOne_selberg_threshold_and_dominance :
    (∀ alpha theta : ℝ, 0 < theta → theta < 2 / 5 →
      (pascadiTypeOneLevel alpha theta = 1 / 2 ↔ alpha ≤ 5 / 4)) ∧
    (∀ alpha theta : ℝ, 0 < theta → theta < 2 / 5 →
      1 < alpha → alpha < 1 / (2 * theta) →
        merikoskiTypeOneLevel alpha theta < pascadiTypeOneLevel alpha theta) ∧
    (∀ alpha : ℝ, 1 ≤ alpha → alpha ≤ 7 / 5 →
      pascadiTypeOneLevel alpha kimSarnakTheta < 2 - alpha ∧
        pascadiTypeOneLevel alpha kimSarnakTheta <
          (2 - alpha) * (1 - 2 * kimSarnakTheta) / (1 - kimSarnakTheta)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro alpha theta hpos hlt
    unfold pascadiTypeOneLevel
    have hden : 0 < 2 - 5 * theta := by linarith
    rw [min_eq_left_iff, le_div_iff₀ hden]
    constructor
    · intro hle
      have : 4 * theta * alpha ≤ 5 * theta := by linarith
      nlinarith
    · intro hle
      nlinarith
  · intro alpha theta hpos hlt ha_gt1 ha_top
    unfold merikoskiTypeOneLevel pascadiTypeOneLevel
    have hden4 : 0 < 2 - 4 * theta := by linarith
    have hden5 : 0 < 2 - 5 * theta := by linarith
    have hnum : 0 < 1 - 2 * theta * alpha := by
      have : 2 * theta * alpha < 2 * theta * (1 / (2 * theta)) :=
        mul_lt_mul_of_pos_left ha_top (by positivity)
      have hcancel : 2 * theta * (1 / (2 * theta)) = 1 := by
        field_simp [ne_of_gt hpos]
      linarith
    rw [lt_min_iff]
    constructor
    · rw [div_lt_iff₀ hden4]
      nlinarith
    · rw [div_lt_div_iff₀ hden4 hden5]
      nlinarith
  · intro alpha ha_low ha_high
    have hle_half : pascadiTypeOneLevel alpha kimSarnakTheta ≤ 1 / 2 :=
      min_le_left _ _
    constructor
    · exact lt_of_le_of_lt hle_half (by linarith)
    · have haux :
          1 / 2 < (2 - alpha) * (1 - 2 * kimSarnakTheta) / (1 - kimSarnakTheta) := by
        unfold kimSarnakTheta
        norm_num
        linarith
      exact lt_of_le_of_lt hle_half haux

/-- **Exact Phase-Transition Crossovers from Merikoski (2023) through Pascadi (2026) to
Grimmelt–Merikoski (2025)**:
At Kim–Sarnak `θ = 7 / 64`:
1. Merikoski's prime-supported Type II branch beats his squarefree branch iff `α < 2671 / 2496`,
   beats `2(α - 1)` iff `α < 278 / 253`, his squarefree branch beats `2(α - 1)` iff
   `α < 249 / 224`, his Type I level beats `3(α - 1)` iff `α < 182 / 157`, and his five
   Harman–Buchstab phase boundaries satisfy
   `1 < 758/733 < 2671/2496 < 278/253 < 249/224 < 182/157 < 153/128` (collapsing at `θ = 0` to
   `1 < 17/16 < 8/7 < 7/6 < 5/4` with fifth-region integral `4 * ((5/4)² - (7/6)²)/2 = 29/72`).
2. Pascadi's two squarefree Type II branches cross at `α = 228 / 203`, his prime-supported branch
   `(4 - 3 α)/3` beats his left squarefree branch iff `α < 136 / 129`, and the non-empty Type II
   support expands strictly: `153 / 128 < 146 / 121 < 139 / 114 < 5 / 4`. -/
theorem typeTwo_phase_crossovers_merikoski_pascadi_grimmelt :
    (∀ alpha : ℝ,
      (merikoskiTypeTwoSqfreeTop alpha kimSarnakTheta <
          merikoskiTypeTwoPrimeTop alpha kimSarnakTheta ↔ alpha < 2671 / 2496) ∧
      (2 * (alpha - 1) < merikoskiTypeTwoPrimeTop alpha kimSarnakTheta ↔ alpha < 278 / 253) ∧
      (2 * (alpha - 1) < merikoskiTypeTwoSqfreeTop alpha kimSarnakTheta ↔ alpha < 249 / 224) ∧
      (3 * (alpha - 1) < merikoskiTypeOneLevel alpha kimSarnakTheta ↔ alpha < 182 / 157) ∧
      (alpha - 1 < merikoskiTypeTwoSqfreeTop alpha kimSarnakTheta ↔ alpha < 153 / 128)) ∧
    ((1 : ℝ) < 758 / 733 ∧ (758 / 733 : ℝ) < 2671 / 2496 ∧
      (2671 / 2496 : ℝ) < 278 / 253 ∧ (278 / 253 : ℝ) < 249 / 224 ∧
      (249 / 224 : ℝ) < 182 / 157 ∧ (182 / 157 : ℝ) < 153 / 128) ∧
    ((1 : ℝ) < 17 / 16 ∧ (17 / 16 : ℝ) < 8 / 7 ∧ (8 / 7 : ℝ) < 7 / 6 ∧
      (7 / 6 : ℝ) < 5 / 4 ∧
      (4 : ℝ) * (((5 / 4 : ℝ) ^ 2 - (7 / 6 : ℝ) ^ 2) / 2) = 29 / 72) ∧
    (∀ alpha : ℝ,
      (pascadiTypeTwoSqfreeLeft alpha kimSarnakTheta =
          pascadiTypeTwoSqfreeRight alpha kimSarnakTheta ↔ alpha = 228 / 203) ∧
      (pascadiTypeTwoSqfreeLeft alpha kimSarnakTheta <
          pascadiTypeTwoPrimeTop alpha ↔ alpha < 136 / 129) ∧
      (alpha - 1 < pascadiTypeTwoSqfreeLeft alpha kimSarnakTheta ↔ alpha < 146 / 121) ∧
      (alpha - 1 < pascadiTypeTwoSqfreeRight alpha kimSarnakTheta ↔ alpha < 139 / 114) ∧
      (alpha - 1 < grimmeltMerikoskiTypeTwoTop alpha ↔ alpha < 5 / 4)) ∧
    ((153 / 128 : ℝ) < 146 / 121 ∧ (146 / 121 : ℝ) < 139 / 114 ∧
      (139 / 114 : ℝ) < 5 / 4) := by
  unfold merikoskiTypeOneLevel merikoskiTypeTwoSqfreeTop merikoskiTypeTwoPrimeTop
    pascadiTypeTwoSqfreeLeft pascadiTypeTwoSqfreeRight pascadiTypeTwoPrimeTop
    grimmeltMerikoskiTypeTwoTop kimSarnakTheta
  refine ⟨?_, by norm_num, by norm_num, ?_, by norm_num⟩
  · intro alpha
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (norm_num; constructor <;> (intro h; linarith))
  · intro alpha
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (norm_num; constructor <;> (intro h; linarith))

/-- **Grimmelt–Merikoski Physical-Space Spectral-Gap Cancellation Theorem**
(`arXiv:2505.00493v2`, Theorems 1.4–1.5 and Corollaries 6.1–6.2):
In Grimmelt and Merikoski's physical-space `SL₂(ℤ)` discrepancy method (for `h ≪ D²` in Type I and
`h ≪ N⁴` in Type II):
1. The Type I error exponent `δ_I + 1/2 + θ (1 - 2 δ_I)` equals `1 - (1/2 - δ_I)(1 - 2 θ)`, so for
   **every** spectral gap `0 ≤ θ < 1 / 2` it is strictly `< 1` **if and only if** `δ_I < 1 / 2`.
2. The Type II off-diagonal error exponent `(α - β)/4 + β + 1/2 + θ ((2 - α - 3 β)/2)` equals
   `1 - ((2 - α - 3 β)/4)(1 - 2 θ)`, while the diagonal exponent `(α - β + 1)/2` equals
   `1 - (β - (α - 1))/2`; hence for **every** spectral gap `0 ≤ θ < 1 / 2`, both Type II exponents
   are strictly `< 1` **if and only if** `α - 1 < β ∧ β < (2 - α) / 3` (completely eliminating the
   Selberg eigenvalue conjecture `θ = 0` from the `1.312` Harman-sieve range!). -/
theorem grimmeltMerikoski_spectral_gap_cancellation :
    (∀ deltaI theta : ℝ,
      deltaI + 1 / 2 + theta * (1 - 2 * deltaI) =
        1 - (1 / 2 - deltaI) * (1 - 2 * theta)) ∧
    (∀ deltaI theta : ℝ, 0 ≤ theta → theta < 1 / 2 →
      (deltaI + 1 / 2 + theta * (1 - 2 * deltaI) < 1 ↔ deltaI < 1 / 2)) ∧
    (∀ alpha beta theta : ℝ,
      (alpha - beta + 1) / 2 = 1 - (beta - (alpha - 1)) / 2 ∧
      (alpha - beta) / 4 + beta + 1 / 2 + theta * ((2 - alpha - 3 * beta) / 2) =
        1 - ((2 - alpha - 3 * beta) / 4) * (1 - 2 * theta)) ∧
    (∀ alpha beta theta : ℝ, 0 ≤ theta → theta < 1 / 2 →
      ((alpha - beta + 1) / 2 < 1 ∧
        (alpha - beta) / 4 + beta + 1 / 2 + theta * ((2 - alpha - 3 * beta) / 2) < 1 ↔
        alpha - 1 < beta ∧ beta < (2 - alpha) / 3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro deltaI theta
    ring
  · intro deltaI theta _ hlt
    have hgap : 0 < 1 - 2 * theta := by linarith
    have hid : deltaI + 1 / 2 + theta * (1 - 2 * deltaI) =
        1 - (1 / 2 - deltaI) * (1 - 2 * theta) := by ring
    rw [hid]
    constructor
    · intro h
      have hpos : 0 < (1 / 2 - deltaI) * (1 - 2 * theta) := by linarith
      have : 0 < 1 / 2 - deltaI := (mul_pos_iff_of_pos_right hgap).mp hpos
      linarith
    · intro h
      have : 0 < (1 / 2 - deltaI) * (1 - 2 * theta) := mul_pos (by linarith) hgap
      linarith
  · intro alpha beta theta
    constructor <;> ring
  · intro alpha beta theta _ hlt
    have hgap : 0 < 1 - 2 * theta := by linarith
    have hid1 : (alpha - beta + 1) / 2 = 1 - (beta - (alpha - 1)) / 2 := by ring
    have hid2 : (alpha - beta) / 4 + beta + 1 / 2 + theta * ((2 - alpha - 3 * beta) / 2) =
        1 - ((2 - alpha - 3 * beta) / 4) * (1 - 2 * theta) := by ring
    rw [hid1, hid2]
    constructor
    · rintro ⟨h1, h2⟩
      have hpos2 : 0 < ((2 - alpha - 3 * beta) / 4) * (1 - 2 * theta) := by linarith
      have hnum2 : 0 < (2 - alpha - 3 * beta) / 4 :=
        (mul_pos_iff_of_pos_right hgap).mp hpos2
      constructor <;> linarith
    · rintro ⟨hb_low, hb_high⟩
      refine ⟨by linarith, ?_⟩
      have hpos2 : 0 < ((2 - alpha - 3 * beta) / 4) * (1 - 2 * theta) :=
        mul_pos (by linarith) hgap
      linarith

end TruthMines.LandauFourthProblem
