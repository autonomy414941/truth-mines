import TruthMines.FiroozbakhtAndricaPrimeGaps.ChebyshevThirtyAdicBound
import TruthMines.FiroozbakhtAndricaPrimeGaps.PrimeTableAndCertifiedPrefix
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

set_option autoImplicit false

/-!
# Firoozbakht Implies Andrica & Cramér, and Unconditional Incompatibility with Granville's Conjecture

Combines Chebyshev's unconditional `30`-adic prime-counting lower bound
(`ChebyshevThirtyAdicBound.lean`) and the certified `169`-prime prefix table
(`PrimeTableAndCertifiedPrefix.lean`) to prove three landmark unconditional results:

1. **`firoozbakht_implies_andrica` (`FiroozbakhtConjecture → AndricaConjecture`)**:
   Unconditionally proves that Firoozbakht's Conjecture implies Andrica's Conjecture
   (`√p_{n+1} - √p_n < 1`) for **every** `n ≥ 1`, without assuming the Prime Number Theorem
   or the Riemann Hypothesis.
2. **`firoozbakht_implies_cramer` (`FiroozbakhtConjecture → CramerBoundConjecture`)**:
   Unconditionally proves that Firoozbakht's Conjecture forces `p_{n+1} - p_n < (1089 / 1000) (log p_n)^2`
   for all `n ≥ 1,000,000` (`firoozbakht_tail_cramer_bound`) and hence `p_{n+1} - p_n = O((log p_n)^2)`
   for all `n ≥ 2`.
3. **`not_firoozbakht_and_granville` (`¬(FiroozbakhtConjecture ∧ GranvilleCramerRefinementConjecture)`)**:
   Proves unconditionally from Euler–Maclaurin harmonic bounds (`γ < 3 / 5`, hence
   `2 e^{-γ} > 12 / 11 > 1089 / 1000 > 25 / 23 > 30 / log(2^{14} · 3^9 · 5^5)`) that
   Firoozbakht's Conjecture and Granville's Cramér-model refinement
   (`limsup (p_{n+1} - p_n) / (log p_n)^2 ≥ 2 e^{-γ}`) cannot both hold.
-/

namespace TruthMines.FiroozbakhtAndricaPrimeGaps

/-- Granville's Maier-matrix Cramér-model constant `2 e^{-γ} ≈ 1.122918967`. -/
noncomputable def granvilleConstant : ℝ :=
  2 * Real.exp (-Real.eulerMascheroniConstant)

/-- **Granville's Refinement of Cramér's Conjecture (1995)**:
`limsup_{n → ∞} (p_{n+1} - p_n) / (log p_n)^2 ≥ 2 e^{-γ}`. -/
def GranvilleCramerRefinementConjecture : Prop :=
  PrimeGapLimsupAtLeast granvilleConstant

/-! ## Certified Rational Separation Between `30 / log M` and `2 e^{-γ}` -/

/-- `27.6 = 138 / 5 < log(2^14 * 3^9 * 5^5) ≈ 27.63876`. -/
theorem log_chebyshevBase_gt : (138 : ℝ) / 5 < Real.log (chebyshevBase : ℝ) := by
  have hM_pos : (0 : ℝ) < (chebyshevBase : ℝ) := by
    unfold chebyshevBase; positivity
  rw [Real.lt_log_iff_exp_lt hM_pos]
  apply lt_of_pow_lt_pow_left₀ 5 hM_pos.le
  have hexp_pow : (Real.exp ((138 : ℝ) / 5)) ^ 5 = (Real.exp 1) ^ 138 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    congr 1
    norm_num
  rw [hexp_pow]
  refine lt_trans (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by omega)) ?_
  unfold chebyshevBase
  norm_num

/-- Sharp rational upper bound `γ < 3 / 5 = 0.6` on the Euler–Mascheroni constant
(true value `γ ≈ 0.57721566`), proved via `eulerMascheroniSeq' 25 = H_{25} - log 25`. -/
theorem eulerMascheroniConstant_lt_three_fifths :
    Real.eulerMascheroniConstant < 3 / 5 := by
  refine lt_trans (Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 25) ?_
  have hseq : Real.eulerMascheroniSeq' 25 = ((harmonic 25 : ℚ) : ℝ) - Real.log 25 := by
    simp [Real.eulerMascheroniSeq']
  have hharm : ((harmonic 25 : ℚ) : ℝ) < 477 / 125 := by
    have hq : harmonic 25 < (477 : ℚ) / 125 := by
      simp_rw [harmonic, Finset.sum_range_succ]
      norm_num
    have hcast : ((harmonic 25 : ℚ) : ℝ) < (((477 : ℚ) / 125 : ℚ) : ℝ) := by
      exact_mod_cast hq
    push_cast at hcast
    exact hcast
  have hlog5 : (201 : ℝ) / 125 < Real.log 5 := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    apply lt_of_pow_lt_pow_left₀ 125 (by positivity)
    have hexp_pow : (Real.exp ((201 : ℝ) / 125)) ^ 125 = (Real.exp 1) ^ 201 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [hexp_pow]
    refine lt_trans (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by omega)) ?_
    norm_num
  have hlog25 : (402 : ℝ) / 125 < Real.log 25 := by
    have h25 : (25 : ℝ) = (5 : ℝ) ^ 2 := by norm_num
    rw [h25, Real.log_pow]
    push_cast
    linarith
  rw [hseq]
  linarith

/-- `12 / 11 ≈ 1.090909 < 2 e^{-γ} ≈ 1.122919`. -/
theorem twelve_elevenths_lt_granvilleConstant :
    (12 : ℝ) / 11 < granvilleConstant := by
  unfold granvilleConstant
  have hexp_three_fifths : Real.exp ((3 : ℝ) / 5) < 11 / 6 := by
    apply lt_of_pow_lt_pow_left₀ 5 (by positivity)
    have hexp_pow : (Real.exp ((3 : ℝ) / 5)) ^ 5 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      norm_num
    rw [hexp_pow]
    refine lt_trans (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by omega)) ?_
    norm_num
  have hneg : -(3 : ℝ) / 5 < -Real.eulerMascheroniConstant := by
    linarith [eulerMascheroniConstant_lt_three_fifths]
  have hexp_neg : (6 : ℝ) / 11 < Real.exp (-Real.eulerMascheroniConstant) := by
    have h1 : (6 : ℝ) / 11 < Real.exp (-(3 : ℝ) / 5) := by
      rw [show -(3 : ℝ) / 5 = -((3 : ℝ) / 5) by ring, Real.exp_neg]
      have hpos := Real.exp_pos ((3 : ℝ) / 5)
      rw [lt_inv_comm₀ (by positivity) hpos]
      simpa using hexp_three_fifths
    exact lt_trans h1 (Real.exp_lt_exp.mpr hneg)
  linarith

/-! ## Elementary Fourth-Root Upper Bound on `log p` and Chebyshev Linear Lower Bound on `n` -/

private theorem log_thousand_lt_seven : Real.log 1000 < 7 := by
  rw [Real.log_lt_iff_lt_exp (by positivity)]
  have h10 : (10 : ℝ) < Real.exp ((7 : ℝ) / 3) := by
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ 7 / 3) 7)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ, Nat.factorial_zero]
    norm_num
  have h1000 : (1000 : ℝ) < (Real.exp ((7 : ℝ) / 3)) ^ 3 := by
    have : (1000 : ℝ) = (10 : ℝ) ^ 3 := by norm_num
    rw [this]
    exact pow_lt_pow_left₀ h10 (by positivity) (by omega)
  have hexp3 : (Real.exp ((7 : ℝ) / 3)) ^ 3 = Real.exp 7 := by
    rw [← Real.exp_nat_mul]
    congr 1
    norm_num
  rwa [hexp3] at h1000

private theorem log_le_four_fourthRoot_add_three {x : ℝ} (hx : 1000 ≤ x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt (x / 1000)) + 3 := by
  let t := Real.sqrt (Real.sqrt (x / 1000))
  have hdiv_pos : 0 < x / 1000 := by positivity
  have ht_pos : 0 < t := by
    dsimp [t]
    exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hdiv_pos)
  have ht4 : t ^ 4 = x / 1000 := by
    dsimp [t]
    have h2 : (Real.sqrt (Real.sqrt (x / 1000))) ^ 2 = Real.sqrt (x / 1000) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have h4 : (Real.sqrt (x / 1000)) ^ 2 = x / 1000 :=
      Real.sq_sqrt hdiv_pos.le
    calc (Real.sqrt (Real.sqrt (x / 1000))) ^ 4
        = ((Real.sqrt (Real.sqrt (x / 1000))) ^ 2) ^ 2 := by ring
      _ = x / 1000 := by rw [h2, h4]
  have hsplit : x = 1000 * t ^ 4 := by linarith
  have hlog_x : Real.log x = Real.log 1000 + 4 * Real.log t := by
    rw [hsplit, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    push_cast
    ring
  rw [hlog_x]
  have hlog_t : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
  have hlog1000 := log_thousand_lt_seven
  change Real.log 1000 + 4 * Real.log t ≤ 4 * t + 3
  linarith

private theorem chebyshev_linear_log_lower {n : ℕ} (hn : 1 ≤ n) (hp60 : 60 ≤ nthPrime n) :
    23 * (nthPrime n : ℝ) - 1380 ≤
      25 * ((n : ℝ) + 8) * Real.log (nthPrime n : ℝ) := by
  let p := nthPrime n
  have hpow := chebyshevBase_pow_le_nthPrime_pow hn (by omega : 30 ≤ p)
  have hpowR : ((chebyshevBase : ℝ)) ^ (p / 30 - 1) ≤ ((p : ℝ)) ^ (n + 8) := by
    exact_mod_cast hpow
  have hM_pos : (0 : ℝ) < (chebyshevBase : ℝ) := by unfold chebyshevBase; positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlog_le := Real.log_le_log (pow_pos hM_pos _) hpowR
  rw [Real.log_pow, Real.log_pow] at hlog_le
  have hdiv_ge : (p : ℝ) / 30 - 2 ≤ ((p / 30 - 1 : ℕ) : ℝ) := by
    have hnat : p ≤ 30 * (p / 30 - 1) + 59 := by omega
    have hnatR : (p : ℝ) ≤ 30 * ((p / 30 - 1 : ℕ) : ℝ) + 59 := by exact_mod_cast hnat
    linarith
  have hsub_nonneg : 0 ≤ (p : ℝ) / 30 - 2 := by
    have hpR : (60 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp60
    linarith
  have hlogM := log_chebyshevBase_gt
  have hchain :
      ((138 : ℝ) / 5) * ((p : ℝ) / 30 - 2) ≤
        (((n + 8 : ℕ) : ℝ)) * Real.log (p : ℝ) := by
    calc ((138 : ℝ) / 5) * ((p : ℝ) / 30 - 2)
        ≤ Real.log (chebyshevBase : ℝ) * ((p : ℝ) / 30 - 2) :=
          mul_le_mul_of_nonneg_right hlogM.le hsub_nonneg
      _ ≤ Real.log (chebyshevBase : ℝ) * ((p / 30 - 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hdiv_ge (by linarith)
      _ = ((p / 30 - 1 : ℕ) : ℝ) * Real.log (chebyshevBase : ℝ) := mul_comm _ _
      _ ≤ (((n + 8 : ℕ) : ℝ)) * Real.log (p : ℝ) := hlog_le
  push_cast at hchain
  linarith

/-! ## Unconditional Proof of `FiroozbakhtConjecture → AndricaConjecture` -/

private theorem exp_div_succ_le_one_add {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (u / (1 + u)) ≤ 1 + u := by
  have h1 := Real.add_one_le_exp (-(u / (1 + u)))
  have hfrac : -(u / (1 + u)) + 1 = (1 + u)⁻¹ := by
    have hpos : (1 + u) ≠ 0 := by linarith
    field_simp
    ring
  rw [hfrac, Real.exp_neg] at h1
  exact (inv_le_inv₀ (by linarith) (Real.exp_pos _)).mp h1

/-- **Firoozbakht's Conjecture unconditionally implies Andrica's Conjecture**:
`∀ n ≥ 1, p_{n+1}^{1/(n+1)} < p_n^{1/n}` implies `∀ n ≥ 1, √p_{n+1} - √p_n < 1`
(proved across all `n ≥ 1` without assuming PNT or RH). -/
theorem firoozbakht_implies_andrica (hfir : FiroozbakhtConjecture) :
    AndricaConjecture := by
  have hfir_nat := firoozbakhtConjecture_iff_nat.mp hfir
  intro n hn
  by_cases hn168 : n ≤ 168
  · exact andrica_verified_prefix n hn hn168
  · have hn169 : 169 ≤ n := by omega
    let p := nthPrime n
    have hp1009 : 1009 ≤ p := thousand_nine_le_nthPrime hn169
    have hpR1000 : (1000 : ℝ) ≤ (p : ℝ) := by
      have : 1000 ≤ p := by omega
      exact_mod_cast this
    have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
    let t := Real.sqrt (Real.sqrt ((p : ℝ) / 1000))
    have ht_ge_one : 1 ≤ t := by
      dsimp [t]
      have hdiv1 : (1 : ℝ) ≤ (p : ℝ) / 1000 := by linarith
      have hs1 : (1 : ℝ) ≤ Real.sqrt ((p : ℝ) / 1000) := by
        simpa using Real.sqrt_le_sqrt hdiv1
      simpa using Real.sqrt_le_sqrt hs1
    have ht2 : t ^ 2 = Real.sqrt ((p : ℝ) / 1000) :=
      Real.sq_sqrt (Real.sqrt_nonneg _)
    have hp_eq_t4 : (p : ℝ) = 1000 * t ^ 4 := by
      have h4 : (Real.sqrt ((p : ℝ) / 1000)) ^ 2 = (p : ℝ) / 1000 :=
        Real.sq_sqrt (by positivity)
      have ht4 : t ^ 4 = (p : ℝ) / 1000 := by
        calc t ^ 4 = (t ^ 2) ^ 2 := by ring
          _ = (p : ℝ) / 1000 := by rw [ht2, h4]
      linarith
    have hsqrt_p_le : Real.sqrt (p : ℝ) ≤ 32 * t ^ 2 := by
      have h1024 : (p : ℝ) ≤ 1024 * t ^ 4 := by
        have ht4_nonneg : 0 ≤ t ^ 4 := by positivity
        nlinarith
      have hsq_rhs : (32 * t ^ 2) ^ 2 = 1024 * t ^ 4 := by ring
      rw [← hsq_rhs] at h1024
      have h32_nonneg : 0 ≤ 32 * t ^ 2 := by positivity
      calc Real.sqrt (p : ℝ)
          ≤ Real.sqrt ((32 * t ^ 2) ^ 2) := Real.sqrt_le_sqrt h1024
        _ = 32 * t ^ 2 := Real.sqrt_sq h32_nonneg
    have hlog_ub : Real.log (p : ℝ) ≤ 4 * t + 3 :=
      log_le_four_fourthRoot_add_three hpR1000
    have hcheb := chebyshev_linear_log_lower hn (by omega : 60 ≤ p)
    change 23 * (p : ℝ) - 1380 ≤ 25 * ((n : ℝ) + 8) * Real.log (p : ℝ) at hcheb
    let s := t - 1
    have hs_nonneg : 0 ≤ s := by dsimp [s]; linarith
    have hpoly :
        25 * (32 * t ^ 2 + 1) * (4 * t + 3) ^ 2 <
          46000 * t ^ 4 - 1600 * t - 3960 := by
      have ht_eq : t = 1 + s := by dsimp [s]; ring
      have hdiff :
          (46000 * t ^ 4 - 1600 * t - 3960) -
            25 * (32 * t ^ 2 + 1) * (4 * t + 3) ^ 2 =
          33200 * s ^ 4 + 113600 * s ^ 3 + 134000 * s ^ 2 + 57800 * s + 15 := by
        rw [ht_eq]; ring
      have hpos_rhs :
          0 < 33200 * s ^ 4 + 113600 * s ^ 3 + 134000 * s ^ 2 + 57800 * s + 15 := by
        have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
        have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs_nonneg 3
        have hs4 : 0 ≤ s ^ 4 := pow_nonneg hs_nonneg 4
        linarith
      linarith
    have hprod_lt :
        25 * ((Real.sqrt (p : ℝ) + 1) * (Real.log (p : ℝ)) ^ 2) <
          25 * (2 * (n : ℝ) * Real.log (p : ℝ)) := by
      have h1 : (Real.sqrt (p : ℝ) + 1) * (Real.log (p : ℝ)) ^ 2 ≤
          (32 * t ^ 2 + 1) * (4 * t + 3) ^ 2 := by
        apply mul_le_mul (by linarith)
        · exact pow_le_pow_left₀ hlog_pos.le hlog_ub 2
        · positivity
        · positivity
      have h2 : 46000 * t ^ 4 - 1600 * t - 3960 ≤
          25 * (2 * (n : ℝ) * Real.log (p : ℝ)) := by
        linarith [hcheb, hlog_ub, hp_eq_t4]
      linarith
    have hlog_lt_frac :
        Real.log (p : ℝ) < (2 * (n : ℝ)) / (Real.sqrt (p : ℝ) + 1) := by
      have hcancel : (Real.sqrt (p : ℝ) + 1) * Real.log (p : ℝ) < 2 * (n : ℝ) := by
        nlinarith [hlog_pos]
      rw [lt_div_iff₀ (by positivity)]
      linarith
    have hexp_step :
        Real.exp (1 / (Real.sqrt (p : ℝ) + 1)) ≤ 1 + 1 / Real.sqrt (p : ℝ) := by
      have hu := exp_div_succ_le_one_add (by positivity : 0 ≤ 1 / Real.sqrt (p : ℝ))
      have hsimp :
          (1 / Real.sqrt (p : ℝ)) / (1 + 1 / Real.sqrt (p : ℝ)) =
            1 / (Real.sqrt (p : ℝ) + 1) := by
        have hsq_pos : Real.sqrt (p : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp_pos)
        have hadd_pos : Real.sqrt (p : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      rwa [hsimp] at hu
    have hp_lt_pow :
        (p : ℝ) < (1 + 1 / Real.sqrt (p : ℝ)) ^ (2 * n) := by
      conv_lhs => rw [← Real.exp_log hp_pos]
      calc Real.exp (Real.log (p : ℝ))
          < Real.exp ((2 * (n : ℝ)) / (Real.sqrt (p : ℝ) + 1)) :=
            Real.exp_lt_exp.mpr hlog_lt_frac
        _ = (Real.exp (1 / (Real.sqrt (p : ℝ) + 1))) ^ (2 * n) := by
            rw [← Real.exp_nat_mul]
            congr 1
            push_cast
            ring
        _ ≤ (1 + 1 / Real.sqrt (p : ℝ)) ^ (2 * n) :=
            pow_le_pow_left₀ (Real.exp_pos _).le hexp_step (2 * n)
    have hfir_step : ((nthPrime (n + 1) : ℝ)) ^ n < ((p : ℝ)) ^ (n + 1) := by
      exact_mod_cast hfir_nat n hn
    have hpow_rad :
        ((p : ℝ)) ^ (n + 1) < ((Real.sqrt (p : ℝ) + 1) ^ 2) ^ n := by
      have hsqrt_pow : ((p : ℝ)) ^ n = (Real.sqrt (p : ℝ)) ^ (2 * n) := by
        rw [pow_mul, Real.sq_sqrt hp_pos.le]
      have hmul_id :
          (Real.sqrt (p : ℝ)) ^ (2 * n) * (1 + 1 / Real.sqrt (p : ℝ)) ^ (2 * n) =
            ((Real.sqrt (p : ℝ) + 1) ^ 2) ^ n := by
        rw [← mul_pow, ← pow_mul]
        congr 1
        have hsq_ne : Real.sqrt (p : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hp_pos)
        field_simp
      rw [pow_succ, ← hmul_id, ← hsqrt_pow]
      exact mul_lt_mul_of_pos_left hp_lt_pow (pow_pos hp_pos n)
    have hsucc_lt :
        (nthPrime (n + 1) : ℝ) < (Real.sqrt (p : ℝ) + 1) ^ 2 :=
      lt_of_pow_lt_pow_left₀ n (by positivity) (lt_trans hfir_step hpow_rad)
    have hsqrt_lt :
        Real.sqrt (nthPrime (n + 1) : ℝ) < Real.sqrt (p : ℝ) + 1 := by
      calc Real.sqrt (nthPrime (n + 1) : ℝ)
          < Real.sqrt ((Real.sqrt (p : ℝ) + 1) ^ 2) :=
            Real.sqrt_lt_sqrt (Nat.cast_nonneg _) hsucc_lt
        _ = Real.sqrt (p : ℝ) + 1 := Real.sqrt_sq (by positivity)
    dsimp [p] at hsqrt_lt
    linarith

/-! ## Unconditional Proof of `Firoozbakht → Cramér` and Incompatibility with Granville -/

private theorem lt_nthPrime_self : ∀ {n : ℕ}, 1 ≤ n → n < nthPrime n := by
  intro n hn
  rcases Nat.exists_eq_add_of_le hn with ⟨k, rfl⟩
  induction k with
  | zero =>
      rw [Nat.add_zero, nthPrime_one]
      omega
  | succ k ih =>
      have hk1 : 1 ≤ 1 + k := by omega
      have hih := ih hk1
      have hlt := nthPrime_lt_succ hk1
      rw [show 1 + (k + 1) = (1 + k) + 1 by omega]
      omega

private theorem exp_sub_one_le_div {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.exp x - 1 ≤ x / (1 - x) := by
  have h1 := Real.add_one_le_exp (-x)
  rw [Real.exp_neg] at h1
  have h2 : 1 - x ≤ (Real.exp x)⁻¹ := by linarith
  have hexp_le : Real.exp x ≤ (1 - x)⁻¹ :=
    (le_inv_comm₀ (by linarith) (Real.exp_pos x)).mp h2
  have hdiff : (1 - x)⁻¹ - 1 = x / (1 - x) := by
    have hne : 1 - x ≠ 0 := by linarith
    field_simp
    ring
  linarith

/-- Under `FiroozbakhtConjecture`, every index `n ≥ 1,000,000` satisfies the sharp explicit
Cramér bound `p_{n+1} - p_n < (1089 / 1000) * (log p_n)^2`. -/
theorem firoozbakht_tail_cramer_bound (hfir : FiroozbakhtConjecture) :
    ∀ n : ℕ, 1000000 ≤ n →
      (primeGap n : ℝ) < (1089 / 1000) * (Real.log (nthPrime n : ℝ)) ^ 2 := by
  have hfir_nat := firoozbakhtConjecture_iff_nat.mp hfir
  intro n hn_mil
  have hn1 : 1 ≤ n := by omega
  let p := nthPrime n
  have hp_gt_n : n < p := lt_nthPrime_self hn1
  have hp_mil : 1000000 ≤ p := by omega
  have hpR_mil : (1000000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_mil
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith)
  let t := Real.sqrt (Real.sqrt ((p : ℝ) / 1000))
  have ht2 : t ^ 2 = Real.sqrt ((p : ℝ) / 1000) :=
    Real.sq_sqrt (Real.sqrt_nonneg _)
  have ht4 : t ^ 4 = (p : ℝ) / 1000 := by
    calc t ^ 4 = (t ^ 2) ^ 2 := by ring
      _ = (p : ℝ) / 1000 := by rw [ht2, Real.sq_sqrt (by positivity)]
  have hp_eq_t4 : (p : ℝ) = 1000 * t ^ 4 := by linarith
  have ht_ge_five : 5 ≤ t := by
    have h625 : (5 : ℝ) ^ 4 ≤ t ^ 4 := by rw [ht4]; linarith
    have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg _
    by_contra hlt
    have hlt5 : t < 5 := not_le.mp hlt
    have hpow_lt : t ^ 4 < (5 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt5 ht_nonneg (by omega)
    linarith
  have hlog_ub : Real.log (p : ℝ) ≤ 4 * t + 3 :=
    log_le_four_fourthRoot_add_three (by linarith : (1000 : ℝ) ≤ (p : ℝ))
  have hcheb := chebyshev_linear_log_lower hn1 (by omega : 60 ≤ p)
  change 23 * (p : ℝ) - 1380 ≤ 25 * ((n : ℝ) + 8) * Real.log (p : ℝ) at hcheb
  let s := t - 5
  have hs_nonneg : 0 ≤ s := by dsimp [s]; linarith
  have hQ :
      0 < 47 * (1000 * t ^ 4) - 1089 * 1380 - 217800 * (4 * t + 3) -
        27225 * (4 * t + 3) ^ 2 := by
    have ht_eq : t = 5 + s := by dsimp [s]; ring
    have hexpand :
        47 * (1000 * t ^ 4) - 1089 * 1380 - 217800 * (4 * t + 3) -
          27225 * (4 * t + 3) ^ 2 =
        47000 * s ^ 4 + 940000 * s ^ 3 + 6614400 * s ^ 2 + 17619400 * s + 8460755 := by
      rw [ht_eq]; ring
    rw [hexpand]
    have hs2 : 0 ≤ s ^ 2 := sq_nonneg s
    have hs3 : 0 ≤ s ^ 3 := pow_nonneg hs_nonneg 3
    have hs4 : 0 ≤ s ^ 4 := pow_nonneg hs_nonneg 4
    linarith
  have hmain_ineq :
      1000 * (p : ℝ) <
        1089 * ((n : ℝ) - Real.log (p : ℝ)) * Real.log (p : ℝ) := by
    have hsq_le : (Real.log (p : ℝ)) ^ 2 ≤ (4 * t + 3) ^ 2 :=
      pow_le_pow_left₀ hlog_pos.le hlog_ub 2
    nlinarith [hcheb, hlog_ub, hsq_le, hp_eq_t4, hQ]
  have hn_gt_log : Real.log (p : ℝ) < (n : ℝ) := by
    have hprod_pos : 0 < ((n : ℝ) - Real.log (p : ℝ)) * Real.log (p : ℝ) := by
      linarith [hp_pos, hmain_ineq]
    have hsub_pos : 0 < (n : ℝ) - Real.log (p : ℝ) :=
      pos_of_mul_pos_left hprod_pos hlog_pos.le
    linarith
  have hx_lt_one : Real.log (p : ℝ) / (n : ℝ) < 1 :=
    (div_lt_one hn_pos).mpr hn_gt_log
  have hfir_step : ((nthPrime (n + 1) : ℝ)) ^ n < ((p : ℝ)) ^ (n + 1) := by
    exact_mod_cast hfir_nat n hn1
  have hsucc_lt_exp :
      (nthPrime (n + 1) : ℝ) < (p : ℝ) * Real.exp (Real.log (p : ℝ) / (n : ℝ)) := by
    apply lt_of_pow_lt_pow_left₀ n (by positivity)
    rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ (ne_of_gt hn_pos),
      Real.exp_log hp_pos, ← pow_succ]
    exact hfir_step
  have hgap_eq : (primeGap n : ℝ) = (nthPrime (n + 1) : ℝ) - (p : ℝ) := by
    have hadd := nthPrime_add_primeGap hn1
    have haddR : (p : ℝ) + (primeGap n : ℝ) = (nthPrime (n + 1) : ℝ) := by
      exact_mod_cast hadd
    linarith
  have hgap_lt_frac :
      (primeGap n : ℝ) < (p : ℝ) * Real.log (p : ℝ) / ((n : ℝ) - Real.log (p : ℝ)) := by
    have hexp_ub := exp_sub_one_le_div (by positivity) hx_lt_one
    have hfrac_eq :
        (Real.log (p : ℝ) / (n : ℝ)) / (1 - Real.log (p : ℝ) / (n : ℝ)) =
          Real.log (p : ℝ) / ((n : ℝ) - Real.log (p : ℝ)) := by
      have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
      have hsub_ne : (n : ℝ) - Real.log (p : ℝ) ≠ 0 := by linarith
      field_simp
    rw [hfrac_eq] at hexp_ub
    calc (primeGap n : ℝ)
        = (nthPrime (n + 1) : ℝ) - (p : ℝ) := hgap_eq
      _ < (p : ℝ) * (Real.exp (Real.log (p : ℝ) / (n : ℝ)) - 1) := by linarith
      _ ≤ (p : ℝ) * (Real.log (p : ℝ) / ((n : ℝ) - Real.log (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_ub hp_pos.le
      _ = (p : ℝ) * Real.log (p : ℝ) / ((n : ℝ) - Real.log (p : ℝ)) := by ring
  have hfrac_lt_cramer :
      (p : ℝ) * Real.log (p : ℝ) / ((n : ℝ) - Real.log (p : ℝ)) <
        (1089 / 1000) * (Real.log (p : ℝ)) ^ 2 := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [hmain_ineq]
  exact lt_trans hgap_lt_frac hfrac_lt_cramer

/-- **Firoozbakht's Conjecture unconditionally implies Cramér's `O((log p_n)^2)` Bound**. -/
theorem firoozbakht_implies_cramer (hfir : FiroozbakhtConjecture) :
    CramerBoundConjecture := by
  let S : Finset ℕ := Finset.Ico 2 1000000
  let f : ℕ → ℝ := fun k => (primeGap k : ℝ) / (Real.log (nthPrime k : ℝ)) ^ 2
  let C_init : ℝ := S.sup' ⟨2, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩ f
  let C : ℝ := max (1089 / 1000) C_init
  refine ⟨C, lt_of_lt_of_le (by norm_num) (le_max_left _ _), ?_⟩
  intro n hn2
  have hp_ge3 : 3 ≤ nthPrime n := by
    have hgt2 : 2 < nthPrime n := by
      rw [← nthPrime_one]
      exact nthPrime_strictMono (by omega) hn2
    omega
  have hlog_pos : 0 < Real.log (nthPrime n : ℝ) := by
    apply Real.log_pos
    have : (3 : ℝ) ≤ (nthPrime n : ℝ) := by exact_mod_cast hp_ge3
    linarith
  have hsq_pos : 0 < (Real.log (nthPrime n : ℝ)) ^ 2 := sq_pos_of_pos hlog_pos
  by_cases htail : 1000000 ≤ n
  · have hlt := firoozbakht_tail_cramer_bound hfir n htail
    have hle_max : (1089 : ℝ) / 1000 ≤ C := le_max_left _ _
    nlinarith
  · have hmem : n ∈ S := Finset.mem_Ico.mpr ⟨hn2, by omega⟩
    have hsup : f n ≤ C_init := Finset.le_sup' f hmem
    have hleC : f n ≤ C := le_trans hsup (le_max_right _ _)
    dsimp [f] at hleC
    rwa [div_le_iff₀ hsq_pos] at hleC

/-- **Unconditional Mutual Incompatibility of Firoozbakht's and Granville's Conjectures**:
Firoozbakht's Conjecture (`p_{n+1}^{1/(n+1)} < p_n^{1/n}`) and Granville's Cramér-model
conjecture (`limsup (p_{n+1} - p_n) / (log p_n)^2 ≥ 2 e^{-γ}`) cannot both hold. -/
theorem not_firoozbakht_and_granville :
    ¬(FiroozbakhtConjecture ∧ GranvilleCramerRefinementConjecture) := by
  rintro ⟨hfir, hgran⟩
  have hc_lt : (1089 : ℝ) / 1000 < granvilleConstant :=
    lt_trans (by norm_num : (1089 : ℝ) / 1000 < 12 / 11) twelve_elevenths_lt_granvilleConstant
  rcases hgran (1089 / 1000) hc_lt 1000000 with ⟨n, hn_mil, hgt⟩
  have hlt := firoozbakht_tail_cramer_bound hfir n hn_mil
  linarith

end TruthMines.FiroozbakhtAndricaPrimeGaps
