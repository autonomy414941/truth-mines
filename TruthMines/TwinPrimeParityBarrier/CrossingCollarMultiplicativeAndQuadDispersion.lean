module

public import TruthMines.TwinPrimeParityBarrier.SubBVDyadicHyperbolaTiling

/-!
# Complete Multiplicativity of the Collar-Sifted Liouville Function, Unconditional Regime-II $m = 1$ & Prime-Power Discharges, and 4-Point Off-Diagonal Extraction

This module sharpens both remaining open analytic inputs of
`twinPrimeConjecture_of_unified_subBV_crossingCollar` at the unified sub-BV window
`(\theta_E, \theta_{U_0}, \theta_{V_0}, \beta) = (10/100, 14/100, 14/100, 27/100)`:

1. **Completely Multiplicative Collar-Sifted Liouville Correlation & Unconditional Discharges in
   `crossingCollarRegimeIISum` (`collarSiftedLiouville`, `collarSiftedLiouville_mul`,
   `crossingCollarRegimeIISum_eq_shiftedPrimes_add_mOne_add_nonPrime`,
   `eventually_crossingCollarMOnePrimeSum_lt`,
   `eventually_abs_crossingCollarNonPrimeVonMangoldtSum_lt`)**:
   - Defines `collarSiftedLiouville P q : \mathbb{N} \to \mathbb{Z}` restricting `liouvilleSign m`
     to integers free of odd prime factors `r \in (P, q)`, and proves **exact complete
     multiplicativity** `collarSiftedLiouville P q (a * b) = collarSiftedLiouville P q a *
     collarSiftedLiouville P q b` for all `a, b : \mathbb{N}`.
   - Splits `crossingCollarRegimeIISum` into:
     (a) `crossingCollarShiftedPrimeSum` (`m \ge 2`, pure primes `p \in (D, N]` with
         `d * q \mid p + 2` and `d * q < p + 2`),
     (b) `crossingCollarMOnePrimeSum` (`m = 1`, `p + 2 = d * q`), and
     (c) `crossingCollarNonPrimeVonMangoldtSum` (proper prime powers `n \in (D, N]`).
   - Discharges **both** `crossingCollarMOnePrimeSum` (`O(N^{37/100}) = o(W)`, contrasting with the
     `\Theta(N / \log N)` divergence of `m = 1` prior to Crossing-Collar Collapse) **and**
     `crossingCollarNonPrimeVonMangoldtSum` (`O(N^{60/100} \log N) = o(W)`) **unconditionally**.

2. **Random-Walk Diagonal Extraction & Universal `-2 * h` Determinant on `positiveShiftBoxFourthMoment`
   (`positiveShiftLinearForm_det_eq_neg_two_mul`, `positiveShiftRandomWalkDiag`,
   `positiveShiftQuadOffDiag`, `positiveShiftBoxFourthMoment_eq_diag_add_quadOffDiag`,
   `eventually_subBV_positiveShiftRandomWalkDiag_le_inv_log59`,
   `twinPrimeConjecture_of_quadOffDiag_and_collarShiftedPrimes`)**:
   - Proves that on consecutive quotient parameters `y = e * k + \tilde{x}` (`\gcd(x, e) = 1`),
     `(x * y + 2) / e = x * k + c_1` and `(x * y + 2) / e + h * y = (x + h * e) * k + c_2` have
     **universal integer determinant `x * c_2 - (x + h * e) * c_1 = -2 * h \ne 0`** (independent
     of `x` and `e`).
   - Splits `positiveShiftBoxFourthMoment` identically into its positive `y_1 = y_2` random-walk
     diagonal `positiveShiftRandomWalkDiag` plus the zero-mean signed 4-point correlation
     `positiveShiftQuadOffDiag`, discharges `positiveShiftRandomWalkDiag` **unconditionally** at
     `\le (1 + \log N)^{-59} (\Delta U)^2 (\Delta V)^2 / e^3` on every
     `b \in subBVLongInnerFineBoxes N`, and upgrades the unified master theorem so only a
     **one-sided upper bound on the signed 4-point correlation `positiveShiftQuadOffDiag`** and a
     **one-sided upper bound on `crossingCollarShiftedPrimeSum`** remain.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Complete Multiplicativity of `collarSiftedLiouville` & Pure Shifted-Prime Regime-II Reduction -/

/-- **Collar-Sifted Liouville Function `g_{P, q} : ℕ → ℤ`**:
Equals `liouvilleSign m` when `m ≥ 1` has no odd prime divisor `r ∈ oddPrimesIoo P q`, and `0`
otherwise (including `m = 0`). -/
def collarSiftedLiouville (P q m : ℕ) : ℤ :=
  if m = 0 then 0
  else if ∀ r ∈ oddPrimesIoo P q, ¬ (r ∣ m) then liouvilleSign m
  else 0

@[simp]
theorem collarSiftedLiouville_zero (P q : ℕ) :
    collarSiftedLiouville P q 0 = 0 := by
  simp [collarSiftedLiouville]

theorem collarSiftedLiouville_of_ne_zero {P q m : ℕ} (hm : m ≠ 0) :
    collarSiftedLiouville P q m =
      if ∀ r ∈ oddPrimesIoo P q, ¬ (r ∣ m) then liouvilleSign m else 0 := by
  unfold collarSiftedLiouville
  simp [hm]

@[simp]
theorem collarSiftedLiouville_one (P q : ℕ) :
    collarSiftedLiouville P q 1 = 1 := by
  rw [collarSiftedLiouville_of_ne_zero one_ne_zero]
  have hno : ∀ r ∈ oddPrimesIoo P q, ¬ (r ∣ 1) := by
    intro r hr h1
    exact ((Finset.mem_filter.mp hr).2.1).not_dvd_one h1
  split_ifs with h
  · unfold liouvilleSign bigOmega; simp
  · exact absurd hno h

/-- **Exact Complete Multiplicativity of `collarSiftedLiouville`** on all `a, b : ℕ`. -/
theorem collarSiftedLiouville_mul (P q a b : ℕ) :
    collarSiftedLiouville P q (a * b) =
      collarSiftedLiouville P q a * collarSiftedLiouville P q b := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
      have hiff :
          (∀ r ∈ oddPrimesIoo P q, ¬ (r ∣ a * b)) ↔
            (∀ r ∈ oddPrimesIoo P q, ¬ (r ∣ a)) ∧ (∀ r ∈ oddPrimesIoo P q, ¬ (r ∣ b)) := by
        constructor
        · intro h
          refine ⟨fun r hr hra => h r hr (dvd_mul_of_dvd_left hra b),
            fun r hr hrb => h r hr (dvd_mul_of_dvd_right hrb a)⟩
        · rintro ⟨h1, h2⟩ r hr hrab
          have hpr : Nat.Prime r := (Finset.mem_filter.mp hr).2.1
          rcases hpr.dvd_mul.mp hrab with hra | hrb
          · exact h1 r hr hra
          · exact h2 r hr hrb
      rw [collarSiftedLiouville_of_ne_zero hab,
        collarSiftedLiouville_of_ne_zero ha,
        collarSiftedLiouville_of_ne_zero hb]
      split_ifs <;> first | exact liouvilleSign_mul ha hb | tauto | ring

theorem abs_collarSiftedLiouville_cast_le_one (P q m : ℕ) :
    |(collarSiftedLiouville P q m : ℝ)| ≤ 1 := by
  unfold collarSiftedLiouville
  split_ifs
  · norm_num
  · rw [abs_liouvilleSign_cast]
  · norm_num

/-- **Pure Shifted-Prime Short-Modulus Crossing-Collar Sum (`m ≥ 2`)**:
Correlates primes `p ∈ (D, N]` (`d * q ∣ p + 2`, `d * q < p + 2`) directly against the 1-bounded
completely multiplicative function `collarSiftedLiouville (regimeIIPrefixCutoff E₀ d) q` at short
moduli `E₀ < d * q < E₀ * z`. -/
noncomputable def crossingCollarShiftedPrimeSum (z E₀ D N : ℕ) : ℝ :=
  ∑ dq ∈ regimeIICrossingPairs z E₀,
    ∑ p ∈ (Finset.Ioc D N).filter
        (fun p => Nat.Prime p ∧ dq.1 * dq.2 ∣ (p + 2) ∧ dq.1 * dq.2 < p + 2),
      (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
        ((p + 2) / (dq.1 * dq.2)) : ℝ)

/-- **`m = 1` Prime Slice of `crossingCollarRegimeIISum`** (`p + 2 = d * q`, at most one prime per
crossing-collar pair `(d, q)`). -/
noncomputable def crossingCollarMOnePrimeSum (z E₀ D N : ℕ) : ℝ :=
  ∑ dq ∈ regimeIICrossingPairs z E₀,
    if dq.1 * dq.2 - 2 ∈ (Finset.Ioc D N).filter Nat.Prime then (1 : ℝ) else 0

/-- **Proper-Prime-Power Slice of `crossingCollarRegimeIISum`** (`n ∈ (D, N]`, `¬ Nat.Prime n`). -/
noncomputable def crossingCollarNonPrimeVonMangoldtSum (z E₀ D N : ℕ) : ℝ :=
  ∑ n ∈ (Finset.Ioc D N).filter (fun n => ¬ Nat.Prime n),
    ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)) *
      (oddHyperbolaRegimeII z E₀ (n + 2) : ℝ)

/-- **Exact Three-Way Decomposition of `crossingCollarRegimeIISum`** into pure shifted primes
(`m ≥ 2`), the `m = 1` slice, and proper prime powers. -/
theorem crossingCollarRegimeIISum_eq_shiftedPrimes_add_mOne_add_nonPrime
    {E₀ D : ℕ} (z N : ℕ) (hE₀ : 1 ≤ E₀) (hD : 1 ≤ D) :
    crossingCollarRegimeIISum z E₀ D N =
      crossingCollarShiftedPrimeSum z E₀ D N +
        crossingCollarMOnePrimeSum z E₀ D N +
        crossingCollarNonPrimeVonMangoldtSum z E₀ D N := by
  classical
  rw [← oddRegimeIIVonMangoldtSum_eq_crossingCollarRegimeIISum z D N hE₀]
  unfold oddRegimeIIVonMangoldtSum
  let term : ℕ → ℝ := fun n =>
    ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)) *
      (oddHyperbolaRegimeII z E₀ (n + 2) : ℝ)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Ioc D N) Nat.Prime term).symm
  change (∑ n ∈ Finset.Ioc D N, term n) = _
  rw [hsplit]
  have hNP : (∑ n ∈ (Finset.Ioc D N).filter (fun n => ¬ Nat.Prime n), term n) =
      crossingCollarNonPrimeVonMangoldtSum z E₀ D N := rfl
  rw [hNP]
  congr 1
  -- Evaluate `term p = (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ)` on `P_set := (Ioc D N).filter Prime`:
  let P_set := (Finset.Ioc D N).filter Nat.Prime
  have hP_eval :
      (∑ p ∈ P_set, term p) =
        ∑ dq ∈ regimeIICrossingPairs z E₀,
          ∑ p ∈ P_set.filter (fun p => dq.1 * dq.2 ∣ (p + 2)),
            (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
              ((p + 2) / (dq.1 * dq.2)) : ℝ) := by
    have hpt : ∀ p ∈ P_set,
        term p =
          ∑ dq ∈ regimeIICrossingPairs z E₀,
            if dq.1 * dq.2 ∣ (p + 2) then
              (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
                ((p + 2) / (dq.1 * dq.2)) : ℝ)
            else 0 := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hp_pr⟩
      have hp_gt1 : 1 < p := lt_of_le_of_lt hD (Finset.mem_Ioc.mp hp_ioc).1
      have hlog_ne : Real.log (p : ℝ) ≠ 0 :=
        ne_of_gt (Real.log_pos (Nat.one_lt_cast.mpr hp_gt1))
      dsimp [term]
      rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr, div_self hlog_ne, one_mul,
        oddHyperbolaRegimeII_eq_crossingCollar_buchstab z hE₀ (by omega : 1 ≤ p + 2)]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ⟨d, q⟩ hdq => ?_
      dsimp
      rcases mem_regimeIICrossingPairs_modulus_bounds hdq with
        ⟨hd1, _, _, hq_pr, _, _, _, _, hsq_dq, _, _, _⟩
      have hd_sq : Squarefree d := hsq_dq.squarefree_of_dvd (dvd_mul_right d q)
      have hdq_pos : 1 ≤ d * q := Nat.mul_pos hd1 hq_pr.pos
      by_cases hdvd : d * q ∣ (p + 2)
      · set m := (p + 2) / (d * q)
        have hmul_m : (d * q) * m = p + 2 := Nat.mul_div_cancel' hdvd
        have hm_ne : m ≠ 0 := by
          intro hm0; rw [hm0, mul_zero] at hmul_m; omega
        have hr_iff :
            (∀ r ∈ oddPrimesIoo (regimeIIPrefixCutoff E₀ d) q, ¬ (r ∣ (p + 2))) ↔
              (∀ r ∈ oddPrimesIoo (regimeIIPrefixCutoff E₀ d) q, ¬ (r ∣ m)) := by
          constructor
          · intro h r hr hrm
            exact h r hr (hmul_m ▸ dvd_mul_of_dvd_right hrm (d * q))
          · intro h r hr hrp
            rw [← hmul_m] at hrp
            rcases Finset.mem_filter.mp hr with ⟨hr_Ioo, hr_pr, _⟩
            rcases Finset.mem_Ioo.mp hr_Ioo with ⟨hP_lt_r, hr_lt_q⟩
            have hmp_lt_r : maxPrimeFac d < r := (max_lt_iff.mp hP_lt_r).1
            have hcop_rd : Nat.Coprime r d :=
              hr_pr.coprime_iff_not_dvd.mpr fun hrd =>
                not_le_of_gt hmp_lt_r (le_maxPrimeFac_of_prime_dvd hd1 hr_pr hrd)
            have hcop_rq : Nat.Coprime r q :=
              hr_pr.coprime_iff_not_dvd.mpr fun hrq => by
                have := ((Nat.dvd_prime hq_pr).mp hrq).resolve_left hr_pr.ne_one
                omega
            exact h r hr ((hcop_rd.mul_right hcop_rq).dvd_of_dvd_mul_left hrp)
        have hsign :
            -(liouvilleSign (p + 2) : ℝ) * (ArithmeticFunction.moebius d : ℝ) =
              (liouvilleSign m : ℝ) := by
          have h1 : p + 2 = d * (q * m) := by rw [← hmul_m, mul_assoc]
          have hqm_pos : 1 ≤ q * m := Nat.mul_pos hq_pr.pos (Nat.pos_of_ne_zero hm_ne)
          have hmul_id := moebius_mul_liouvilleSign_mul_eq hd1 hqm_pos
          rw [← h1, show (if Squarefree d then (1 : ℤ) else 0) = 1 by simp [hd_sq], one_mul, liouvilleSign_prime_mul hq_pr hm_ne] at hmul_id
          have hcast :
              (ArithmeticFunction.moebius d : ℝ) * (liouvilleSign (p + 2) : ℝ) =
                -(liouvilleSign m : ℝ) := by
            exact_mod_cast hmul_id
          linarith only [hcast]
        rw [collarSiftedLiouville_of_ne_zero hm_ne]
        split_ifs <;> first | exact hsign | tauto | (push_cast; ring)
      · simp [hdvd]
    rw [Finset.sum_congr rfl hpt, Finset.sum_comm]
    refine Finset.sum_congr rfl fun dq _ => ?_
    rw [← Finset.sum_filter]
  rw [hP_eval]
  unfold crossingCollarShiftedPrimeSum crossingCollarMOnePrimeSum
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ⟨d, q⟩ hdq => ?_
  dsimp
  rcases mem_regimeIICrossingPairs_modulus_bounds hdq with
    ⟨hd1, _, _, hq_pr, _, _, _, _, _, _, _, _⟩
  have hdq_pos : 1 ≤ d * q := Nat.mul_pos hd1 hq_pr.pos
  -- Split `P_set.filter (d * q ∣ · + 2)` by `d * q < p + 2` vs `¬ (d * q < p + 2)` (`d * q = p + 2`):
  let S_dq := P_set.filter (fun p => d * q ∣ (p + 2))
  let g_fn : ℕ → ℝ := fun p =>
    (collarSiftedLiouville (regimeIIPrefixCutoff E₀ d) q ((p + 2) / (d * q)) : ℝ)
  rw [← Finset.sum_filter_add_sum_filter_not S_dq (fun p => d * q < p + 2) g_fn]
  have hgt_set :
      S_dq.filter (fun p => d * q < p + 2) =
        (Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ d * q ∣ (p + 2) ∧ d * q < p + 2) := by
    ext p
    simp only [S_dq, P_set, Finset.mem_filter]
    tauto
  rw [hgt_set]
  congr 1
  -- Evaluate the complementary `¬ (d * q < p + 2)` (`p + 2 = d * q`) slice:
  by_cases hmem : d * q - 2 ∈ P_set
  · have hdq_ge3 : 3 ≤ d * q := by
      have hp_gt : 1 < d * q - 2 :=
        lt_of_le_of_lt hD (Finset.mem_Ioc.mp (Finset.mem_filter.mp hmem).1).1
      omega
    have hsing : S_dq.filter (fun p => ¬ (d * q < p + 2)) = {d * q - 2} := by
      ext p
      simp only [S_dq, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hdvd⟩, hnot_lt⟩
        have hle : p + 2 ≤ d * q := not_lt.mp hnot_lt
        have hge : d * q ≤ p + 2 := Nat.le_of_dvd (by omega) hdvd
        omega
      · rintro rfl
        have hadd : d * q - 2 + 2 = d * q := Nat.sub_add_cancel (by omega)
        exact ⟨⟨hmem, by rw [hadd]⟩, by omega⟩
    rw [hsing, Finset.sum_singleton]
    dsimp [g_fn, P_set] at hmem ⊢
    have hdiv1 : (d * q - 2 + 2) / (d * q) = 1 := by
      rw [Nat.sub_add_cancel (by omega), Nat.div_self hdq_pos]
    simp [hmem, hdiv1]
  · have hempty : S_dq.filter (fun p => ¬ (d * q < p + 2)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp hnot_lt
      rcases Finset.mem_filter.mp hp with ⟨hpP, hdvd⟩
      have hle : p + 2 ≤ d * q := not_lt.mp hnot_lt
      have hge : d * q ≤ p + 2 := Nat.le_of_dvd (by omega) hdvd
      have hp_eq : p = d * q - 2 := by omega
      subst hp_eq
      exact hmem hpP
    rw [hempty, Finset.sum_empty]
    dsimp [P_set] at hmem
    simp [hmem]

/-- Upper bound `#(regimeIICrossingPairs z E₀) ≤ E₀ * z`. -/
theorem card_regimeIICrossingPairs_le (z E₀ : ℕ) :
    (regimeIICrossingPairs z E₀).card ≤ E₀ * z := by
  have hsub : regimeIICrossingPairs z E₀ ⊆ Finset.Icc 1 E₀ ×ˢ Finset.range z := by
    rintro ⟨d, q⟩ hdq
    rcases mem_regimeIICrossingPairs_modulus_bounds hdq with
      ⟨hd1, hdE, _, _, _, _, hqz, _⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hd1, hdE⟩, Finset.mem_range.mpr hqz⟩
  calc
    (regimeIICrossingPairs z E₀).card ≤ (Finset.Icc 1 E₀ ×ˢ Finset.range z).card :=
      Finset.card_le_card hsub
    _ = E₀ * z := by simp

/-- **Unconditional Sub-Scale Discharge of `crossingCollarMOnePrimeSum` (`O(N^{37/100}) = o(W)`)**:
Unlike the `\Theta(N / \log N)` `m = 1` divergence before Crossing-Collar Collapse,
`crossingCollarMOnePrimeSum` has at most `#(regimeIICrossingPairs) ≤ E₀ * z ≤ N^{37/100}` terms,
vanishing relative to `twinSieveScale C₂ N` unconditionally. -/
theorem eventually_crossingCollarMOnePrimeSum_lt
    {C₂ ε₀ : ℝ} (hC₂ : 0 < C₂) (hε₀ : 0 < ε₀) :
    ∀ᶠ N : ℕ in Filter.atTop,
      0 ≤ crossingCollarMOnePrimeSum
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N ∧
      crossingCollarMOnePrimeSum
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N <
        ε₀ * twinSieveScale C₂ N := by
  let η : ℝ := (63 / 100 : ℝ) / 3
  have hη_pos : 0 < η := by dsimp [η]; norm_num
  let K : ℝ := (1 / η) ^ 2 / (2 * C₂ * ε₀) + 1
  have hrpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ η) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hη_pos).comp tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) < Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1
  filter_upwards [Filter.eventually_ge_atTop 3, hev_log, hrpow.eventually_gt_atTop K]
    with N hN3 hlog1 hNη
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_trans zero_lt_one hlog1
  have hnn :
      0 ≤ crossingCollarMOnePrimeSum
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N := by
    unfold crossingCollarMOnePrimeSum
    refine Finset.sum_nonneg fun _ _ => ?_
    split_ifs <;> norm_num
  refine ⟨hnn, ?_⟩
  have hcard_hi :
      crossingCollarMOnePrimeSum
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N ≤ (N : ℝ) ^ (37 / 100 : ℝ) := by
    unfold crossingCollarMOnePrimeSum
    have h1 :
        (∑ dq ∈ regimeIICrossingPairs ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N),
          if dq.1 * dq.2 - 2 ∈ (Finset.Ioc ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).filter Nat.Prime
          then (1 : ℝ) else 0) ≤
        ((regimeIICrossingPairs ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)).card : ℝ) := by
      calc
        _ ≤ ∑ _dq ∈ regimeIICrossingPairs ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N),
              (1 : ℝ) := Finset.sum_le_sum fun _ _ => by split_ifs <;> norm_num
        _ = _ := by simp
    have h2 :
        ((regimeIICrossingPairs ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)).card : ℝ) ≤
          ((R_scale (10 / 100) N : ℕ) : ℝ) * ((⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ : ℕ) : ℝ) := by
      exact_mod_cast card_regimeIICrossingPairs_le
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
    have hE : ((R_scale (10 / 100) N : ℕ) : ℝ) ≤ (N : ℝ) ^ (10 / 100 : ℝ) :=
      R_scale_cast_le_rpow (by norm_num) hN1
    have hz : ((⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ (27 / 100 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
    calc
      _ ≤ ((R_scale (10 / 100) N : ℕ) : ℝ) * ((⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ : ℕ) : ℝ) :=
        h1.trans h2
      _ ≤ (N : ℝ) ^ (10 / 100 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) :=
        mul_le_mul hE hz (Nat.cast_nonneg _) (Real.rpow_nonneg hN_pos.le _)
      _ = (N : ℝ) ^ (37 / 100 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num
  have hlog_le : Real.log (N : ℝ) ≤ (1 / η) * (N : ℝ) ^ η := by
    have hexp := Real.add_one_le_exp (η * Real.log (N : ℝ))
    have hr : Real.exp (η * Real.log (N : ℝ)) = (N : ℝ) ^ η := by
      rw [Real.rpow_def_of_pos hN_pos, mul_comm]
    rw [hr] at hexp
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hη_pos]
    linarith only [hexp]
  have hlog2_le : (Real.log (N : ℝ)) ^ 2 ≤ (1 / η) ^ 2 * (N : ℝ) ^ ((2 : ℝ) * η) := by
    calc
      (Real.log (N : ℝ)) ^ 2 ≤ ((1 / η) * (N : ℝ) ^ η) ^ 2 :=
        pow_le_pow_left₀ hlog_pos.le hlog_le 2
      _ = (1 / η) ^ 2 * ((N : ℝ) ^ η) ^ 2 := mul_pow _ _ _
      _ = (1 / η) ^ 2 * (N : ℝ) ^ ((2 : ℝ) * η) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ η) 2, ← Real.rpow_mul hN_pos.le]
            congr 2; norm_num
  have hsplit : (N : ℝ) =
      (N : ℝ) ^ (37 / 100 : ℝ) * (N : ℝ) ^ ((2 : ℝ) * η) * (N : ℝ) ^ η := by
    conv_lhs => rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    congr 1; dsimp [η]; norm_num
  have hK_lt : (1 / η) ^ 2 < 2 * C₂ * ε₀ * (N : ℝ) ^ η := by
    have hgt : (1 / η) ^ 2 / (2 * C₂ * ε₀) < (N : ℝ) ^ η := by
      dsimp [K] at hNη; linarith only [hNη]
    have hm := (div_lt_iff₀ (by positivity : 0 < 2 * C₂ * ε₀)).mp hgt
    linarith
  unfold twinSieveScale
  rw [← mul_div_assoc, lt_div_iff₀ (sq_pos_of_pos hlog_pos)]
  calc
    crossingCollarMOnePrimeSum
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N * (Real.log (N : ℝ)) ^ 2
        ≤ (N : ℝ) ^ (37 / 100 : ℝ) * ((1 / η) ^ 2 * (N : ℝ) ^ ((2 : ℝ) * η)) :=
          mul_le_mul hcard_hi hlog2_le (sq_nonneg _) (Real.rpow_nonneg hN_pos.le _)
    _ = ((N : ℝ) ^ (37 / 100 : ℝ) * (N : ℝ) ^ ((2 : ℝ) * η)) * (1 / η) ^ 2 := by ring
    _ < ((N : ℝ) ^ (37 / 100 : ℝ) * (N : ℝ) ^ ((2 : ℝ) * η)) *
          (2 * C₂ * ε₀ * (N : ℝ) ^ η) :=
          mul_lt_mul_of_pos_left hK_lt (by positivity)
    _ = ε₀ * (2 * C₂ * ((N : ℝ) ^ (37 / 100 : ℝ) * (N : ℝ) ^ ((2 : ℝ) * η) * (N : ℝ) ^ η)) := by ring
    _ = ε₀ * (2 * C₂ * (N : ℝ)) := by rw [← hsplit]

/-- Pointwise bound `|(oddHyperbolaRegimeII z E₀ k : ℝ)| ≤ 1 + E₀` for all `1 ≤ k`. -/
theorem abs_oddHyperbolaRegimeII_cast_le
    {k : ℕ} (z E₀ : ℕ) (hk : 1 ≤ k) :
    |(oddHyperbolaRegimeII z E₀ k : ℝ)| ≤ 1 + (E₀ : ℝ) := by
  classical
  have hrel := oddRough_liouvilleSign_eq_sieveWeight_add_regimeII z E₀ hk
  have heq :
      (oddHyperbolaRegimeII z E₀ k : ℝ) =
        (if IsOddRough z k then (liouvilleSign k : ℝ) else 0) -
          oddSieveWeight (smoothShortOddModuli z E₀)
            (fun e => (ArithmeticFunction.moebius e : ℝ)) k * (liouvilleSign k : ℝ) := by
    linarith only [hrel]
  rw [heq]
  have h1 : |(if IsOddRough z k then (liouvilleSign k : ℝ) else 0)| ≤ 1 := by
    split_ifs
    · rw [abs_liouvilleSign_cast]
    · norm_num
  have h2 :
      |oddSieveWeight (smoothShortOddModuli z E₀)
        (fun e => (ArithmeticFunction.moebius e : ℝ)) k * (liouvilleSign k : ℝ)| ≤ (E₀ : ℝ) := by
    rw [abs_mul, abs_liouvilleSign_cast, mul_one]
    unfold oddSieveWeight
    have hsub : smoothShortOddModuli z E₀ ⊆ Finset.Icc 1 E₀ :=
      (smoothShortOddModuli_subset_shortOddModuli z E₀).trans (Finset.filter_subset _ _)
    calc
      |∑ e ∈ smoothShortOddModuli z E₀,
          if e ∣ k then (ArithmeticFunction.moebius e : ℝ) else 0|
          ≤ ∑ e ∈ smoothShortOddModuli z E₀,
              |if e ∣ k then (ArithmeticFunction.moebius e : ℝ) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ smoothShortOddModuli z E₀, (1 : ℝ) := by
            refine Finset.sum_le_sum fun e _ => ?_
            split_ifs
            · exact abs_moebius_cast_le_one e
            · norm_num
      _ = ((smoothShortOddModuli z E₀).card : ℝ) := by simp
      _ ≤ ((Finset.Icc 1 E₀).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ = (E₀ : ℝ) := by simp
  exact (abs_sub _ _).trans (add_le_add h1 h2)

/-- **Unconditional Sub-Scale Discharge of `crossingCollarNonPrimeVonMangoldtSum`
(`O(N^{60/100} \log N) = o(W)`)**:
At `E₀ = R_scale (10/100) N`, proper prime powers contribute at most
`(1 + N^{10/100}) * √N * log₂ N ≪ N^{60/100} log N < ε₀ * twinSieveScale C₂ N` unconditionally. -/
theorem eventually_abs_crossingCollarNonPrimeVonMangoldtSum_lt
    {C₂ ε₀ : ℝ} (hC₂ : 0 < C₂) (hε₀ : 0 < ε₀) :
    ∀ᶠ N : ℕ in Filter.atTop,
      |crossingCollarNonPrimeVonMangoldtSum
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N| <
        ε₀ * twinSieveScale C₂ N := by
  let η : ℝ := (40 / 100 : ℝ) / 4
  have hη_pos : 0 < η := by dsimp [η]; norm_num
  let K : ℝ := 3 * (1 / η) ^ 3 / (2 * C₂ * ε₀) + 1
  have hr27 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hrη : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ η) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop hη_pos).comp tendsto_natCast_atTop_atTop
  have hev_log : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) < Real.log (N : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 1
  filter_upwards [Filter.eventually_ge_atTop 3, hr27.eventually_ge_atTop 2,
    hev_log, hrη.eventually_gt_atTop K] with N hN3 h27 hlog1 hNη
  have hN1 : 1 ≤ N := by omega
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hlog_pos : 0 < Real.log (N : ℝ) := lt_trans zero_lt_one hlog1
  let D := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  let E₀ := R_scale (10 / 100) N
  have hD1 : 1 ≤ D := le_trans (by decide : 1 ≤ 2) (Nat.le_floor h27)
  -- Bound `|crossingCollarNonPrimeVonMangoldtSum| ≤ (1 + E₀) * (N.sqrt * Nat.log 2 N)`:
  let F := (Finset.Ioc D N).filter (fun n => ¬ Nat.Prime n)
  let F_nz := F.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0)
  have hsum_eq :
      crossingCollarNonPrimeVonMangoldtSum D E₀ D N =
        ∑ n ∈ F_nz,
          ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)) *
            (oddHyperbolaRegimeII D E₀ (n + 2) : ℝ) := by
    unfold crossingCollarNonPrimeVonMangoldtSum
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hnz : ArithmeticFunction.vonMangoldt n ≠ 0
    · simp [hnz]
    · push Not at hnz; simp [hnz]
  have hsub : F_nz ⊆ properPrimePowersUpTo N := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnF, hnz⟩
    rcases Finset.mem_filter.mp hnF with ⟨hnIoc, hnp⟩
    rcases Finset.mem_Ioc.mp hnIoc with ⟨hDn, hnN⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hnN⟩,
      ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnz, hnp⟩
  have habs_le :
      |crossingCollarNonPrimeVonMangoldtSum D E₀ D N| ≤
        (1 + (E₀ : ℝ)) * ((N.sqrt * Nat.log 2 N : ℕ) : ℝ) := by
    rw [hsum_eq]
    calc
      |∑ n ∈ F_nz,
          ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)) *
            (oddHyperbolaRegimeII D E₀ (n + 2) : ℝ)|
          ≤ ∑ n ∈ F_nz,
              |((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)) *
                (oddHyperbolaRegimeII D E₀ (n + 2) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ F_nz, (1 + (E₀ : ℝ)) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hnIoc := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
            have hn_gt1 : (1 : ℝ) < (n : ℝ) :=
              Nat.one_lt_cast.mpr (lt_of_le_of_lt hD1 (Finset.mem_Ioc.mp hnIoc).1)
            have hlog_n : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
            have hdiv_nn : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ) :=
              div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_n.le
            have hdiv_le1 : (ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ) ≤ 1 :=
              (div_le_one hlog_n).mpr ArithmeticFunction.vonMangoldt_le_log
            rw [abs_mul, abs_of_nonneg hdiv_nn]
            calc
              ((ArithmeticFunction.vonMangoldt n : ℝ) / Real.log (n : ℝ)) *
                  |(oddHyperbolaRegimeII D E₀ (n + 2) : ℝ)|
                  ≤ 1 * (1 + (E₀ : ℝ)) :=
                    mul_le_mul hdiv_le1
                      (abs_oddHyperbolaRegimeII_cast_le D E₀ (by omega))
                      (abs_nonneg _) zero_le_one
              _ = 1 + (E₀ : ℝ) := one_mul _
      _ = (F_nz.card : ℝ) * (1 + (E₀ : ℝ)) := by simp; ring
      _ = (1 + (E₀ : ℝ)) * (F_nz.card : ℝ) := mul_comm _ _
      _ ≤ (1 + (E₀ : ℝ)) * ((N.sqrt * Nat.log 2 N : ℕ) : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact_mod_cast (Finset.card_le_card hsub).trans (properPrimePowersUpTo_card_le N)
  -- Convert `(1 + E₀) * √N * log₂ N ≤ 3 * N^{60/100} * Real.log N`:
  have h1E_le : 1 + (E₀ : ℝ) ≤ 2 * (N : ℝ) ^ (10 / 100 : ℝ) := by
    have hE : (E₀ : ℝ) ≤ (N : ℝ) ^ (10 / 100 : ℝ) := R_scale_cast_le_rpow (by norm_num) hN1
    have h1_r : (1 : ℝ) ≤ (N : ℝ) ^ (10 / 100 : ℝ) := Real.one_le_rpow hN1_r (by norm_num)
    linarith only [hE, h1_r]
  have hsqrt_le : (N.sqrt : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq_nat : N.sqrt * N.sqrt ≤ N := Nat.sqrt_le N
    have hsq_r : (N.sqrt : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      have hr : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (N : ℝ) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
        norm_num
      rw [hr]
      have hc : ((N.sqrt * N.sqrt : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hsq_nat
      simpa [sq] using hc
    by_contra hgt
    push Not at hgt
    have := pow_lt_pow_left₀ hgt (Real.rpow_nonneg hN_pos.le _) (by decide : 2 ≠ 0)
    linarith only [hsq_r, this]
  have hlog2N_le : ((Nat.log 2 N : ℕ) : ℝ) ≤ (3 / 2 : ℝ) * Real.log (N : ℝ) := by
    set L2 := Nat.log 2 N
    have h2L : 2 ^ L2 ≤ N := Nat.pow_log_le_self 2 (by omega)
    have hL_log : (L2 : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
      have h := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ L2 : ℕ) : ℝ))
        (by exact_mod_cast h2L : ((2 ^ L2 : ℕ) : ℝ) ≤ (N : ℝ))
      simpa [Nat.cast_pow, Real.log_pow] using h
    nlinarith [hL_log, two_div_three_le_log_two]
  have h60_le :
      |crossingCollarNonPrimeVonMangoldtSum D E₀ D N| ≤
        3 * (N : ℝ) ^ (60 / 100 : ℝ) * Real.log (N : ℝ) := by
    have hprod_nat : ((N.sqrt * Nat.log 2 N : ℕ) : ℝ) ≤
        (N : ℝ) ^ (1 / 2 : ℝ) * ((3 / 2 : ℝ) * Real.log (N : ℝ)) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hsqrt_le hlog2N_le (Nat.cast_nonneg _) (Real.rpow_nonneg hN_pos.le _)
    have h10_50 : (N : ℝ) ^ (10 / 100 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) =
        (N : ℝ) ^ (60 / 100 : ℝ) := by
      rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    calc
      |crossingCollarNonPrimeVonMangoldtSum D E₀ D N|
          ≤ (2 * (N : ℝ) ^ (10 / 100 : ℝ)) *
              ((N : ℝ) ^ (1 / 2 : ℝ) * ((3 / 2 : ℝ) * Real.log (N : ℝ))) :=
            habs_le.trans (mul_le_mul h1E_le hprod_nat (Nat.cast_nonneg _) (by positivity))
      _ = 3 * ((N : ℝ) ^ (10 / 100 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ)) * Real.log (N : ℝ) := by ring
      _ = 3 * (N : ℝ) ^ (60 / 100 : ℝ) * Real.log (N : ℝ) := by rw [h10_50]
  have hlog_le : Real.log (N : ℝ) ≤ (1 / η) * (N : ℝ) ^ η := by
    have hexp := Real.add_one_le_exp (η * Real.log (N : ℝ))
    have hr : Real.exp (η * Real.log (N : ℝ)) = (N : ℝ) ^ η := by
      rw [Real.rpow_def_of_pos hN_pos, mul_comm]
    rw [hr] at hexp
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hη_pos]
    linarith only [hexp]
  have hlog3_le : (Real.log (N : ℝ)) ^ 3 ≤ (1 / η) ^ 3 * (N : ℝ) ^ ((3 : ℝ) * η) := by
    calc
      (Real.log (N : ℝ)) ^ 3 ≤ ((1 / η) * (N : ℝ) ^ η) ^ 3 :=
        pow_le_pow_left₀ hlog_pos.le hlog_le 3
      _ = (1 / η) ^ 3 * ((N : ℝ) ^ η) ^ 3 := mul_pow _ _ _
      _ = (1 / η) ^ 3 * (N : ℝ) ^ ((3 : ℝ) * η) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ η) 3, ← Real.rpow_mul hN_pos.le]
            congr 2; norm_num
  have hsplit : (N : ℝ) =
      (N : ℝ) ^ (60 / 100 : ℝ) * (N : ℝ) ^ ((3 : ℝ) * η) * (N : ℝ) ^ η := by
    conv_lhs => rw [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
    congr 1; dsimp [η]; norm_num
  have hK_lt : 3 * (1 / η) ^ 3 < 2 * C₂ * ε₀ * (N : ℝ) ^ η := by
    have hgt : 3 * (1 / η) ^ 3 / (2 * C₂ * ε₀) < (N : ℝ) ^ η := by
      dsimp [K] at hNη; linarith only [hNη]
    have hm := (div_lt_iff₀ (by positivity : 0 < 2 * C₂ * ε₀)).mp hgt
    linarith
  unfold twinSieveScale
  rw [← mul_div_assoc, lt_div_iff₀ (sq_pos_of_pos hlog_pos)]
  calc
    |crossingCollarNonPrimeVonMangoldtSum D E₀ D N| * (Real.log (N : ℝ)) ^ 2
        ≤ (3 * (N : ℝ) ^ (60 / 100 : ℝ) * Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right h60_le (sq_nonneg _)
    _ = 3 * (N : ℝ) ^ (60 / 100 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by ring
    _ ≤ 3 * (N : ℝ) ^ (60 / 100 : ℝ) * ((1 / η) ^ 3 * (N : ℝ) ^ ((3 : ℝ) * η)) :=
          mul_le_mul_of_nonneg_left hlog3_le (by positivity)
    _ = ((N : ℝ) ^ (60 / 100 : ℝ) * (N : ℝ) ^ ((3 : ℝ) * η)) * (3 * (1 / η) ^ 3) := by ring
    _ < ((N : ℝ) ^ (60 / 100 : ℝ) * (N : ℝ) ^ ((3 : ℝ) * η)) *
          (2 * C₂ * ε₀ * (N : ℝ) ^ η) :=
          mul_lt_mul_of_pos_left hK_lt (by positivity)
    _ = ε₀ * (2 * C₂ * ((N : ℝ) ^ (60 / 100 : ℝ) * (N : ℝ) ^ ((3 : ℝ) * η) * (N : ℝ) ^ η)) := by ring
    _ = ε₀ * (2 * C₂ * (N : ℝ)) := by rw [← hsplit]

/-! ### Part 2: Universal `-2 * h` Determinant, Random-Walk Diagonal Extraction & 4-Point Quad Dispersion -/

/-- **Universal `-2 * h` Integer Determinant of Divided-Out-`e` Positive-Shift Binary Linear Forms**:
For `1 ≤ e`, `Nat.Coprime x e`, and `h : ℕ`, parameterizing `y = e * k + partnerModTwo e (x % e)`
yields `(x * y + 2) / e = x * k + c₁` and `(x * y + 2) / e + h * y = (x + h * e) * k + c₂` with
`c₁ = fiberLinearIntercept e x (x % e)`, `c₂ = fiberLinearIntercept e (x + h * e) (x % e) =
c₁ + h * partnerModTwo e (x % e)`, and **exact integer determinant
`x * c₂ - (x + h * e) * c₁ = -2 * h`** (`≠ 0` whenever `1 ≤ h`). -/
theorem positiveShiftLinearForm_det_eq_neg_two_mul
    {e x : ℕ} (he : 1 ≤ e) (hcop : Nat.Coprime x e) (h : ℕ) :
    let a := x % e
    let b := partnerModTwo e a
    let c₁ := fiberLinearIntercept e x a
    let c₂ := fiberLinearIntercept e (x + h * e) a
    c₂ = c₁ + h * b ∧
      (∀ k : ℕ,
        (x * (e * k + b) + 2) / e = x * k + c₁ ∧
        (x * (e * k + b) + 2) / e + h * (e * k + b) = (x + h * e) * k + c₂) ∧
      (x : ℤ) * (c₂ : ℤ) - ((x + h * e : ℕ) : ℤ) * (c₁ : ℤ) = -2 * (h : ℤ) := by
  dsimp only
  set a := x % e
  have hcop_a : Nat.Coprime a e := by
    rw [Nat.Coprime]
    let g := Nat.gcd a e
    have hga : g ∣ a := Nat.gcd_dvd_left a e
    have hge : g ∣ e := Nat.gcd_dvd_right a e
    have hgx : g ∣ x := by
      have hdiv_mod := Nat.div_add_mod x e
      rw [← hdiv_mod]
      exact dvd_add (dvd_mul_of_dvd_left hge (x / e)) hga
    have hg1 : g ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hgx hge
    exact Nat.eq_one_of_dvd_one hg1
  have hmod_x : x % e = a % e := (Nat.mod_mod x e).symm
  have hmod_xh : (x + h * e) % e = a % e := by
    rw [Nat.add_mul_mod_self_right]
    exact hmod_x
  set b := partnerModTwo e a
  set c₁ := fiberLinearIntercept e x a
  set c₂ := fiberLinearIntercept e (x + h * e) a
  have hlin₁ := mul_partnerModTwo_linearForm_eq he hcop_a hmod_x
  have hlin₂ := mul_partnerModTwo_linearForm_eq he hcop_a hmod_xh
  have hec₁ : e * c₁ = x * b + 2 := by
    have h0 := (hlin₁ 0).2
    simpa only [mul_zero, zero_add] using h0.symm
  have hec₂ : e * c₂ = (x + h * e) * b + 2 := by
    have h0 := (hlin₂ 0).2
    simpa only [mul_zero, zero_add] using h0.symm
  have hc₂_eq : c₂ = c₁ + h * b := by
    apply mul_left_cancel₀ (by omega : e ≠ 0)
    calc
      e * c₂ = (x + h * e) * b + 2 := hec₂
      _ = (x * b + 2) + e * (h * b) := by ring
      _ = e * c₁ + e * (h * b) := by rw [hec₁]
      _ = e * (c₁ + h * b) := (Nat.mul_add e c₁ (h * b)).symm
  refine ⟨hc₂_eq, fun k => ?_, ?_⟩
  · have hk₁ : (x * (e * k + b) + 2) / e = x * k + c₁ := by
      rw [(hlin₁ k).2, Nat.mul_div_right _ he]
    refine ⟨hk₁, ?_⟩
    rw [hk₁, hc₂_eq]
    ring
  · have he_z_ne : (e : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    apply mul_left_cancel₀ he_z_ne
    have h1_z : (e : ℤ) * (c₁ : ℤ) = (x : ℤ) * (b : ℤ) + 2 := by exact_mod_cast hec₁
    have h2_z : (e : ℤ) * (c₂ : ℤ) = ((x + h * e : ℕ) : ℤ) * (b : ℤ) + 2 := by
      exact_mod_cast hec₂
    have hxh_z : ((x + h * e : ℕ) : ℤ) = (x : ℤ) + (h : ℤ) * (e : ℤ) := by push_cast; ring
    calc
      (e : ℤ) * ((x : ℤ) * (c₂ : ℤ) - ((x + h * e : ℕ) : ℤ) * (c₁ : ℤ))
          = (x : ℤ) * ((e : ℤ) * (c₂ : ℤ)) -
              ((x + h * e : ℕ) : ℤ) * ((e : ℤ) * (c₁ : ℤ)) := by ring
      _ = (x : ℤ) * (((x + h * e : ℕ) : ℤ) * (b : ℤ) + 2) -
            ((x + h * e : ℕ) : ℤ) * ((x : ℤ) * (b : ℤ) + 2) := by rw [h1_z, h2_z]
      _ = (e : ℤ) * (-2 * (h : ℤ)) := by rw [hxh_z]; ring

/-- **`y₁ = y₂` Random-Walk Diagonal of `positiveShiftBoxFourthMoment`**:
Accounts for the positive `y₁ = y₂` squares inside `positiveShiftBoxFourthMoment` (restricted to
`Nat.Coprime x e`, since non-coprime `x` have empty fibers for odd `e`). -/
noncomputable def positiveShiftRandomWalkDiag (X₁ X₂ Y₁ Y₂ e : ℕ) : ℝ :=
  2 * ∑ h ∈ Finset.Icc 1 ((X₂ - X₁) / e),
    ∑ x ∈ (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e),
      (((Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2))).card : ℝ)

/-- **Zero-Mean Signed 4-Point Off-Diagonal Correlation `positiveShiftQuadOffDiag`** (`y₁ ≠ y₂`). -/
noncomputable def positiveShiftQuadOffDiag (X₁ X₂ Y₁ Y₂ e : ℕ) : ℝ :=
  2 * ∑ h ∈ Finset.Icc 1 ((X₂ - X₁) / e),
    ∑ x ∈ (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e),
      ∑ y₁ ∈ (Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2)),
        ∑ y₂ ∈ ((Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2))).erase y₁,
          (liouvilleSign ((x * y₁ + 2) / e) : ℝ) *
            (liouvilleSign ((x * y₁ + 2) / e + h * y₁) : ℝ) *
            (liouvilleSign ((x * y₂ + 2) / e) : ℝ) *
            (liouvilleSign ((x * y₂ + 2) / e + h * y₂) : ℝ)

/-- **Exact Diagonal + 4-Point Off-Diagonal Split of `positiveShiftBoxFourthMoment`** for odd `e`. -/
theorem positiveShiftBoxFourthMoment_eq_diag_add_quadOffDiag
    {e : ℕ} (X₁ X₂ Y₁ Y₂ : ℕ) (hodd : e % 2 = 1) :
    positiveShiftBoxFourthMoment X₁ X₂ Y₁ Y₂ e =
      positiveShiftRandomWalkDiag X₁ X₂ Y₁ Y₂ e +
        positiveShiftQuadOffDiag X₁ X₂ Y₁ Y₂ e := by
  unfold positiveShiftBoxFourthMoment positiveShiftRandomWalkDiag positiveShiftQuadOffDiag
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  -- Restrict `x ∈ Ioc X₁ (X₂ - h * e)` to `Nat.Coprime x e`:
  let X_set := Finset.Ioc X₁ (X₂ - h * e)
  have hcop_filter :
      (∑ x ∈ X_set,
        (∑ y ∈ (Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2)),
          (liouvilleSign ((x * y + 2) / e) : ℝ) *
            (liouvilleSign ((x * y + 2) / e + h * y) : ℝ)) ^ 2) =
      ∑ x ∈ X_set.filter (fun x => Nat.Coprime x e),
        (∑ y ∈ (Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2)),
          (liouvilleSign ((x * y + 2) / e) : ℝ) *
            (liouvilleSign ((x * y + 2) / e + h * y) : ℝ)) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ X_set) fun x _ hnot => ?_
    have hnot_cop : ¬ Nat.Coprime x e := fun hc =>
      hnot (Finset.mem_filter.mpr ⟨‹x ∈ X_set›, hc⟩)
    have hempty : (Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro y _ hdvd
      exact hnot_cop (coprime_of_odd_of_dvd_mul_add_two hodd hdvd).1
    rw [hempty, Finset.sum_empty]; norm_num
  rw [hcop_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  let S := (Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2))
  let f : ℕ → ℝ := fun y =>
    (liouvilleSign ((x * y + 2) / e) : ℝ) * (liouvilleSign ((x * y + 2) / e + h * y) : ℝ)
  have hfsq : ∀ y ∈ S, f y * f y = 1 := by
    intro y _
    dsimp [f]
    have h1 := liouvilleSign_cast_sq ((x * y + 2) / e)
    have h2 := liouvilleSign_cast_sq ((x * y + 2) / e + h * y)
    calc
      ((liouvilleSign ((x * y + 2) / e) : ℝ) * (liouvilleSign ((x * y + 2) / e + h * y) : ℝ)) *
          ((liouvilleSign ((x * y + 2) / e) : ℝ) * (liouvilleSign ((x * y + 2) / e + h * y) : ℝ))
          = ((liouvilleSign ((x * y + 2) / e) : ℝ) ^ 2) *
              ((liouvilleSign ((x * y + 2) / e + h * y) : ℝ) ^ 2) := by ring
      _ = 1 := by rw [h1, h2, one_mul]
  change (∑ y ∈ S, f y) ^ 2 =
    (S.card : ℝ) + ∑ y₁ ∈ S, ∑ y₂ ∈ S.erase y₁,
      (liouvilleSign ((x * y₁ + 2) / e) : ℝ) *
        (liouvilleSign ((x * y₁ + 2) / e + h * y₁) : ℝ) *
        (liouvilleSign ((x * y₂ + 2) / e) : ℝ) *
        (liouvilleSign ((x * y₂ + 2) / e + h * y₂) : ℝ)
  rw [sq, Finset.sum_mul]
  have hrow : ∀ y₁ ∈ S,
      f y₁ * (∑ y₂ ∈ S, f y₂) =
        1 + ∑ y₂ ∈ S.erase y₁,
          ((liouvilleSign ((x * y₁ + 2) / e) : ℝ) *
            (liouvilleSign ((x * y₁ + 2) / e + h * y₁) : ℝ) *
            (liouvilleSign ((x * y₂ + 2) / e) : ℝ) *
            (liouvilleSign ((x * y₂ + 2) / e + h * y₂) : ℝ)) := by
    intro y₁ hy₁
    rw [Finset.mul_sum, ← Finset.add_sum_erase S (fun y₂ => f y₁ * f y₂) hy₁, hfsq y₁ hy₁]
    congr 1
    refine Finset.sum_congr rfl fun y₂ _ => ?_
    dsimp [f]; ring
  rw [Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
  simp

/-- **Unconditional Upper Bound on `positiveShiftRandomWalkDiag`**:
Whenever `e` is odd and `e ≤ Y₂ - Y₁`,
`positiveShiftRandomWalkDiag X₁ X₂ Y₁ Y₂ e ≤ ((4 * e) / (Y₂ - Y₁)) * ((X₂ - X₁)^2 * (Y₂ - Y₁)^2) / e^3`. -/
theorem positiveShiftRandomWalkDiag_le
    {X₁ X₂ Y₁ Y₂ e : ℕ} (hodd : e % 2 = 1) (heY : e ≤ Y₂ - Y₁) :
    positiveShiftRandomWalkDiag X₁ X₂ Y₁ Y₂ e ≤
      ((4 * (e : ℝ)) / ((Y₂ - Y₁ : ℕ) : ℝ)) *
        (((X₂ - X₁ : ℕ) : ℝ) ^ 2 * ((Y₂ - Y₁ : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by
  have he : 1 ≤ e := by omega
  have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he
  have hY_pos : (0 : ℝ) < ((Y₂ - Y₁ : ℕ) : ℝ) := Nat.cast_pos.mpr (le_trans he heY)
  have heY_r : (e : ℝ) ≤ ((Y₂ - Y₁ : ℕ) : ℝ) := Nat.cast_le.mpr heY
  unfold positiveShiftRandomWalkDiag
  -- For each coprime `x`, the `y`-fiber equals `residueFiber (Ioc Y₁ Y₂) e (partnerModTwo e (x % e))`:
  have hcard_y : ∀ x : ℕ, Nat.Coprime x e →
      (((Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2))).card : ℝ) ≤
        2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ) := by
    intro x hcop
    set a := x % e
    have hcop_a : Nat.Coprime a e := by
      rw [Nat.Coprime]
      let g := Nat.gcd a e
      have hga : g ∣ a := Nat.gcd_dvd_left a e
      have hge : g ∣ e := Nat.gcd_dvd_right a e
      have hgx : g ∣ x := by
        rw [← Nat.div_add_mod x e]
        exact dvd_add (dvd_mul_of_dvd_left hge (x / e)) hga
      exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hgx hge)
    have hfib_eq :
        (Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2)) =
          residueFiber (Finset.Ioc Y₁ Y₂) e (partnerModTwo e a) := by
      ext y
      simp only [residueFiber, Finset.mem_filter]
      refine and_congr_right fun _ => ?_
      exact dvd_mul_add_two_iff_partnerModTwo y he hcop_a (Nat.mod_mod x e).symm
    rw [hfib_eq]
    have hb_lt : partnerModTwo e a < e := partnerModTwo_lt he hcop_a
    have hnat := (card_residueFiber_Ioc_bounds Y₁ Y₂ he hb_lt).2
    have h1 : (((Y₂ - Y₁) / e + 1 : ℕ) : ℝ) ≤ ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ) + 1 := by
      push_cast
      linarith [Nat.cast_div_le (m := Y₂ - Y₁) (n := e) (α := ℝ)]
    have h2 : ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ) + 1 ≤ 2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ) := by
      rw [le_div_iff₀ he_pos]
      have : (((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ) + 1) * (e : ℝ) =
          ((Y₂ - Y₁ : ℕ) : ℝ) + (e : ℝ) := by
        field_simp [ne_of_gt he_pos]
      rw [this]; linarith only [heY_r]
    exact (Nat.cast_le.mpr hnat).trans (h1.trans h2)
  have hh_each : ∀ h ∈ Finset.Icc 1 ((X₂ - X₁) / e),
      (∑ x ∈ (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e),
        (((Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2))).card : ℝ)) ≤
      ((X₂ - X₁ : ℕ) : ℝ) * (2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ)) := by
    intro h _
    have hx_sub :
        (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e) ⊆
          Finset.Ioc X₁ X₂ :=
      (Finset.filter_subset _ _).trans (Finset.Ioc_subset_Ioc_right (Nat.sub_le X₂ (h * e)))
    calc
      (∑ x ∈ (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e),
        (((Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2))).card : ℝ))
          ≤ ∑ _x ∈ (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e),
              (2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ)) :=
            Finset.sum_le_sum fun x hx => hcard_y x (Finset.mem_filter.mp hx).2
      _ = (((Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e)).card : ℝ) *
            (2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ)) := by simp
      _ ≤ ((X₂ - X₁ : ℕ) : ℝ) * (2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hc := Finset.card_le_card hx_sub
            rw [Nat.card_Ioc] at hc
            exact Nat.cast_le.mpr hc
  have hH_card : ((Finset.Icc 1 ((X₂ - X₁) / e)).card : ℝ) ≤ ((X₂ - X₁ : ℕ) : ℝ) / (e : ℝ) := by
    rw [Nat.card_Icc]
    have hsimp : (X₂ - X₁) / e + 1 - 1 = (X₂ - X₁) / e := Nat.add_sub_cancel _ 1
    rw [hsimp]
    exact Nat.cast_div_le
  calc
    2 * ∑ h ∈ Finset.Icc 1 ((X₂ - X₁) / e),
        ∑ x ∈ (Finset.Ioc X₁ (X₂ - h * e)).filter (fun x => Nat.Coprime x e),
          (((Finset.Ioc Y₁ Y₂).filter (fun y => e ∣ (x * y + 2))).card : ℝ)
        ≤ 2 * ∑ _h ∈ Finset.Icc 1 ((X₂ - X₁) / e),
            (((X₂ - X₁ : ℕ) : ℝ) * (2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ))) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hh_each) zero_le_two
    _ = 2 * (((Finset.Icc 1 ((X₂ - X₁) / e)).card : ℝ) *
          (((X₂ - X₁ : ℕ) : ℝ) * (2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ)))) := by simp
    _ ≤ 2 * ((((X₂ - X₁ : ℕ) : ℝ) / (e : ℝ)) *
          (((X₂ - X₁ : ℕ) : ℝ) * (2 * ((Y₂ - Y₁ : ℕ) : ℝ) / (e : ℝ)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hH_card (by positivity)) zero_le_two
    _ = ((4 * (e : ℝ)) / ((Y₂ - Y₁ : ℕ) : ℝ)) *
          (((X₂ - X₁ : ℕ) : ℝ) ^ 2 * ((Y₂ - Y₁ : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by
          field_simp [ne_of_gt he_pos, ne_of_gt hY_pos]; ring

open Classical in
/-- **Unconditional Exponent-`59` Discharge of `positiveShiftRandomWalkDiag` on `subBVFineBoxes N`**:
On every `b ∈ subBVFineBoxes N` and `e ∈ smoothShortOddModuli ⌊N^{27/100}⌋₊ (R_scale (10/100) N)`,
the `y₁ = y₂` random-walk diagonal inside `positiveShiftBoxFourthMoment` is unconditionally bounded
by `(1 / (1 + log N)^59) * ((ΔU)^2 * (ΔV)^2) / e^3`. -/
theorem eventually_subBV_positiveShiftRandomWalkDiag_le_inv_log59 :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ b ∈ subBVFineBoxes N,
        ∀ e ∈ smoothShortOddModuli ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N),
          positiveShiftRandomWalkDiag
            (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e ≤
            (1 / (1 + Real.log (N : ℝ)) ^ 59) *
              (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by
  filter_upwards [Filter.eventually_ge_atTop 3,
    eventually_fineSubdivExp_le_subBVCutoffExp,
    eventually_R_scale_10_le_min_subBV_width,
    eventually_four_mul_R_scale_10_mul_log59_le_min_subBV_width]
    with N hN3 hrk hR_min h4_min b hb e he
  have hN1 : 1 ≤ N := by omega
  have he_short := smoothShortOddModuli_subset_shortOddModuli
    ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N) he
  rcases Finset.mem_filter.mp he_short with ⟨he_Icc, hodd⟩
  rcases Finset.mem_Icc.mp he_Icc with ⟨he1, he_hi⟩
  rcases mem_subBVFineBoxes_unpack hb with
    ⟨ℓ_u, i_u, ℓ_v, i_v, hbeq, _, _, hℓv, _, _, _⟩
  have hk_lv : subBVCutoffExp N ≤ ℓ_v := (Finset.mem_Icc.mp hℓv).1
  have hΔV_ge : 2 ^ (subBVCutoffExp N - fineSubdivExp N) ≤ concreteV₂ N b - concreteV₁ N b := by
    rw [hbeq]; unfold concreteV₁ concreteV₂
    simp only [decodeBoxIdx_encodeBoxIdx, dyadSubHi_sub_dyadSubLo]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right hk_lv _)
  have heV : e ≤ concreteV₂ N b - concreteV₁ N b := he_hi.trans (hR_min.trans hΔV_ge)
  have hdiag := positiveShiftRandomWalkDiag_le
    (X₁ := concreteU₁ N b) (X₂ := concreteU₂ N b) hodd heV
  have hΔV_pos : (0 : ℝ) < ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (le_trans he1 heV)
  have h1log_pos : (0 : ℝ) < (1 + Real.log (N : ℝ)) ^ 59 := by
    have hlog_nn : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN1)
    exact pow_pos (by linarith only [hlog_nn]) 59
  have hratio_le :
      (4 * (e : ℝ)) / ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ≤
        1 / (1 + Real.log (N : ℝ)) ^ 59 := by
    rw [div_le_div_iff₀ hΔV_pos h1log_pos, one_mul]
    calc
      4 * (e : ℝ) * (1 + Real.log (N : ℝ)) ^ 59
          ≤ 4 * ((R_scale (10 / 100) N : ℕ) : ℝ) * (1 + Real.log (N : ℝ)) ^ 59 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr he_hi) (by norm_num)) h1log_pos.le
      _ ≤ ((2 ^ (subBVCutoffExp N - fineSubdivExp N) : ℕ) : ℝ) := h4_min
      _ ≤ ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := Nat.cast_le.mpr hΔV_ge
  have hmass_nn :
      (0 : ℝ) ≤ (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
        ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by
    positivity
  rw [mul_div_assoc] at hdiag ⊢
  exact hdiag.trans (mul_le_mul_of_nonneg_right hratio_le hmass_nn)

open Classical in
/-- **Upgraded Unified Sub-BV Master Reduction to `TwinPrimeConjecture` ($H_1 = 2$)**:
Discharges three additional terms **unconditionally** beyond
`twinPrimeConjecture_of_unified_subBV_crossingCollar`:
1. The `y₁ = y₂` random-walk diagonal `positiveShiftRandomWalkDiag` inside
   `positiveShiftBoxFourthMoment`, reducing the Type-II fourth-moment hypothesis to a **one-sided
   upper bound on the zero-mean signed 4-point correlation `positiveShiftQuadOffDiag`** over
   `b ∈ subBVLongInnerFineBoxes N`;
2. The `m = 1` prime slice `crossingCollarMOnePrimeSum` (`O(N^{37/100}) = o(W)`); and
3. All proper prime powers `crossingCollarNonPrimeVonMangoldtSum` (`O(N^{60/100} \log N) = o(W)`),
   reducing widened Regime II to a **one-sided upper bound on the pure shifted-prime completely
   multiplicative short-modulus sum `crossingCollarShiftedPrimeSum`** (`d * q < N^{37/100}`). -/
theorem twinPrimeConjecture_of_quadOffDiag_and_collarShiftedPrimes
    {C₂ C_BV C_quad θ_switch ε : ℝ}
    (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV) (hCqu : 0 ≤ C_quad)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hε_hi : ε ≤ 1 / 1000)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv_liouville : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ^ 3 ≤ X), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (η_quad : ℕ → ℝ)
    (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ)
    (E_disc E_switch_main E_switch_rem : ℕ → ℝ)
    (hη_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ η_quad N)
    (hη_exp59 : ∀ᶠ N : ℕ in Filter.atTop,
      η_quad N ≤ C_quad / (1 + Real.log (N : ℝ)) ^ 59)
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddWellFactorable (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeDecoupledBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            triprimeDecoupledMainTerm ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch_main N ∧
      (∀ lam : ℕ → ℝ, IsOddWellFactorable ((N : ℝ) ^ θ_switch) lam →
        |∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
          lam d *
            ∑ b ∈ triprimeDecoupledBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
              triprimeDecoupledDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d| ≤
          E_switch_rem N) ∧
      (∀ b ∈ subBVLongInnerFineBoxes N,
        ∀ e ∈ smoothShortOddModuli ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N),
          positiveShiftQuadOffDiag
            (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e ≤
            η_quad N *
              (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) ∧
      (crossingCollarShiftedPrimeSum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * (E_switch_main N + E_switch_rem N)) ≤
        (1 / 4000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  let η_shift : ℕ → ℝ := fun N => η_quad N + 1 / (1 + Real.log (N : ℝ)) ^ 59
  have hηs_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ η_shift N := by
    filter_upwards [Filter.eventually_ge_atTop 1, hη_nn] with N hN1 h0
    have hlog_nn : (0 : ℝ) ≤ Real.log (N : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hN1)
    dsimp [η_shift]
    positivity
  have hηs_hi : ∀ᶠ N : ℕ in Filter.atTop,
      η_shift N ≤ (C_quad + 1) / (1 + Real.log (N : ℝ)) ^ 59 := by
    filter_upwards [hη_exp59] with N hhi
    dsimp [η_shift]
    rw [add_div]
    linarith only [hhi]
  have hev_D1 : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ := by
    have hrpow : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ))
        Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hrpow.eventually_ge_atTop 1] with N hN
    exact Nat.le_floor (by exact_mod_cast hN)
  have hev_m1 := eventually_crossingCollarMOnePrimeSum_lt
    (C₂ := C₂) (ε₀ := (1 / 8000 : ℝ)) hC₂ (by norm_num)
  have hev_np := eventually_abs_crossingCollarNonPrimeVonMangoldtSum_lt
    (C₂ := C₂) (ε₀ := (1 / 8000 : ℝ)) hC₂ (by norm_num)
  have hev_rw := eventually_subBV_positiveShiftRandomWalkDiag_le_inv_log59
  refine twinPrimeConjecture_of_unified_subBV_crossingCollar
    (C₂ := C₂) (C_BV := C_BV) (C_shift := C_quad + 1)
    (θ_switch := θ_switch) (ε := ε)
    hC₂ hCBV (by linarith only [hCqu]) hθ hε_hi
    M_BV hM_nn hM_ap hbv_liouville
    η_shift D_switch lamPlus E_disc E_switch_main E_switch_rem
    hηs_nn hηs_hi ?_
  refine (hfreq.and_eventually
    (Filter.Eventually.and hev_D1
      (Filter.Eventually.and hev_m1
        (Filter.Eventually.and hev_np hev_rw)))).mono ?_
  rintro N ⟨⟨hDs_lo, hDs_hi, hwf, hlam_nn, hlam_pr, hcand_hi, hsw_main, hbfi, hquad, hbud⟩,
    hD1, ⟨_, hm1_lt⟩, hnp_lt, hrw_fn⟩
  refine ⟨hDs_lo, hDs_hi, hwf, hlam_nn, hlam_pr, hcand_hi, hsw_main, hbfi, ?_, ?_⟩
  · intro b hb e he
    have hb_all : b ∈ subBVFineBoxes N := (Finset.mem_filter.mp hb).1
    have hodd : e % 2 = 1 :=
      odd_of_mem_smoothShortOddModuli he
    rw [positiveShiftBoxFourthMoment_eq_diag_add_quadOffDiag _ _ _ _ hodd]
    have hd := hrw_fn b hb_all e he
    have hq := hquad b hb e he
    dsimp [η_shift]
    have hadd :
        (η_quad N + 1 / (1 + Real.log (N : ℝ)) ^ 59) *
          (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 =
        (1 / (1 + Real.log (N : ℝ)) ^ 59) *
          (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 +
        η_quad N *
          (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by
      ring
    linarith only [hd, hq, hadd]
  · rw [crossingCollarRegimeIISum_eq_shiftedPrimes_add_mOne_add_nonPrime
      ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N (one_le_R_scale (10 / 100) N) hD1]
    have hnp_hi := (le_abs_self _).trans hnp_lt.le
    linarith only [hbud, hm1_lt, hnp_hi]

end TruthMines.TwinPrimeParityBarrier
