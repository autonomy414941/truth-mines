module

public import TruthMines.TwinPrimeParityBarrier.SignedPrimePowerBounds
public import TruthMines.TwinPrimeParityBarrier.VaughanBilinearLiouvilleBridge

/-!
# Full Sifted Normalized-Von-Mangoldt Vaughan Decomposition & Unconditional Prime-Power / Diagonal Discharge

`VaughanBilinearLiouvilleBridge.lean` formalized Vaughan's four-term identity in `ArithmeticFunction ℝ`,
odd-modulus multiplicative sifting of `e ∣ u * v + 2` into $\varphi(e)$ bare `bilinearCorrelation`
fibers of $\lambda(u v + 2)$, and unconditional vanishing of the Type-II Cauchy–Schwarz diagonal
budget. This module completes the explicit term-by-term decomposition from the prime-indicator
shifted-Liouville sum $\sum_{p \in \mathcal{S}(z, D, N)} \lambda(p + 2)$ to coprime Type-I
progressions and bare Type-II bilinear boxes:

1. **Exact `Λ(n) / log n` Prime Identity & Unconditional Sub-Scale Proper-Prime-Power Discharge
   (`sum_siftedTwinCandidates_liouville_eq_normVonMangoldt_sub_primePowers`,
   `abs_sum_nonPrime_normVonMangoldt_liouville_le`,
   `nonPrime_normVonMangoldt_eventually_lt_twinSieveScale`)**:
   Because $\Lambda(p) / \log p = 1$ identically on every prime $p$, the candidate sum
   $\sum_{p \in \mathcal{S}(z, D, N)} \lambda(p + 2)$ equals the normalized von Mangoldt sum on
   $\{n \in (D, N] : \mathrm{IsRough}\,z\,(n + 2)\}$ minus the proper-prime-power sum, which is
   bounded **unconditionally** by $\lfloor\sqrt{N}\rfloor \cdot \lfloor\log_2 N\rfloor = o(\mathrm{twinSieveScale}\ C_2\ N)$.
2. **Unified Type-I + Strict Type-II Expansion of `Λ(n) / log n`
   (`vonMangoldt_div_log_eq_unifiedTypeI_add_typeII`)**:
   Combines both Vaughan Type-I convolutions `(vaughanTypeICoeff U₀ V₀ * ζ)(n)` and
   `(μ_{≤ V₀} * log)(n)` via $\log(n / d) / \log n = 1 - \log d / \log n$ into a single divisor sum
   over $1 \le d \le U_0 V_0$ plus the strict Type-II bilinear convolution
   $((\mu - \mu_{\le V_0}) * \zeta * (\Lambda - \Lambda_{\le U_0}))(n) / \log n$.
3. **Type-I Odd-Modulus Coprimality Filtering & Single-Variable Progression Liouville Factorization
   (`coprime_of_dvd_and_odd_dvd_add_two`, `typeISlice_eq_empty_of_not_coprime`,
   `liouvilleSign_on_typeISlice_eq`, `sum_unifiedTypeI_oddSieveWeight_eq_coprime_slices`)**:
   Whenever $d \mid n$ and an odd sifting modulus $e$ divides $n + 2$, $\gcd(d, e) = 1$ holds
   automatically (all non-coprime pairs vanish identically), and complete multiplicativity factors
   $\lambda(n + 2) = \lambda(e)\,\lambda((n + 2)/e)$ along the single progression $e k \equiv 2 \pmod d$.
4. **Fine-Box Logarithmic Decoupling of `1 / log(u v)` & Fully Decomposed `TwinPrimeConjecture` Theorem
   (`abs_inv_log_mul_sub_inv_log_box_le`,
   `twinPrimeConjecture_of_decomposed_vaughan_progression_liouville`)**:
   Bounds $|1 / \log(u v) - 1 / \log(U_2 V_2)|$ explicitly on fine sub-boxes and discharges **both**
   the proper-prime-power remainder and the multi-box Type-II diagonal budget unconditionally inside
   the `TwinPrimeConjecture` reduction.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators ArithmeticFunction

/-! ### Part 1: Exact `Λ(n) / log n` Prime Split & Unconditional Prime-Power Vanishing -/

lemma abs_liouvilleSign_cast (m : ℕ) : |(liouvilleSign m : ℝ)| = 1 := by
  have hsq : (liouvilleSign m : ℝ) ^ 2 = 1 := by
    have := congrArg (fun z : ℤ => (z : ℝ)) (liouvilleSign_sq m)
    push_cast at this
    simpa [sq] using this
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · rw [h1]; norm_num
  · rw [hm1]; norm_num

open Classical in
/-- **Exact Normalized Von Mangoldt Identity for `siftedTwinCandidates`**:
Since `Λ(p) / log p = 1` for every prime `p`, for every `D ≥ 1`, `z, N : ℕ`,
`∑_{p ∈ siftedTwinCandidates z D N} λ(p + 2)` equals the `Λ(n) / log n`-weighted rough window sum
minus the proper-prime-power remainder. -/
theorem sum_siftedTwinCandidates_liouville_eq_normVonMangoldt_sub_primePowers
    {D : ℕ} (hD : 1 ≤ D) (z N : ℕ) :
    (∑ p ∈ siftedTwinCandidates z D N, (liouvilleSign (p + 2) : ℝ)) =
      (∑ n ∈ (Finset.Ioc D N).filter (fun n => IsRough z (n + 2)),
        (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
          (liouvilleSign (n + 2) : ℝ)) -
      (∑ n ∈ (Finset.Ioc D N).filter (fun n => ¬ Nat.Prime n ∧ IsRough z (n + 2)),
        (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
          (liouvilleSign (n + 2) : ℝ)) := by
  let S := (Finset.Ioc D N).filter (fun n => IsRough z (n + 2))
  let term : ℕ → ℝ := fun n =>
    (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) * (liouvilleSign (n + 2) : ℝ)
  have hsplit := (Finset.sum_filter_add_sum_filter_not S Nat.Prime term).symm
  have hP : S.filter Nat.Prime = siftedTwinCandidates z D N := by
    ext n; simp only [S, siftedTwinCandidates, Finset.mem_filter]; tauto
  have hNP : S.filter (fun n => ¬ Nat.Prime n) =
      (Finset.Ioc D N).filter (fun n => ¬ Nat.Prime n ∧ IsRough z (n + 2)) := by
    ext n; simp only [S, Finset.mem_filter]; tauto
  rw [hP, hNP] at hsplit
  have hprime_eq : (∑ p ∈ siftedTwinCandidates z D N, term p) =
      ∑ p ∈ siftedTwinCandidates z D N, (liouvilleSign (p + 2) : ℝ) := by
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_gt1 : 1 < p := by
      have hp_ioc := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      omega
    have hp_pr : Nat.Prime p := (Finset.mem_filter.mp hp).2.1
    have hlog_ne : Real.log (p : ℝ) ≠ 0 :=
      ne_of_gt (Real.log_pos (by exact_mod_cast hp_gt1))
    dsimp [term]
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr, div_self hlog_ne, one_mul]
  linarith

open Classical in
/-- **Unconditional Proper-Prime-Power Upper Bound (`≤ ⌊√N⌋ * ⌊log₂ N⌋`)**:
For `1 ≤ D`, every nonzero non-prime summand in `(Ioc D N)` is a proper prime power in
`properPrimePowersUpTo N` with `0 ≤ Λ(n) / log n ≤ 1`, so the total non-prime magnitude is at most
`N.sqrt * Nat.log 2 N`. -/
theorem abs_sum_nonPrime_normVonMangoldt_liouville_le
    {D : ℕ} (hD : 1 ≤ D) (z N : ℕ) :
    |∑ n ∈ (Finset.Ioc D N).filter (fun n => ¬ Nat.Prime n ∧ IsRough z (n + 2)),
      (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
        (liouvilleSign (n + 2) : ℝ)| ≤
      ((N.sqrt * Nat.log 2 N : ℕ) : ℝ) := by
  let F := (Finset.Ioc D N).filter (fun n => ¬ Nat.Prime n ∧ IsRough z (n + 2))
  let F_nz := F.filter (fun n => ArithmeticFunction.vonMangoldt n ≠ 0)
  have hsum_eq :
      (∑ n ∈ F, (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
          (liouvilleSign (n + 2) : ℝ)) =
        ∑ n ∈ F_nz, (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
          (liouvilleSign (n + 2) : ℝ) := by
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hnz : ArithmeticFunction.vonMangoldt n ≠ 0
    · simp [hnz]
    · push Not at hnz
      simp [hnz]
  have hsub : F_nz ⊆ properPrimePowersUpTo N := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hnF, hnz⟩
    rcases Finset.mem_filter.mp hnF with ⟨hnIoc, hnp, _⟩
    rcases Finset.mem_Ioc.mp hnIoc with ⟨hDn, hnN⟩
    have hpp : IsPrimePow n := ArithmeticFunction.vonMangoldt_ne_zero_iff.mp hnz
    simp only [properPrimePowersUpTo, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨by omega, hnN⟩, hpp, hnp⟩
  rw [hsum_eq]
  calc
    |∑ n ∈ F_nz, (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
        (liouvilleSign (n + 2) : ℝ)|
        ≤ ∑ n ∈ F_nz, |(ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
            (liouvilleSign (n + 2) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _n ∈ F_nz, (1 : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hnIoc := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1
          have hn_gt1 : (1 : ℝ) < (n : ℝ) := by
            have := (Finset.mem_Ioc.mp hnIoc).1
            exact_mod_cast (show 1 < n by omega)
          have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn_gt1
          have hdiv_nn : 0 ≤ ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) :=
            div_nonneg ArithmeticFunction.vonMangoldt_nonneg hlog_pos.le
          have hdiv_le1 : ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) ≤ 1 :=
            (div_le_one hlog_pos).mpr ArithmeticFunction.vonMangoldt_le_log
          rw [abs_mul, abs_of_nonneg hdiv_nn, abs_liouvilleSign_cast, mul_one]
          exact hdiv_le1
    _ = (F_nz.card : ℝ) := by simp
    _ ≤ ((properPrimePowersUpTo N).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hsub
    _ ≤ ((N.sqrt * Nat.log 2 N : ℕ) : ℝ) := by
          exact_mod_cast properPrimePowersUpTo_card_le N

open Classical in
/-- **Unconditional Sub-Scale Vanishing of Proper Prime Powers Relative to `twinSieveScale C₂ N`**:
For any `D : ℕ → ℕ` with `∀ᶠ N, 1 ≤ D N`, `z : ℕ → ℕ`, `C₂ > 0`, and `ε > 0`, the proper-prime-power
term is strictly below `ε * twinSieveScale C₂ N` for all sufficiently large `N`. -/
theorem nonPrime_normVonMangoldt_eventually_lt_twinSieveScale
    {C₂ ε : ℝ} (hC₂ : 0 < C₂) (hε : 0 < ε)
    (z D : ℕ → ℕ) (hD_ev : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ D N) :
    ∀ᶠ N : ℕ in Filter.atTop,
      |∑ n ∈ (Finset.Ioc (D N) N).filter (fun n => ¬ Nat.Prime n ∧ IsRough (z N) (n + 2)),
        (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
          (liouvilleSign (n + 2) : ℝ)| <
        ε * twinSieveScale C₂ N := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  let C_pp : ℝ := 1 / Real.log 2
  have hCpp_pos : 0 < C_pp := div_pos zero_lt_one hlog2_pos
  -- Reuse multiBox_diagonal_eventually_lt_twinSieveScale's exponent 1/2 < 1 dominance directly:
  let δ : ℝ := min 1 ((1 / 4 : ℝ) / 4)
  have hδ_pos : 0 < δ := by dsimp [δ]; norm_num
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have h3_δ : (3 : ℝ) * δ ≤ 1 / 4 := by
    have : δ ≤ (1 / 4 : ℝ) / 4 := min_le_right _ _
    linarith
  let K : ℝ := (C_pp + 1) * (2 / δ) ^ 3
  have hK_pos : 0 < K := by positivity
  let target : ℝ := 2 * C₂ * ε
  have htarget_pos : 0 < target := by positivity
  let X₀ : ℝ := max (Real.exp 1) ((K / target) ^ (4 : ℝ))
  let N₀ : ℕ := max 4 (⌊X₀⌋₊ + 1)
  have hN0_ev : ∀ᶠ N : ℕ in Filter.atTop, N₀ ≤ N :=
    Filter.eventually_atTop.mpr ⟨N₀, fun _ h => h⟩
  refine (hD_ev.and hN0_ev).mono fun N ⟨hDN, hN_ge⟩ => ?_
  have hN_gt_X0 : X₀ < (N : ℝ) := by
    have h1 : ⌊X₀⌋₊ + 1 ≤ N := (le_max_right 4 _).trans hN_ge
    have h2 : X₀ < ((⌊X₀⌋₊ + 1 : ℕ) : ℝ) := by push_cast; exact Nat.lt_floor_add_one X₀
    exact h2.trans_le (by exact_mod_cast h1)
  have hN_gt_e : Real.exp 1 < (N : ℝ) := (le_max_left _ _).trans_lt hN_gt_X0
  have hN1_r : (1 : ℝ) < (N : ℝ) := (Real.one_lt_exp_iff.mpr zero_lt_one).trans hN_gt_e
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos hN1_r
  have hlogN2_pos : 0 < (Real.log (N : ℝ)) ^ 2 := sq_pos_of_pos hlogN_pos
  have hsqrt_le : ((N.sqrt : ℕ) : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have hsq : ((N.sqrt : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) := by exact_mod_cast Nat.sqrt_le' N
    have hle_s : ((N.sqrt : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) :=
      (Real.le_sqrt (Nat.cast_nonneg _) hN_pos.le).mpr hsq
    rwa [Real.sqrt_eq_rpow] at hle_s
  have hnatlog_le : ((Nat.log 2 N : ℕ) : ℝ) ≤ C_pp * (1 + Real.log (N : ℝ)) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
    have hlog_le := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog_le
    have h1 : ((Nat.log 2 N : ℕ) : ℝ) ≤ C_pp * Real.log (N : ℝ) := by
      dsimp [C_pp]
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hlog2_pos]
      linarith
    linarith [hCpp_pos]
  have hpp_bound :
      |∑ n ∈ (Finset.Ioc (D N) N).filter (fun n => ¬ Nat.Prime n ∧ IsRough (z N) (n + 2)),
        (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
          (liouvilleSign (n + 2) : ℝ)| ≤
        C_pp * (N : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log (N : ℝ)) := by
    calc
      |∑ n ∈ (Finset.Ioc (D N) N).filter (fun n => ¬ Nat.Prime n ∧ IsRough (z N) (n + 2)),
          (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
            (liouvilleSign (n + 2) : ℝ)|
          ≤ ((N.sqrt * Nat.log 2 N : ℕ) : ℝ) :=
            abs_sum_nonPrime_normVonMangoldt_liouville_le hDN (z N) N
      _ = ((N.sqrt : ℕ) : ℝ) * ((Nat.log 2 N : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (C_pp * (1 + Real.log (N : ℝ))) :=
            mul_le_mul hsqrt_le hnatlog_le (Nat.cast_nonneg _) (by positivity)
      _ = C_pp * (N : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log (N : ℝ)) := by ring
  have h1log_le : 1 + Real.log (N : ℝ) ≤ (2 / δ) * (N : ℝ) ^ δ := by
    have hexp := Real.add_one_le_exp (δ * Real.log (N : ℝ))
    have hrpow_eq : Real.exp (δ * Real.log (N : ℝ)) = (N : ℝ) ^ δ := by
      rw [Real.rpow_def_of_pos hN_pos, mul_comm]
    rw [hrpow_eq] at hexp
    have hlog_le : Real.log (N : ℝ) ≤ (1 / δ) * (N : ℝ) ^ δ := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ_pos]; linarith
    have h1_le : (1 : ℝ) ≤ (1 / δ) * (N : ℝ) ^ δ := by
      have h1a : (1 : ℝ) ≤ 1 / δ := (one_le_div hδ_pos).mpr hδ_le1
      have h1b : (1 : ℝ) ≤ (N : ℝ) ^ δ := Real.one_le_rpow hN1_r.le hδ_pos.le
      calc (1 : ℝ) = 1 * 1 := by ring
        _ ≤ (1 / δ) * (N : ℝ) ^ δ := mul_le_mul h1a h1b zero_le_one (by positivity)
    have hsum2 : (1 / δ) * (N : ℝ) ^ δ + (1 / δ) * (N : ℝ) ^ δ =
        (2 / δ) * (N : ℝ) ^ δ := by ring
    linarith
  have hlog3 : (1 + Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 ≤
      (2 / δ) ^ 3 * (N : ℝ) ^ ((3 : ℝ) * δ) := by
    have hl2 : (Real.log (N : ℝ)) ^ 2 ≤ (1 + Real.log (N : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlogN_pos.le (by linarith) 2
    calc
      (1 + Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2
          ≤ (1 + Real.log (N : ℝ)) * (1 + Real.log (N : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ = (1 + Real.log (N : ℝ)) ^ 3 := by ring
      _ ≤ ((2 / δ) * (N : ℝ) ^ δ) ^ 3 := pow_le_pow_left₀ (by positivity) h1log_le 3
      _ = (2 / δ) ^ 3 * ((N : ℝ) ^ δ) ^ 3 := mul_pow _ _ _
      _ = (2 / δ) ^ 3 * (N : ℝ) ^ ((3 : ℝ) * δ) := by
            rw [← Real.rpow_natCast ((N : ℝ) ^ δ) 3, ← Real.rpow_mul hN_pos.le]
            congr 2; push_cast; ring
  unfold twinSieveScale
  rw [mul_div_assoc', lt_div_iff₀ hlogN2_pos]
  have hrpow_le : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ ((3 : ℝ) * δ) ≤
      (N : ℝ) ^ (3 / 4 : ℝ) := by
    rw [← Real.rpow_add hN_pos]
    exact Real.rpow_le_rpow_of_exponent_le hN1_r.le (by linarith)
  have hstep1 :
      |∑ n ∈ (Finset.Ioc (D N) N).filter (fun n => ¬ Nat.Prime n ∧ IsRough (z N) (n + 2)),
        (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
          (liouvilleSign (n + 2) : ℝ)| * (Real.log (N : ℝ)) ^ 2 ≤
        C_pp * (2 / δ) ^ 3 * (N : ℝ) ^ (3 / 4 : ℝ) := by
    calc
      |∑ n ∈ (Finset.Ioc (D N) N).filter (fun n => ¬ Nat.Prime n ∧ IsRough (z N) (n + 2)),
          (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
            (liouvilleSign (n + 2) : ℝ)| * (Real.log (N : ℝ)) ^ 2
          ≤ (C_pp * (N : ℝ) ^ (1 / 2 : ℝ) * (1 + Real.log (N : ℝ))) *
              (Real.log (N : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_right hpp_bound hlogN2_pos.le
      _ = C_pp * (N : ℝ) ^ (1 / 2 : ℝ) *
            ((1 + Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2) := by ring
      _ ≤ C_pp * (N : ℝ) ^ (1 / 2 : ℝ) *
            ((2 / δ) ^ 3 * (N : ℝ) ^ ((3 : ℝ) * δ)) :=
            mul_le_mul_of_nonneg_left hlog3 (by positivity)
      _ = (C_pp * (2 / δ) ^ 3) *
            ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ ((3 : ℝ) * δ)) := by ring
      _ ≤ (C_pp * (2 / δ) ^ 3) * (N : ℝ) ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
      _ = C_pp * (2 / δ) ^ 3 * (N : ℝ) ^ (3 / 4 : ℝ) := by ring
  have hstep2 : C_pp * (2 / δ) ^ 3 * (N : ℝ) ^ (3 / 4 : ℝ) <
      K * (N : ℝ) ^ (3 / 4 : ℝ) := by
    dsimp [K]
    have hpos : 0 < (2 / δ) ^ 3 * (N : ℝ) ^ (3 / 4 : ℝ) :=
      mul_pos (by positivity) (Real.rpow_pos_of_pos hN_pos _)
    nlinarith
  have hN_gt_K : (K / target) ^ (4 : ℝ) < (N : ℝ) := (le_max_right _ _).trans_lt hN_gt_X0
  have hKdiv_lt : K / target < (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hKdiv_pos : 0 < K / target := div_pos hK_pos htarget_pos
    have hrp := Real.rpow_lt_rpow (Real.rpow_nonneg hKdiv_pos.le _) hN_gt_K (by norm_num : (0 : ℝ) < 1 / 4)
    rw [← Real.rpow_mul hKdiv_pos.le, show (4 : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
      Real.rpow_one] at hrp
    exact hrp
  have hstep3 : K * (N : ℝ) ^ (3 / 4 : ℝ) < ε * (2 * C₂ * (N : ℝ)) := by
    have hK_lt : K < target * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have := (div_lt_iff₀ htarget_pos).mp hKdiv_lt
      linarith
    have hr34 : 0 < (N : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hN_pos _
    calc
      K * (N : ℝ) ^ (3 / 4 : ℝ)
          < (target * (N : ℝ) ^ (1 / 4 : ℝ)) * (N : ℝ) ^ (3 / 4 : ℝ) :=
            mul_lt_mul_of_pos_right hK_lt hr34
      _ = target * ((N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (3 / 4 : ℝ)) := by ring
      _ = target * (N : ℝ) := by
            rw [← Real.rpow_add hN_pos, show (1 / 4 : ℝ) + 3 / 4 = 1 by norm_num, Real.rpow_one]
      _ = ε * (2 * C₂ * (N : ℝ)) := by dsimp [target]; ring
  exact (hstep1.trans_lt hstep2).trans hstep3

/-! ### Part 2: Unified Type-I Progression + Type-II Bilinear Expansion of `Λ(n) / log n` -/

/-- Constant Type-I progression coefficient `1_{d ≤ V₀} μ(d)` after cancelling `log n / log n`. -/
def vaughanUnifiedTypeIConst (V₀ d : ℕ) : ℝ :=
  if d ≤ V₀ then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0

/-- `1 / log n`-weighted Type-I progression coefficient
`-(Λ_{≤ U₀} * μ_{≤ V₀})(d) - 1_{d ≤ V₀} μ(d) log d`. -/
noncomputable def vaughanUnifiedTypeILog (U₀ V₀ d : ℕ) : ℝ :=
  vaughanTypeICoeff U₀ V₀ d -
    if d ≤ V₀ then ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log (d : ℝ) else 0

/-- **Exact Unified Type-I + Strict Type-II Expansion of `Λ(n) / log n`**:
For `1 ≤ U₀`, `1 ≤ V₀`, and `max 1 U₀ < n`, dividing Vaughan's identity by `log n` merges both
Type-I terms via `log(n / d) = log n - log d` into a single divisor sum over `1 ≤ d ≤ U₀ * V₀`
plus the strict Type-II bilinear convolution `(vaughanAlpha V₀ * vaughanBeta U₀) n / log n`. -/
theorem vonMangoldt_div_log_eq_unifiedTypeI_add_typeII
    {U₀ V₀ n : ℕ} (hU₀ : 1 ≤ U₀) (_hV₀ : 1 ≤ V₀) (hn : U₀ < n) :
    ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ) =
      (∑ d ∈ Finset.Icc 1 (U₀ * V₀),
        if d ∣ n then
          vaughanUnifiedTypeIConst V₀ d + vaughanUnifiedTypeILog U₀ V₀ d / Real.log (n : ℝ)
        else 0) +
      (vaughanAlpha V₀ * vaughanBeta U₀) n / Real.log (n : ℝ) := by
  have hn_gt1 : 1 < n := lt_of_le_of_lt hU₀ hn
  have hn0 : n ≠ 0 := by omega
  have hlog_ne : Real.log (n : ℝ) ≠ 0 :=
    ne_of_gt (Real.log_pos (by exact_mod_cast hn_gt1))
  have hv := vonMangoldt_eq_typeI_add_typeII_of_gt (V₀ := V₀) hn
  -- Rewrite first Type-I piece over Icc 1 (U₀ * V₀):
  have hI1 : (vaughanTypeICoeff U₀ V₀ * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n =
      ∑ d ∈ Finset.Icc 1 (U₀ * V₀), if d ∣ n then vaughanTypeICoeff U₀ V₀ d else 0 := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    have hsub_eq :
        (∑ d ∈ n.divisors, vaughanTypeICoeff U₀ V₀ d) =
          ∑ d ∈ n.divisors.filter (fun d => d ≤ U₀ * V₀), vaughanTypeICoeff U₀ V₀ d := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      by_cases hle : d ≤ U₀ * V₀
      · simp [hle]
      · have hgt : U₀ * V₀ < d := by omega
        simp [hle, vaughanTypeICoeff_eq_zero_of_gt_mul hgt]
    rw [hsub_eq, ← Finset.sum_filter]
    have hset : n.divisors.filter (fun d => d ≤ U₀ * V₀) =
        (Finset.Icc 1 (U₀ * V₀)).filter (fun d => d ∣ n) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hdn, _⟩, hdle⟩
        have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (fun hd0 => hn0 (Nat.eq_zero_of_zero_dvd (hd0 ▸ hdn)))
        exact ⟨⟨hd_pos, hdle⟩, hdn⟩
      · rintro ⟨⟨_, hdle⟩, hdn⟩
        exact ⟨⟨hdn, hn0⟩, hdle⟩
    rw [hset]
  -- Rewrite second Type-I piece over Icc 1 (U₀ * V₀) using log (n / d) = log n - log d:
  have hI2 : (truncArith V₀ (ArithmeticFunction.moebius : ArithmeticFunction ℝ) *
      ArithmeticFunction.log) n =
      ∑ d ∈ Finset.Icc 1 (U₀ * V₀),
        if d ∣ n then
          (if d ≤ V₀ then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) *
            (Real.log (n : ℝ) - Real.log (d : ℝ))
        else 0 := by
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal
        (fun a b => truncArith V₀ (ArithmeticFunction.moebius : ArithmeticFunction ℝ) a *
          ArithmeticFunction.log b)]
    have hV_le_UV : V₀ ≤ U₀ * V₀ := Nat.le_mul_of_pos_left V₀ hU₀
    have hsub_eq :
        (∑ d ∈ n.divisors,
          truncArith V₀ (ArithmeticFunction.moebius : ArithmeticFunction ℝ) d *
            ArithmeticFunction.log (n / d)) =
        ∑ d ∈ n.divisors.filter (fun d => d ≤ U₀ * V₀),
          (if d ≤ V₀ then ((ArithmeticFunction.moebius d : ℤ) : ℝ) else 0) *
            (Real.log (n : ℝ) - Real.log (d : ℝ)) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hd0 : d ≠ 0 := fun h0 => hn0 (Nat.eq_zero_of_zero_dvd (h0 ▸ hdn))
      have hlog_div : ArithmeticFunction.log (n / d) = Real.log (n : ℝ) - Real.log (d : ℝ) := by
        rw [ArithmeticFunction.log_apply]
        have hcast : ((n / d : ℕ) : ℝ) = (n : ℝ) / (d : ℝ) :=
          Nat.cast_div hdn (by exact_mod_cast hd0)
        rw [hcast, Real.log_div (by exact_mod_cast hn0) (by exact_mod_cast hd0)]
      by_cases hdV : d ≤ V₀
      · have hdle : d ≤ U₀ * V₀ := hdV.trans hV_le_UV
        rw [truncArith_apply_of_le hdV, hlog_div]
        simp [hdle, hdV]
      · have hdgtV : V₀ < d := by omega
        rw [truncArith_apply_of_gt hdgtV, zero_mul]
        simp [hdV]
    rw [hsub_eq, ← Finset.sum_filter]
    have hset : n.divisors.filter (fun d => d ≤ U₀ * V₀) =
        (Finset.Icc 1 (U₀ * V₀)).filter (fun d => d ∣ n) := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hdn, _⟩, hdle⟩
        have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero (fun hd0 => hn0 (Nat.eq_zero_of_zero_dvd (hd0 ▸ hdn)))
        exact ⟨⟨hd_pos, hdle⟩, hdn⟩
      · rintro ⟨⟨_, hdle⟩, hdn⟩
        exact ⟨⟨hdn, hn0⟩, hdle⟩
    rw [hset]
  rw [hv, hI1, hI2, add_div, add_div, Finset.sum_div, Finset.sum_div, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun d _ => ?_
  unfold vaughanUnifiedTypeIConst vaughanUnifiedTypeILog
  by_cases hdn : d ∣ n
  · simp only [hdn, ↓reduceIte]
    by_cases hdV : d ≤ V₀
    · simp only [hdV, ↓reduceIte]
      field_simp [hlog_ne]
      ring
    · simp only [hdV, ↓reduceIte]
      field_simp [hlog_ne]
      ring
  · simp [hdn]

/-! ### Part 3: Type-I Odd-Modulus Coprimality Filtering & Progression Liouville Factorization -/

/-- Whenever `d ∣ n` and an odd integer `e` divides `n + 2`, `d` and `e` are automatically coprime. -/
theorem coprime_of_dvd_and_odd_dvd_add_two {d e n : ℕ}
    (hd : d ∣ n) (he : e ∣ n + 2) (hodd : e % 2 = 1) :
    Nat.Coprime d e := by
  rw [Nat.Coprime]
  let g := Nat.gcd d e
  have hgd : g ∣ d := Nat.gcd_dvd_left d e
  have hge : g ∣ e := Nat.gcd_dvd_right d e
  have hgn : g ∣ n := dvd_trans hgd hd
  have hgn2 : g ∣ n + 2 := dvd_trans hge he
  have hg2 : g ∣ 2 := (Nat.dvd_add_right hgn).mp hgn2
  have hg_le2 : g ≤ 2 := Nat.le_of_dvd (by decide) hg2
  have hg_pos : 1 ≤ g := Nat.pos_of_ne_zero (by
    intro hg0
    have he0 : e = 0 := Nat.eq_zero_of_zero_dvd (hg0 ▸ hge)
    omega)
  by_contra hne1
  have hg_eq2 : g = 2 := by omega
  have h2e : 2 ∣ e := hg_eq2 ▸ hge
  omega

/-- Progression slice `{n ∈ Ioc D N | d ∣ n ∧ e ∣ n + 2}` of a Type-I divisor `d` and sifting modulus `e`. -/
def typeISlice (D N d e : ℕ) : Finset ℕ :=
  (Finset.Ioc D N).filter (fun n => d ∣ n ∧ e ∣ n + 2)

/-- Non-coprime Type-I progression slices vanish identically for every odd sifting modulus `e`. -/
theorem typeISlice_eq_empty_of_not_coprime (D N : ℕ) {d e : ℕ}
    (hodd : e % 2 = 1) (hncop : ¬ Nat.Coprime d e) :
    typeISlice D N d e = ∅ := by
  ext n
  simp only [typeISlice, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
  intro _ hdn hen
  exact hncop (coprime_of_dvd_and_odd_dvd_add_two hdn hen hodd)

/-- On `typeISlice D N d e` (`e ≥ 1`), `λ(n + 2) = λ(e) * λ((n + 2) / e)` identically. -/
theorem liouvilleSign_on_typeISlice_eq {D N d e n : ℕ} (he : 1 ≤ e)
    (hn : n ∈ typeISlice D N d e) :
    liouvilleSign (n + 2) = liouvilleSign e * liouvilleSign ((n + 2) / e) := by
  have hen : e ∣ n + 2 := (Finset.mem_filter.mp hn).2.2
  have heq : e * ((n + 2) / e) = n + 2 := Nat.mul_div_cancel' hen
  have hq0 : (n + 2) / e ≠ 0 := by
    intro h0; rw [h0, mul_zero] at heq; omega
  conv_lhs => rw [← heq]
  exact liouvilleSign_mul (by omega) hq0

/-- **Exact Type-I Progression Liouville Expansion Over Coprime Pairs `(d, e)`**:
Swaps the unified Type-I sum against `oddSieveWeight E_supp ρ (n + 2) * λ(n + 2)`, eliminating all
non-coprime pairs `¬ Coprime d e` and factoring out `λ(e)` on every surviving progression slice. -/
theorem sum_unifiedTypeI_oddSieveWeight_eq_coprime_slices
    (U₀ V₀ D N : ℕ) (E_supp : Finset ℕ) (hodd : ∀ e ∈ E_supp, e % 2 = 1) (ρ : ℕ → ℝ) :
    (∑ n ∈ Finset.Ioc D N,
      (∑ d ∈ Finset.Icc 1 (U₀ * V₀),
        if d ∣ n then
          vaughanUnifiedTypeIConst V₀ d + vaughanUnifiedTypeILog U₀ V₀ d / Real.log (n : ℝ)
        else 0) *
      oddSieveWeight E_supp ρ (n + 2) * (liouvilleSign (n + 2) : ℝ)) =
    ∑ e ∈ E_supp, ρ e * (liouvilleSign e : ℝ) *
      ∑ d ∈ (Finset.Icc 1 (U₀ * V₀)).filter (fun d => Nat.Coprime d e),
        ∑ n ∈ typeISlice D N d e,
          (vaughanUnifiedTypeIConst V₀ d + vaughanUnifiedTypeILog U₀ V₀ d / Real.log (n : ℝ)) *
            (liouvilleSign ((n + 2) / e) : ℝ) := by
  unfold oddSieveWeight
  -- First expand into triple sum over (e, d, n):
  have htriple :
      (∑ n ∈ Finset.Ioc D N,
        (∑ d ∈ Finset.Icc 1 (U₀ * V₀),
          if d ∣ n then
            vaughanUnifiedTypeIConst V₀ d + vaughanUnifiedTypeILog U₀ V₀ d / Real.log (n : ℝ)
          else 0) *
        (∑ e ∈ E_supp, if e ∣ n + 2 then ρ e else 0) * (liouvilleSign (n + 2) : ℝ)) =
      ∑ e ∈ E_supp, ∑ d ∈ Finset.Icc 1 (U₀ * V₀),
        ∑ n ∈ typeISlice D N d e,
          ρ e * (vaughanUnifiedTypeIConst V₀ d +
            vaughanUnifiedTypeILog U₀ V₀ d / Real.log (n : ℝ)) *
            (liouvilleSign (n + 2) : ℝ) := by
    calc
      (∑ n ∈ Finset.Ioc D N,
          (∑ d ∈ Finset.Icc 1 (U₀ * V₀),
            if d ∣ n then
              vaughanUnifiedTypeIConst V₀ d + vaughanUnifiedTypeILog U₀ V₀ d / Real.log (n : ℝ)
            else 0) *
          (∑ e ∈ E_supp, if e ∣ n + 2 then ρ e else 0) * (liouvilleSign (n + 2) : ℝ))
          = ∑ n ∈ Finset.Ioc D N, ∑ e ∈ E_supp, ∑ d ∈ Finset.Icc 1 (U₀ * V₀),
              if d ∣ n ∧ e ∣ n + 2 then
                ρ e * (vaughanUnifiedTypeIConst V₀ d +
                  vaughanUnifiedTypeILog U₀ V₀ d / Real.log (n : ℝ)) *
                  (liouvilleSign (n + 2) : ℝ)
              else 0 := by
            refine Finset.sum_congr rfl fun n _ => ?_
            rw [Finset.sum_mul]
            conv_lhs =>
              arg 1; arg 2; ext d
              rw [Finset.mul_sum]
            rw [Finset.sum_mul]
            conv_lhs =>
              arg 2; ext d
              rw [Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
            by_cases hd : d ∣ n
            · by_cases he : e ∣ n + 2
              · simp only [hd, he, and_self, ↓reduceIte]; ring
              · simp [hd, he]
            · simp [hd]
      _ = ∑ e ∈ E_supp, ∑ d ∈ Finset.Icc 1 (U₀ * V₀),
            ∑ n ∈ typeISlice D N d e,
              ρ e * (vaughanUnifiedTypeIConst V₀ d +
                vaughanUnifiedTypeILog U₀ V₀ d / Real.log (n : ℝ)) *
                (liouvilleSign (n + 2) : ℝ) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            unfold typeISlice
            rw [Finset.sum_filter]
  rw [htriple]
  refine Finset.sum_congr rfl fun e he => ?_
  have he_odd : e % 2 = 1 := hodd e he
  have he1 : 1 ≤ e := by omega
  rw [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hcop : Nat.Coprime d e
  · rw [(ite_eq_left_of_eq_true _ _ (eq_true hcop)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hls := congrArg (fun z : ℤ => (z : ℝ)) (liouvilleSign_on_typeISlice_eq he1 hn)
    push_cast at hls
    rw [hls]
    ring
  · rw [(ite_eq_right_of_eq_false _ _ (eq_false hcop)), mul_zero,
      typeISlice_eq_empty_of_not_coprime D N he_odd hcop, Finset.sum_empty]

/-! ### Part 4: Fine-Box Logarithmic Decoupling & Fully Decomposed `TwinPrimeConjecture` -/

/-- **Fine-Box Multiplicative Decoupling Bound for `1 / log(u * v)`**:
On any Type-II sub-box `U × V ⊆ [U₁, U₂] × [V₁, V₂]` with `2 ≤ U₁ * V₁`, `U₁ ≤ U₂`, and `V₁ ≤ V₂`,
replacing `1 / log(u * v)` by the box constant `1 / log(U₂ * V₂)` incurs pointwise error at most
`log((U₂ * V₂) / (U₁ * V₁)) / (log(U₁ * V₁))^2`. -/
theorem abs_inv_log_mul_sub_inv_log_box_le
    {U₁ U₂ V₁ V₂ u v : ℕ}
    (hmin : 2 ≤ U₁ * V₁)
    (hu₁ : U₁ ≤ u) (hu₂ : u ≤ U₂)
    (hv₁ : V₁ ≤ v) (hv₂ : v ≤ V₂) :
    |1 / Real.log ((u * v : ℕ) : ℝ) - 1 / Real.log ((U₂ * V₂ : ℕ) : ℝ)| ≤
      Real.log (((U₂ * V₂ : ℕ) : ℝ) / ((U₁ * V₁ : ℕ) : ℝ)) /
        (Real.log ((U₁ * V₁ : ℕ) : ℝ)) ^ 2 := by
  have huv_lo : U₁ * V₁ ≤ u * v := Nat.mul_le_mul hu₁ hv₁
  have huv_hi : u * v ≤ U₂ * V₂ := Nat.mul_le_mul hu₂ hv₂
  have hlo_gt1 : (1 : ℝ) < ((U₁ * V₁ : ℕ) : ℝ) := by
    exact_mod_cast (show 1 < U₁ * V₁ by omega)
  have huv_gt1 : (1 : ℝ) < ((u * v : ℕ) : ℝ) :=
    hlo_gt1.trans_le (by exact_mod_cast huv_lo)
  have hhi_gt1 : (1 : ℝ) < ((U₂ * V₂ : ℕ) : ℝ) :=
    huv_gt1.trans_le (by exact_mod_cast huv_hi)
  have hlog_lo_pos : 0 < Real.log ((U₁ * V₁ : ℕ) : ℝ) := Real.log_pos hlo_gt1
  have hlog_uv_pos : 0 < Real.log ((u * v : ℕ) : ℝ) := Real.log_pos huv_gt1
  have hlog_hi_pos : 0 < Real.log ((U₂ * V₂ : ℕ) : ℝ) := Real.log_pos hhi_gt1
  have hlog_lo_le_uv : Real.log ((U₁ * V₁ : ℕ) : ℝ) ≤ Real.log ((u * v : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast huv_lo)
  have hlog_uv_le_hi : Real.log ((u * v : ℕ) : ℝ) ≤ Real.log ((U₂ * V₂ : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) (by exact_mod_cast huv_hi)
  have hdiff_nn : 0 ≤ 1 / Real.log ((u * v : ℕ) : ℝ) - 1 / Real.log ((U₂ * V₂ : ℕ) : ℝ) := by
    have := one_div_le_one_div_of_le hlog_uv_pos hlog_uv_le_hi
    linarith
  rw [abs_of_nonneg hdiff_nn]
  have hfrac : 1 / Real.log ((u * v : ℕ) : ℝ) - 1 / Real.log ((U₂ * V₂ : ℕ) : ℝ) =
      (Real.log ((U₂ * V₂ : ℕ) : ℝ) - Real.log ((u * v : ℕ) : ℝ)) /
        (Real.log ((u * v : ℕ) : ℝ) * Real.log ((U₂ * V₂ : ℕ) : ℝ)) := by
    field_simp [ne_of_gt hlog_uv_pos, ne_of_gt hlog_hi_pos]
  rw [hfrac]
  have hnum_le : Real.log ((U₂ * V₂ : ℕ) : ℝ) - Real.log ((u * v : ℕ) : ℝ) ≤
      Real.log (((U₂ * V₂ : ℕ) : ℝ) / ((U₁ * V₁ : ℕ) : ℝ)) := by
    rw [Real.log_div (by linarith) (by linarith)]
    linarith
  have hden_ge : (Real.log ((U₁ * V₁ : ℕ) : ℝ)) ^ 2 ≤
      Real.log ((u * v : ℕ) : ℝ) * Real.log ((U₂ * V₂ : ℕ) : ℝ) := by
    rw [sq]
    exact mul_le_mul hlog_lo_le_uv (hlog_lo_le_uv.trans hlog_uv_le_hi)
      hlog_lo_pos.le hlog_uv_pos.le
  calc
    (Real.log ((U₂ * V₂ : ℕ) : ℝ) - Real.log ((u * v : ℕ) : ℝ)) /
        (Real.log ((u * v : ℕ) : ℝ) * Real.log ((U₂ * V₂ : ℕ) : ℝ))
        ≤ Real.log (((U₂ * V₂ : ℕ) : ℝ) / ((U₁ * V₁ : ℕ) : ℝ)) /
            (Real.log ((u * v : ℕ) : ℝ) * Real.log ((U₂ * V₂ : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hnum_le (by positivity)
    _ ≤ Real.log (((U₂ * V₂ : ℕ) : ℝ) / ((U₁ * V₁ : ℕ) : ℝ)) /
          (Real.log ((U₁ * V₁ : ℕ) : ℝ)) ^ 2 :=
          div_le_div_of_nonneg_left
            (by linarith [hnum_le, hlog_uv_le_hi])
            (sq_pos_of_pos hlog_lo_pos) hden_ge

open Classical in
/-- **Fully Decomposed Vaughan + Progression Chowla Theorem for `TwinPrimeConjecture`
(with Both Proper Prime Powers and Type-II Diagonal Budgets Discharged Unconditionally)**:
Connects `sum_siftedTwinCandidates_liouville_eq_normVonMangoldt_sub_primePowers` directly to the
normalized von Mangoldt sum `(Λ(n) / log n) * 1_{IsRough z (n+2)} * λ(n + 2)` on `(⌊N^{27/100}⌋₊, N]`,
proving and discharging **both** the proper-prime-power remainder (`o(twinSieveScale C₂ N)`) **and**
the Type-II multi-box diagonal budget (`o(twinSieveScale C₂ N)`) unconditionally inside Lean, so
only the normalized von Mangoldt sifting/Type-I/log-decoupling error `E_normVaughan N` and the pure
off-diagonal 2-point progression Chowla saving enter the `(3 / 1000)` budget. -/
theorem twinPrimeConjecture_of_decomposed_vaughan_progression_liouville
    {C₂ C_mass θ_diag θ_switch ε : ℝ}
    (hC₂ : 0 < C₂) (hCm : 0 ≤ C_mass) (hθ_diag : 0 < θ_diag)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hε : 0 ≤ ε) (hε_hi : ε ≤ 1 / 1000)
    (A : ℕ)
    (η : ℕ → ℝ) (z₀ : ℕ → ℕ) (lam : ℕ → ℕ → ℝ)
    (J : ℕ → Finset ℕ) (P_U P_V : ℕ → ℕ → Finset ℕ)
    (α β : ℕ → ℕ → ℕ → ℝ)
    (E_disc E_switch E_normVaughan : ℕ → ℝ)
    (hmass : ∀ᶠ N : ℕ in Filter.atTop,
      (∑ j ∈ J N, ((P_U N j).card : ℝ) * ((P_V N j).card : ℝ)) ≤
        C_mass * (N : ℝ) * (1 + Real.log (N : ℝ)) ^ A)
    (hwidth : ∀ᶠ N : ℕ in Filter.atTop,
      ∀ j ∈ J N, (N : ℝ) ^ θ_diag ≤ ((P_U N j).card : ℝ))
    (hfreq : ∃ᶠ N in Filter.atTop,
      0 < η N ∧ η N ≤ 1 ∧
      1 ≤ z₀ N ∧ lam N 1 = 1 ∧
      (∀ j ∈ J N, 2 ≤ (P_U N j).card ∧ 1 ≤ (P_V N j).card) ∧
      (∀ j ∈ J N, ∀ u ∈ P_U N j, 1 ≤ u ∧ |α N j u| ≤ 1) ∧
      (∀ j ∈ J N, ∀ v ∈ P_V N j, |β N j v| ≤ 1) ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      ((z₀ N : ℝ) +
        ∑ d₁ ∈ Finset.Icc 1 (z₀ N), ∑ d₂ ∈ Finset.Icc 1 (z₀ N),
          lam N d₁ * lam N d₂ *
            (((orderedTriprimeTriples ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).filter
              (fun t => Nat.lcm d₁ d₂ ∣ (t.1 * t.2.1 * t.2.2 - 2))).card : ℝ)) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch N ∧
      (∀ j ∈ J N, ∀ u₁ ∈ P_U N j, ∀ u₂ ∈ P_U N j, u₂ < u₁ →
        |∑ m ∈ linearizedProgression u₁ u₂ 2 (P_V N j),
          (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * (u₁ - u₂)) : ℝ)| ≤
        (1 - η N) * ((P_V N j).card : ℝ)) ∧
      |(∑ n ∈ (Finset.Ioc ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).filter
            (fun n => IsRough ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (n + 2)),
          (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
            (liouvilleSign (n + 2) : ℝ)) -
        ∑ j ∈ J N,
          bilinearCorrelation (P_U N j) (P_V N j) (α N j) (β N j)
            (fun n => (liouvilleSign (n + 2) : ℝ))| ≤ E_normVaughan N ∧
      ((∑ j ∈ J N,
          Real.sqrt (1 - η N) *
            ((P_U N j).card : ℝ) * ((P_V N j).card : ℝ)) +
        E_normVaughan N + E_disc N + 2 * E_switch N) ≤
        (3 / 1000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  let Dfn : ℕ → ℕ := fun N => ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hD_ev : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ Dfn N := by
    rw [Filter.eventually_atTop]
    refine ⟨2, fun N hN => ?_⟩
    dsimp [Dfn]
    exact Nat.le_floor
      (by push_cast; exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num))
  have hpp_ev := nonPrime_normVonMangoldt_eventually_lt_twinSieveScale
    hC₂ (show (0 : ℝ) < 1 / 1000 by norm_num) Dfn Dfn hD_ev
  let E_total : ℕ → ℝ := fun N =>
    E_normVaughan N +
      |∑ n ∈ (Finset.Ioc (Dfn N) N).filter (fun n => ¬ Nat.Prime n ∧ IsRough (Dfn N) (n + 2)),
        (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) *
          (liouvilleSign (n + 2) : ℝ)|
  refine twinPrimeConjecture_of_vaughan_offDiag_progression_liouville
    hC₂ hCm hθ_diag hθ hε hε_hi A η z₀ lam J P_U P_V α β E_disc E_switch E_total
    hmass hwidth ?_
  refine (hfreq.and_eventually (hD_ev.and hpp_ev)).mono fun N ⟨hN, hDN, hpp_lt⟩ => ?_
  rcases hN with ⟨hη0, hη1, hz₀1, hlam1, hUV, hα, hβw, hS_lo, hT_selb, hprog, hnorm_dec, hbudget3⟩
  refine ⟨hη0, hη1, hz₀1, hlam1, hUV, hα, hβw, hS_lo, hT_selb, hprog, ?_, ?_⟩
  · have hcast_sum :
        ((∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, liouvilleSign (p + 2) : ℤ) : ℝ) =
          ∑ p ∈ siftedTwinCandidates (Dfn N) (Dfn N) N, (liouvilleSign (p + 2) : ℝ) := by
      push_cast; rfl
    rw [hcast_sum,
      sum_siftedTwinCandidates_liouville_eq_normVonMangoldt_sub_primePowers hDN (Dfn N) N]
    let A_sum := ∑ n ∈ (Finset.Ioc (Dfn N) N).filter (fun n => IsRough (Dfn N) (n + 2)),
      (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) * (liouvilleSign (n + 2) : ℝ)
    let PP_sum := ∑ n ∈ (Finset.Ioc (Dfn N) N).filter
        (fun n => ¬ Nat.Prime n ∧ IsRough (Dfn N) (n + 2)),
      (ArithmeticFunction.vonMangoldt n / Real.log (n : ℝ)) * (liouvilleSign (n + 2) : ℝ)
    let B_sum := ∑ j ∈ J N,
      bilinearCorrelation (P_U N j) (P_V N j) (α N j) (β N j)
        (fun n => (liouvilleSign (n + 2) : ℝ))
    have hrew : (A_sum - PP_sum) - B_sum = (A_sum - B_sum) + (-PP_sum) := by ring
    change |(A_sum - PP_sum) - B_sum| ≤ E_normVaughan N + |PP_sum|
    rw [hrew]
    calc
      |(A_sum - B_sum) + (-PP_sum)| ≤ |A_sum - B_sum| + |-PP_sum| := abs_add_le _ _
      _ = |A_sum - B_sum| + |PP_sum| := by rw [abs_neg]
      _ ≤ E_normVaughan N + |PP_sum| := add_le_add hnorm_dec (le_refl _)
  · dsimp [E_total]
    linarith

end TruthMines.TwinPrimeParityBarrier
