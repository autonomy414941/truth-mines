module

public import TruthMines.TwinPrimeParityBarrier.SplitWellFactorableAndReverseTwinLowerBound

/-!
# Bilinear `R₁ + R₂` Largest-Rough-Prime Collapse, Duality-Free 1-Variable Main-Term Identity, True Polynomial Type-II Random-Walk Saving (`N^{199/200}`), and Literature Sieve Bridges

This module advances the pure-`H₁ = 2` (`TwinPrimeConjecture`) campaign along four axes:

1. **Duality-Free Regime-II Analysis & Largest-Rough-Prime Bilinear Collapse of `R₁ + R₂`
   (`crossingCollarRoughPartSlice_three_eq_zero_of_le`, `crossingCollarR12BilinearSum`,
   `crossingCollarR2DiagSum`, `crossingCollarR1AddR2_eq_bilinear_add_diag`,
   `abs_crossingCollarR2DiagSum_le`, `eventually_abs_crossingCollarR2DiagSum_lt_twinSieveScale`,
   `hyperbolaRegimeI_add_oddRegimeII_of_odd_smooth`,
   `regimeIIModelSum_eq_at_one_sub_shortSmoothLiouville`)**:
   - **Exact `R₃ = 0` Annihilation Above `N + 2 ≤ E₀ * z ^ 3`**: Proves `crossingCollarRoughPartSlice 3
     z E₀ D N = 0` identically whenever `N + 2 ≤ E₀ * z ^ 3` (which holds eventually at any sub-BV
     cutoff `θ_E > 19/100`, e.g. `(θ_E, θ_{U₀}, θ_{V₀}, β) = (39/200, 1/5, 1/5, 27/100)` where
     `4 θ_{U₀} + θ_E = 199/200 < 1` keeps Type I strictly sub-Bombieri–Vinogradov).
   - **Single Bilinear `(M, r)` Collapse of `R₁ + R₂`**: Without substituting `|T|` from global
     duality, factoring `p + 2 = M * r` by its greatest prime divisor `r = maxPrimeFac (p + 2) ≥ z`
     collapses `R₁ + R₂` with **zero error** into one single bilinear shifted-prime sum
     `crossingCollarR12BilinearSum` over `E₀ < M ≤ (N + 2) / z` (`roughOmega z M ≤ 1`, carrying the
     uniform weight `-oddHyperbolaRegimeII z E₀ M` across both `R₁` and off-diagonal `R₂`) plus the
     repeated-rough-prime diagonal `crossingCollarR2DiagSum`, which is discharged **unconditionally**
     in `O(E₀ N / z) = O(N^{83/100}) = o(W)`.
   - **Duality-Free 1-Variable Model Main-Term Collapse**: Proves that for **every** odd `< z`-smooth
     integer `S ≥ 1` (including non-squarefree `1 < S ≤ E₀`),
     `hyperbolaRegimeI z E₀ S + oddHyperbolaRegimeII z E₀ S = if S = 1 then 1 else 0`. Thus any
     twin-prime-free 1-variable rough-multiplicity model `F(S)` collapses
     `∑_{S > E₀} oddHyperbolaRegimeII z E₀ S * F(S) = F(1) - ∑_{e ≤ E₀} ∑_t λ(t) F(e * t)`
     algebraically without touching `|T|`.

2. **Certified Polynomial Power Saving `≤ N^{199/200}` on the Full Type-II Box Sum Under Random-Walk
   Cancellation (`eventually_subBV_typeIIBoxSum_le_rpow199_div_200_of_randomWalk`)**:
   Replaces the `(1 + log N)^{-59}` boundary-rounding clamp in
   `eventually_subBV_typeIIBoxSum_le_of_weightedTwoPointSq` (which capped the fourth-root Type-II
   off-diagonal at `O(N / (1 + log N)^{9/4})`) by the genuine `10/100 < 14/100` polynomial gap
   `(4 * e) / ΔV_b ≤ N^{-3/100} / (1 + log N)^38` together with the `√(E₀ / U₂) ≤ 2 N^{-2/100}`
   diagonal saving, proving `|vaughanTypeIISmoothBoxFiberSum| ≤ N^{199/200}` under random-walk
   2-point cancellation.

3. **Split-Well-Factorable Connections for Half-Exponent `(1 + log N)^{-23/2}` and Random-Walk
   Corollaries (`twinPrimeConjecture_of_splitWellFactorable_expHalf23_twoPoint_and_roughPartSlices`,
   `twinPrimeConjecture_of_splitWellFactorable_randomWalk_twoPoint_and_roughPartSlices`)**:
   Connects both corollaries directly to `IsOddSplitWellFactorable J` (Maynard II Section 9
   quantifier order) and box-adaptive `IsOddBoundedConvolution` splits.

4. **Explicit Literature Sieve Bridges for `E_box_conv` (Maynard II Proposition 8.2) & `E_disc`
   (Pascadi Theorem 5.4) and Upgraded Bilinear-`R₁+R₂` Master Reduction
   (`maynardIIBoxPolylogBound`, `eventually_sum_triprimeTopBandBoxes_maynardIIPolylog_lt_twinSieveScale`,
   `siftedTwinPrimeCollarSlice`, `siftedTwinCandidates_card_eq_base_sub_collar`,
   `siftedTwinCandidates_ge_of_baseLower_and_collarUpperSieve`,
   `twinPrimeConjecture_of_bilinearR1R2_maynardIIProp82_and_twoPointMeanSquare`)**:
   Formalizes the exact 1-step Buchstab collar identity and factorized-modulus `(p₁, c)` linear-sieve
   transfer producing `E_disc` (Pascadi `arXiv:2505.00653`, Theorem 5.4), proves that local-scale
   Maynard-II Proposition 8.2 polylogarithmic bounds `C_M2 * x_b / (1 + log x_b)^A` (`A ≥ 41`) sum
   across `triprimeTopBandBoxes` to `o(W)`, and states the upgraded master theorem directly on the
   unified bilinear `R₁ + R₂` sum.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators Classical

/-! ### Part 1: Exact `R₃ = 0` Cutoff Annihilation, Largest-Rough-Prime Bilinear Collapse of `R₁ + R₂`, and Duality-Free 1-Variable Main-Term Identity -/

/-- **Exact `R₃ = 0` Annihilation Whenever `N + 2 ≤ E₀ * z ^ 3`**:
For `2 ≤ z` and `1 ≤ E₀`, if `N + 2 ≤ E₀ * z ^ 3`, every `p ≤ N` with `roughOmega z (p + 2) = 3`
has `smoothPart z (p + 2) ≤ E₀`, forcing `crossingCollarRoughPartSlice 3 z E₀ D N = 0` identically. -/
theorem crossingCollarRoughPartSlice_three_eq_zero_of_le
    {z E₀ D N : ℕ} (hz : 2 ≤ z) (hE₀ : 1 ≤ E₀) (hN : N + 2 ≤ E₀ * z ^ 3) :
    crossingCollarRoughPartSlice 3 z E₀ D N = 0 := by
  rw [crossingCollarRoughPartSlice_eq_sum_smoothPart_gt (by decide : 1 ≤ 3) hz hE₀ N]
  have hempty :
      (Finset.Ioc D N).filter
        (fun p => Nat.Prime p ∧ roughOmega z (p + 2) = 3 ∧ E₀ < smoothPart z (p + 2)) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    rintro p hp ⟨_, hω, hE_lt⟩
    have hp_le : p ≤ N := (Finset.mem_Ioc.mp hp).2
    have hprod := smoothPart_mul_roughPart z (by omega : p + 2 ≠ 0)
    have hr_ge : z ^ 3 ≤ roughPart z (p + 2) := by
      have := pow_roughOmega_le_roughPart z (p + 2)
      rwa [hω] at this
    have hz3_pos : 0 < z ^ 3 := Nat.pow_pos (by omega)
    have hmul_le : smoothPart z (p + 2) * z ^ 3 ≤ E₀ * z ^ 3 := by
      calc
        smoothPart z (p + 2) * z ^ 3
            ≤ smoothPart z (p + 2) * roughPart z (p + 2) := Nat.mul_le_mul_left _ hr_ge
        _ = p + 2 := hprod
        _ ≤ N + 2 := by omega
        _ ≤ E₀ * z ^ 3 := hN
    have hsm_le : smoothPart z (p + 2) ≤ E₀ := Nat.le_of_mul_le_mul_right hmul_le hz3_pos
    omega
  rw [hempty, Finset.sum_empty]

/-- **Sub-BV `(39/200, 1/5, 1/5, 27/100)` Eventual Annihilation of `R₃`**:
At `(θ_E, θ_{U₀}, θ_{V₀}, β) = (39/200, 1/5, 1/5, 27/100)` (`4 * (1/5) + 39/200 = 199/200 < 1`,
keeping Type-I moduli strictly below Bombieri–Vinogradov level `X_e^{1/2}`), `3 * (27/100) + 39/200
= 201/200 > 1` forces `crossingCollarRoughPartSlice 3 ⌊N^{27/100}⌋₊ (R_scale (39/200) N) D N = 0`
eventually for all `N` and all `D`. -/
theorem eventually_crossingCollarRoughPartSlice_three_eq_zero_at_39_200 :
    ((4 : ℝ) * (1 / 5) + 39 / 200 < 1) ∧
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ D : ℕ,
        crossingCollarRoughPartSlice 3 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          (R_scale (39 / 200) N) D N = 0 := by
  refine ⟨by norm_num, ?_⟩
  have hr27 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hr39 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (39 / 200 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 39 / 200)).comp tendsto_natCast_atTop_atTop
  have hr005 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 200 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 200)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 4,
    hr27.eventually_ge_atTop 4, hr39.eventually_ge_atTop 4, hr005.eventually_ge_atTop 32]
    with N hN4 hz4 hE4 hgap D
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (39 / 200) N
  have hz2 : 2 ≤ z := by have : 4 ≤ z := Nat.le_floor hz4; omega
  have hE1 : 1 ≤ E₀ := one_le_R_scale (39 / 200) N
  refine crossingCollarRoughPartSlice_three_eq_zero_of_le hz2 hE1 ?_
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ (z : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (27 / 100 : ℝ))
    dsimp [z] at hlt ⊢; linarith
  have hE_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (39 / 200 : ℝ) ≤ (E₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (39 / 200 : ℝ))
    have hfl_le : (⌊(N : ℝ) ^ (39 / 200 : ℝ)⌋₊ : ℝ) ≤ (E₀ : ℝ) := by
      exact_mod_cast (le_max_right 1 ⌊(N : ℝ) ^ (39 / 200 : ℝ)⌋₊)
    linarith
  have hprod_lo : (2 : ℝ) * (N : ℝ) ≤ (E₀ : ℝ) * (z : ℝ) ^ 3 := by
    have hz3 : ((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) ^ 3 ≤ (z : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hz_lo 3
    calc
      (2 : ℝ) * (N : ℝ)
          = (1 / 16 : ℝ) * ((32 : ℝ) * (N : ℝ)) := by ring
      _ ≤ (1 / 16 : ℝ) * ((N : ℝ) ^ (1 / 200 : ℝ) * (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgap hN_pos.le) (by norm_num)
      _ = ((1 / 2 : ℝ) * (N : ℝ) ^ (39 / 200 : ℝ)) *
            (((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) ^ 3) := by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (27 / 100 : ℝ)) 3,
            ← Real.rpow_mul hN_pos.le]
          have h1 : (N : ℝ) ^ (1 / 200 : ℝ) * (N : ℝ) = (N : ℝ) ^ (201 / 200 : ℝ) := by
            nth_rw 2 [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_add hN_pos]; congr 1; norm_num
          have h2 : (N : ℝ) ^ (39 / 200 : ℝ) * (N : ℝ) ^ ((27 / 100 : ℝ) * (3 : ℕ)) =
              (N : ℝ) ^ (201 / 200 : ℝ) := by
            rw [← Real.rpow_add hN_pos]; congr 1; norm_num
          rw [h1]; linear_combination (1 / 16 : ℝ) * h2.symm
      _ ≤ (E₀ : ℝ) * (z : ℝ) ^ 3 :=
          mul_le_mul hE_lo hz3 (by positivity) (Nat.cast_nonneg _)
  have hcast : ((N + 2 : ℕ) : ℝ) ≤ ((E₀ * z ^ 3 : ℕ) : ℝ) := by
    have hN4_r : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    push_cast; linarith
  exact Nat.cast_le.mp hcast

private lemma sup_id_mem_of_nonempty {S : Finset ℕ} (hS : S.Nonempty) :
    S.sup id ∈ S := by
  induction S using Finset.cons_induction with
  | empty => cases Finset.not_nonempty_empty hS
  | cons a T haT ih =>
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [Finset.sup_cons]
      rcases le_total a (T.sup id) with h | h
      · rw [show id a ⊔ T.sup id = T.sup id from sup_eq_right.mpr h]
        exact Finset.mem_cons_of_mem (ih hne)
      · rw [show id a ⊔ T.sup id = a from sup_eq_left.mpr h]
        exact Finset.mem_cons_self a T

/-- For every `2 ≤ k`, `maxPrimeFac k` is prime and divides `k`. -/
theorem maxPrimeFac_prime_and_dvd {k : ℕ} (hk : 2 ≤ k) :
    Nat.Prime (maxPrimeFac k) ∧ maxPrimeFac k ∣ k := by
  let S := (Finset.Icc 1 k).filter (fun p => Nat.Prime p ∧ p ∣ k)
  have hmin_pr : Nat.Prime k.minFac := Nat.minFac_prime (by omega)
  have hmin_dvd : k.minFac ∣ k := Nat.minFac_dvd k
  have hmin_mem : k.minFac ∈ S :=
    Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hmin_pr.pos, Nat.le_of_dvd (by omega) hmin_dvd⟩, hmin_pr, hmin_dvd⟩
  have hsup_mem : maxPrimeFac k ∈ S := sup_id_mem_of_nonempty ⟨k.minFac, hmin_mem⟩
  exact (Finset.mem_filter.mp hsup_mem).2

/-- When `1 ≤ M` and `r` is prime with `maxPrimeFac M < r`, `maxPrimeFac (M * r) = r` and
`¬ (r ^ 2 ∣ M * r)`. -/
theorem maxPrimeFac_mul_prime_eq_and_not_sq_dvd
    {M r : ℕ} (hM : 1 ≤ M) (hr : Nat.Prime r) (hlt : maxPrimeFac M < r) :
    maxPrimeFac (M * r) = r ∧ ¬ (r ^ 2 ∣ M * r) := by
  have hMr_pos : 1 ≤ M * r := Nat.mul_pos hM hr.pos
  have hle : maxPrimeFac (M * r) ≤ r := by
    rw [maxPrimeFac_le_iff hMr_pos]
    intro p hp hp_dvd
    rcases hp.dvd_mul.mp hp_dvd with hpM | hpr
    · exact (le_maxPrimeFac_of_prime_dvd hM hp hpM).trans hlt.le
    · have heq := ((Nat.dvd_prime hr).mp hpr).resolve_left hp.ne_one
      omega
  have hge : r ≤ maxPrimeFac (M * r) :=
    le_maxPrimeFac_of_prime_dvd hMr_pos hr (dvd_mul_left r M)
  refine ⟨le_antisymm hle hge, ?_⟩
  intro hsq
  rw [sq, mul_comm M r] at hsq
  have hrM : r ∣ M := (Nat.mul_dvd_mul_iff_left hr.pos).mp hsq
  exact not_le_of_gt hlt (le_maxPrimeFac_of_prime_dvd hM hr hrM)

private lemma roughOmega_prime_of_ge {z r : ℕ} (hr : Nat.Prime r) (hzr : z ≤ r) :
    roughOmega z r = 1 := by
  have hrough : IsRough z r := by
    intro p hp hpr
    have heq := ((Nat.dvd_prime hr).mp hpr).resolve_left hp.ne_one
    omega
  rw [roughOmega_eq_bigOmega_of_isRough hrough]
  unfold bigOmega
  rw [Nat.primeFactorsList_prime hr]
  rfl

private lemma smoothSqfreeDivisors_mul_prime_of_ge
    {z M r : ℕ} (hM : M ≠ 0) (hr : Nat.Prime r) (hzr : z ≤ r) :
    smoothSqfreeDivisors z (M * r) = smoothSqfreeDivisors z M := by
  classical
  have hMr_ne : M * r ≠ 0 := Nat.mul_ne_zero hM hr.ne_zero
  ext e
  simp only [smoothSqfreeDivisors, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨heMr, _⟩, hsq, hall⟩
    have hcop : Nat.Coprime e r :=
      ((Nat.Prime.coprime_iff_not_dvd hr).mpr (fun her => not_le_of_gt (hall r hr her) hzr)).symm
    rw [mul_comm] at heMr
    exact ⟨⟨hcop.dvd_of_dvd_mul_left heMr, hM⟩, hsq, hall⟩
  · rintro ⟨⟨heM, _⟩, hsq, hall⟩
    exact ⟨⟨dvd_mul_of_dvd_left heM r, hMr_ne⟩, hsq, hall⟩

/-- Multiplying any odd `M ≥ 1` by an odd prime `r ≥ z` negates both `hyperbolaRegimeI z E₀` and
`oddHyperbolaRegimeII z E₀` (`1 ≤ E₀`). -/
theorem oddHyperbolaRegimeII_mul_rough_prime
    {z E₀ M r : ℕ} (hE₀ : 1 ≤ E₀) (hM_odd : M % 2 = 1)
    (hr : Nat.Prime r) (hr_odd : r % 2 = 1) (hzr : z ≤ r) :
    hyperbolaRegimeI z E₀ (M * r) = -hyperbolaRegimeI z E₀ M ∧
      oddHyperbolaRegimeII z E₀ (M * r) = -oddHyperbolaRegimeII z E₀ M := by
  have hM_ne : M ≠ 0 := by omega
  have hMr_ne : M * r ≠ 0 := Nat.mul_ne_zero hM_ne hr.ne_zero
  have hMr_odd : (M * r) % 2 = 1 := by
    rw [Nat.mul_mod, hM_odd, hr_odd]
  have hregI : hyperbolaRegimeI z E₀ (M * r) = -hyperbolaRegimeI z E₀ M := by
    unfold hyperbolaRegimeI
    rw [smoothSqfreeDivisors_mul_prime_of_ge hM_ne hr hzr, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e he => ?_
    have heM : e ∣ M := (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1).1
    have he_pos : 0 < e := Nat.pos_of_dvd_of_pos heM (by omega)
    have hdiv : (M * r) / e = r * (M / e) := by
      have hmul : e * (r * (M / e)) = M * r := by
        calc
          e * (r * (M / e)) = (e * (M / e)) * r := by ring
          _ = M * r := by rw [Nat.mul_div_cancel' heM]
      rw [← hmul, Nat.mul_div_right _ he_pos]
    have hMe_ne : M / e ≠ 0 := by
      intro h0; have := Nat.mul_div_cancel' heM; rw [h0, mul_zero] at this; exact hM_ne this.symm
    rw [hdiv, liouvilleSign_prime_mul hr hMe_ne]
  refine ⟨hregI, ?_⟩
  have h1 := rough_liouvilleSign_eq_hyperbolaRegimeI_add_regimeII z E₀ (by omega : 1 ≤ M)
  have h2 := (oddSieveWeight_smoothShortOddModuli_eq_hyperbolaRegimeI_of_odd z E₀
    (by omega : 1 ≤ M) hM_odd).2
  rw [← h2] at h1
  have h3 := rough_liouvilleSign_eq_hyperbolaRegimeI_add_regimeII z E₀ (by omega : 1 ≤ M * r)
  have h4 := (oddSieveWeight_smoothShortOddModuli_eq_hyperbolaRegimeI_of_odd z E₀
    (by omega : 1 ≤ M * r) hMr_odd).2
  rw [← h4] at h3
  have hr_iff : IsRough z (M * r) ↔ IsRough z M := by
    constructor
    · intro h p hp hpM
      exact h p hp (dvd_mul_of_dvd_left hpM r)
    · intro h p hp hpMr
      rcases hp.dvd_mul.mp hpMr with hpM | hpr
      · exact h p hp hpM
      · have heq := ((Nat.dvd_prime hr).mp hpr).resolve_left hp.ne_one
        omega
  have hl_neg :
      (if IsRough z (M * r) then liouvilleSign (M * r) else 0) =
        -(if IsRough z M then liouvilleSign M else 0) := by
    by_cases hRM : IsRough z M
    · have hRMr : IsRough z (M * r) := hr_iff.mpr hRM
      simp only [hRM, hRMr, ↓reduceIte]
      rw [mul_comm M r, liouvilleSign_prime_mul hr hM_ne]
    · have hRMr : ¬ IsRough z (M * r) := fun h => hRM (hr_iff.mp h)
      simp only [hRM, hRMr, ↓reduceIte, neg_zero]
  have _ := hE₀
  linarith only [h1, h3, hregI, hl_neg]

/-- **Single Bilinear Shifted-Prime Sum Unifying `R₁` and Off-Diagonal `R₂`**:
Factors `p + 2 = M * r` by its unique greatest prime divisor `r = maxPrimeFac (p + 2) ≥ z`,
combining `R₁` (`roughOmega z M = 0`) and distinct-prime `R₂` (`roughOmega z M = 1`) under the
single uniform weight `-oddHyperbolaRegimeII z E₀ M`. -/
noncomputable def crossingCollarR12BilinearSum (z E₀ D N : ℕ) : ℝ :=
  -∑ M ∈ (Finset.Ioc E₀ ((N + 2) / z)).filter
      (fun M => M % 2 = 1 ∧ roughOmega z M ≤ 1),
    (oddHyperbolaRegimeII z E₀ M : ℝ) *
      (((Finset.Ioc (max (z - 1) (maxPrimeFac M)) ((N + 2) / M)).filter
        (fun r => Nat.Prime r ∧ D < M * r - 2 ∧ M * r - 2 ≤ N ∧
          Nat.Prime (M * r - 2))).card : ℝ)

/-- **Repeated-Rough-Prime Diagonal of `R₂`** (`p + 2 = S * r ^ 2` with `r = maxPrimeFac (p + 2) ≥ z`). -/
noncomputable def crossingCollarR2DiagSum (z E₀ D N : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Ioc D N).filter
      (fun p => Nat.Prime p ∧ roughOmega z (p + 2) = 2 ∧
        (maxPrimeFac (p + 2)) ^ 2 ∣ (p + 2)),
    (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ)

/-- **Exact Largest-Rough-Prime Bilinear Collapse of `R₁ + R₂`**:
For `3 ≤ z`, `1 ≤ E₀`, and `2 ≤ D`, `R₁ + R₂` equals `crossingCollarR12BilinearSum` plus the
repeated-rough-prime diagonal `crossingCollarR2DiagSum` with zero error and zero reliance on
`|twinPrimesInWindow D N|` or global duality. -/
theorem crossingCollarR1AddR2_eq_bilinear_add_diag
    {z E₀ D : ℕ} (hz : 3 ≤ z) (hE₀ : 1 ≤ E₀) (hD : 2 ≤ D) (N : ℕ) :
    crossingCollarRoughPartSlice 1 z E₀ D N +
        crossingCollarRoughPartSlice 2 z E₀ D N =
      crossingCollarR12BilinearSum z E₀ D N +
        crossingCollarR2DiagSum z E₀ D N := by
  classical
  have hslice_unfilt : ∀ k : ℕ, 1 ≤ k →
      crossingCollarRoughPartSlice k z E₀ D N =
        ∑ p ∈ (Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ roughOmega z (p + 2) = k),
          (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ) := by
    intro k hk
    rw [crossingCollarRoughPartSlice_eq_sum_smoothPart_gt hk (by omega) hE₀ N]
    refine Finset.sum_subset (fun p hp => ?_) (fun p hp hnot => ?_)
    · rcases Finset.mem_filter.mp hp with ⟨hp1, hpr, hω, _⟩
      exact Finset.mem_filter.mpr ⟨hp1, hpr, hω⟩
    · rcases Finset.mem_filter.mp hp with ⟨hp1, hpr, hω⟩
      have hle : smoothPart z (p + 2) ≤ E₀ := by
        by_contra hgt
        exact hnot (Finset.mem_filter.mpr ⟨hp1, hpr, hω, not_le.mp hgt⟩)
      rw [oddHyperbolaRegimeII_eq_zero_of_smoothPart_le (by omega) hle]
      norm_num
  rw [hslice_unfilt 1 (by decide), hslice_unfilt 2 (by decide)]
  let P₁ := (Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ roughOmega z (p + 2) = 1)
  let P₂ := (Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ roughOmega z (p + 2) = 2)
  have hdisj₁₂ : Disjoint P₁ P₂ := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2; omega
  have hunion₁₂ : P₁ ∪ P₂ =
      (Finset.Ioc D N).filter
        (fun p => Nat.Prime p ∧ (roughOmega z (p + 2) = 1 ∨ roughOmega z (p + 2) = 2)) := by
    ext p; simp only [P₁, P₂, Finset.mem_union, Finset.mem_filter]; tauto
  change (∑ p ∈ P₁, (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ)) +
      (∑ p ∈ P₂, (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ)) = _
  rw [← Finset.sum_union hdisj₁₂, hunion₁₂]
  let P₁₂ := (Finset.Ioc D N).filter
    (fun p => Nat.Prime p ∧ (roughOmega z (p + 2) = 1 ∨ roughOmega z (p + 2) = 2))
  let sqPred : ℕ → Prop := fun p => (maxPrimeFac (p + 2)) ^ 2 ∣ (p + 2)
  rw [← Finset.sum_filter_add_sum_filter_not P₁₂ sqPred
    (fun p => (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ)), add_comm]
  -- First show `P₁₂.filter sqPred` gives `crossingCollarR2DiagSum`:
  have hdiag_set : P₁₂.filter sqPred =
      (Finset.Ioc D N).filter
        (fun p => Nat.Prime p ∧ roughOmega z (p + 2) = 2 ∧
          (maxPrimeFac (p + 2)) ^ 2 ∣ (p + 2)) := by
    ext p
    simp only [P₁₂, sqPred, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp_ioc, hpr, h1 | h2⟩, hsq⟩
      · -- Rule out `roughOmega z (p + 2) = 1` when `r ^ 2 ∣ (p + 2)`:
        exfalso
        have hr_ge_z : z ≤ maxPrimeFac (p + 2) := by
          have hex : ∃ q ∈ (p + 2).primeFactorsList, z ≤ q := by
            by_contra hno
            push Not at hno
            have h0 : roughOmega z (p + 2) = 0 := by
              unfold roughOmega
              rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
              intro q hq; simp [show ¬ (z ≤ q) from not_le.mpr (hno q hq)]
            omega
          rcases hex with ⟨q, hq_mem, hzq⟩
          exact hzq.trans (le_maxPrimeFac_of_prime_dvd (by omega)
            (Nat.prime_of_mem_primeFactorsList hq_mem)
            (Nat.dvd_of_mem_primeFactorsList hq_mem))
        rcases maxPrimeFac_prime_and_dvd (by omega : 2 ≤ p + 2) with ⟨hr_pr, _⟩
        rcases hsq with ⟨c, hc⟩
        have hc_ne : c ≠ 0 := by intro h0; rw [h0, mul_zero] at hc; omega
        have hr_ne : maxPrimeFac (p + 2) ≠ 0 := hr_pr.ne_zero
        have hω2 : 2 ≤ roughOmega z (p + 2) := by
          rw [hc, sq, mul_assoc,
            roughOmega_mul z hr_ne (Nat.mul_ne_zero hr_ne hc_ne),
            roughOmega_mul z hr_ne hc_ne,
            roughOmega_prime_of_ge hr_pr hr_ge_z]
          omega
        omega
      · exact ⟨hp_ioc, hpr, h2, hsq⟩
    · rintro ⟨hp_ioc, hpr, h2, hsq⟩
      exact ⟨⟨hp_ioc, hpr, Or.inr h2⟩, hsq⟩
  have hdiag_eq :
      (∑ p ∈ P₁₂.filter sqPred, (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ)) =
        crossingCollarR2DiagSum z E₀ D N := by
    unfold crossingCollarR2DiagSum; rw [hdiag_set]
  rw [hdiag_eq]
  congr 1
  -- Now match `∑ p ∈ P₁₂.filter (¬ sqPred)` with `crossingCollarR12BilinearSum`:
  -- Restrict to `E₀ < (p + 2) / maxPrimeFac (p + 2)` since terms with `M ≤ E₀` vanish:
  let P_off := (P₁₂.filter (fun p => ¬ sqPred p)).filter
    (fun p => E₀ < (p + 2) / maxPrimeFac (p + 2))
  have hoff_restrict :
      (∑ p ∈ P₁₂.filter (fun p => ¬ sqPred p), (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ)) =
        ∑ p ∈ P_off, (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnot => ?_).symm
    have hM_le : (p + 2) / maxPrimeFac (p + 2) ≤ E₀ := by
      by_contra hgt
      exact hnot (Finset.mem_filter.mpr ⟨hp, not_le.mp hgt⟩)
    rcases Finset.mem_filter.mp hp with ⟨hp12, _⟩
    rcases Finset.mem_filter.mp hp12 with ⟨hp_ioc, hpr, hω12⟩
    have hp_gt2 : 2 < p := lt_of_le_of_lt hD (Finset.mem_Ioc.mp hp_ioc).1
    have hp_odd : p % 2 = 1 := hpr.eq_two_or_odd.resolve_left (by omega)
    have hk_odd : (p + 2) % 2 = 1 := by omega
    rcases maxPrimeFac_prime_and_dvd (by omega : 2 ≤ p + 2) with ⟨hr_pr, hr_dvd⟩
    have hr_ge_z : z ≤ maxPrimeFac (p + 2) := by
      have hex : ∃ q ∈ (p + 2).primeFactorsList, z ≤ q := by
        by_contra hno
        push Not at hno
        have h0 : roughOmega z (p + 2) = 0 := by
          unfold roughOmega
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro q hq; simp [show ¬ (z ≤ q) from not_le.mpr (hno q hq)]
        rcases hω12 with h1 | h2 <;> omega
      rcases hex with ⟨q, hq_mem, hzq⟩
      exact hzq.trans (le_maxPrimeFac_of_prime_dvd (by omega)
        (Nat.prime_of_mem_primeFactorsList hq_mem)
        (Nat.dvd_of_mem_primeFactorsList hq_mem))
    have hr_odd : maxPrimeFac (p + 2) % 2 = 1 := hr_pr.eq_two_or_odd.resolve_left (by omega)
    set M := (p + 2) / maxPrimeFac (p + 2)
    have hMr : M * maxPrimeFac (p + 2) = p + 2 := by
      rw [mul_comm]; exact Nat.mul_div_cancel' hr_dvd
    have hM_ne : M ≠ 0 := by intro h0; rw [h0, zero_mul] at hMr; omega
    have hM_odd : M % 2 = 1 := by
      have hm := congrArg (· % 2) hMr
      rw [Nat.mul_mod, hr_odd, mul_one, Nat.mod_mod, hk_odd] at hm
      exact hm
    have hsm_le : smoothPart z M ≤ E₀ := by
      have hsm_mul := smoothPart_mul_roughPart z hM_ne
      have hrp_pos : 1 ≤ roughPart z M :=
        Nat.pos_of_ne_zero (liouvilleSign_roughPart_eq_pow_roughOmega z M).1
      have : smoothPart z M ≤ M := by
        calc smoothPart z M = smoothPart z M * 1 := (mul_one _).symm
          _ ≤ smoothPart z M * roughPart z M := Nat.mul_le_mul_left _ hrp_pos
          _ = M := hsm_mul
      exact this.trans hM_le
    have hzeroM : oddHyperbolaRegimeII z E₀ M = 0 :=
      oddHyperbolaRegimeII_eq_zero_of_smoothPart_le hM_ne hsm_le
    rw [← hMr, (oddHyperbolaRegimeII_mul_rough_prime hE₀ hM_odd hr_pr hr_odd hr_ge_z).2,
      hzeroM, neg_zero, Int.cast_zero]
  rw [hoff_restrict]
  unfold crossingCollarR12BilinearSum
  let M_set := (Finset.Ioc E₀ ((N + 2) / z)).filter
    (fun M => M % 2 = 1 ∧ roughOmega z M ≤ 1)
  let R_set (M : ℕ) := (Finset.Ioc (max (z - 1) (maxPrimeFac M)) ((N + 2) / M)).filter
    (fun r => Nat.Prime r ∧ D < M * r - 2 ∧ M * r - 2 ≤ N ∧ Nat.Prime (M * r - 2))
  have hrhs_sigma :
      (-∑ M ∈ M_set, (oddHyperbolaRegimeII z E₀ M : ℝ) * ((R_set M).card : ℝ)) =
        ∑ mr ∈ M_set.sigma R_set, -(oddHyperbolaRegimeII z E₀ mr.1 : ℝ) := by
    rw [Finset.sum_sigma, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun M _ => ?_
    simp [mul_comm]
  rw [hrhs_sigma]
  refine Finset.sum_bij (fun p _ => ⟨(p + 2) / maxPrimeFac (p + 2), maxPrimeFac (p + 2)⟩)
    ?hmem ?hinj ?hsurj ?hval
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_nsq, hE_lt_M⟩
    rcases Finset.mem_filter.mp hp_nsq with ⟨hp12, hnsq⟩
    rcases Finset.mem_filter.mp hp12 with ⟨hp_ioc, hpr, hω12⟩
    rcases Finset.mem_Ioc.mp hp_ioc with ⟨hDp, hpN⟩
    have hp_gt2 : 2 < p := lt_of_le_of_lt hD hDp
    have hk_odd : (p + 2) % 2 = 1 := by
      have := hpr.eq_two_or_odd.resolve_left (by omega); omega
    set r := maxPrimeFac (p + 2)
    set M := (p + 2) / r
    rcases maxPrimeFac_prime_and_dvd (by omega : 2 ≤ p + 2) with ⟨hr_pr, hr_dvd⟩
    have hMr : M * r = p + 2 := by rw [mul_comm]; exact Nat.mul_div_cancel' hr_dvd
    have hr_ge_z : z ≤ r := by
      have hex : ∃ q ∈ (p + 2).primeFactorsList, z ≤ q := by
        by_contra hno
        push Not at hno
        have h0 : roughOmega z (p + 2) = 0 := by
          unfold roughOmega
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro q hq; simp [show ¬ (z ≤ q) from not_le.mpr (hno q hq)]
        rcases hω12 with h1 | h2 <;> omega
      rcases hex with ⟨q, hq_mem, hzq⟩
      exact hzq.trans (le_maxPrimeFac_of_prime_dvd (by omega)
        (Nat.prime_of_mem_primeFactorsList hq_mem)
        (Nat.dvd_of_mem_primeFactorsList hq_mem))
    have hr_odd : r % 2 = 1 := hr_pr.eq_two_or_odd.resolve_left (by omega)
    have hM_ne : M ≠ 0 := by intro h0; rw [h0, zero_mul] at hMr; omega
    have hM_odd : M % 2 = 1 := by
      have hm := congrArg (· % 2) hMr
      rw [Nat.mul_mod, hr_odd, mul_one, Nat.mod_mod, hk_odd] at hm; exact hm
    have hM_hi : M ≤ (N + 2) / z := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < z)]
      calc M * z ≤ M * r := Nat.mul_le_mul_left M hr_ge_z
        _ = p + 2 := hMr
        _ ≤ N + 2 := by omega
    have hω_Mr : roughOmega z (p + 2) = roughOmega z M + 1 := by
      rw [← hMr, roughOmega_mul z hM_ne hr_pr.ne_zero, roughOmega_prime_of_ge hr_pr hr_ge_z]
    have hωM : roughOmega z M ≤ 1 := by rcases hω12 with h1 | h2 <;> omega
    have hmpM_lt_r : maxPrimeFac M < r := by
      rw [maxPrimeFac_lt_iff (by omega : 1 ≤ M) hr_pr.pos]
      intro q hq hqM
      have hq_le_r : q ≤ r :=
        le_maxPrimeFac_of_prime_dvd (by omega) hq (hMr ▸ dvd_mul_of_dvd_left hqM r)
      have hq_ne_r : q ≠ r := by
        intro hqr; subst hqr
        apply hnsq
        change r ^ 2 ∣ p + 2
        rw [sq, ← hMr, mul_comm M r]
        exact Nat.mul_dvd_mul_left r hqM
      omega
    have hr_hi : r ≤ (N + 2) / M := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < M), mul_comm, hMr]; omega
    have hMr_sub : M * r - 2 = p := by omega
    refine Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Ioc.mpr ⟨hE_lt_M, hM_hi⟩, hM_odd, hωM⟩, ?_⟩
    have hzr1 : z - 1 < r := lt_of_lt_of_le (by omega : z - 1 < z) hr_ge_z
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨max_lt hzr1 hmpM_lt_r, hr_hi⟩, ?_⟩
    rw [hMr_sub]
    exact ⟨hr_pr, hDp, hpN, hpr⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Sigma.mk.inj_iff.mp heq with ⟨hM_eq, hr_eq⟩
    have hr_eq' : maxPrimeFac (p₁ + 2) = maxPrimeFac (p₂ + 2) := eq_of_heq hr_eq
    have hdvd₁ : maxPrimeFac (p₁ + 2) ∣ (p₁ + 2) := (maxPrimeFac_prime_and_dvd (by omega)).2
    have hdvd₂ : maxPrimeFac (p₂ + 2) ∣ (p₂ + 2) := (maxPrimeFac_prime_and_dvd (by omega)).2
    have hm₁ := Nat.div_mul_cancel hdvd₁
    have hm₂ := Nat.div_mul_cancel hdvd₂
    rw [hM_eq, hr_eq'] at hm₁
    have : p₁ + 2 = p₂ + 2 := hm₁.symm.trans hm₂
    omega
  · rintro ⟨M, r⟩ hmr
    rcases Finset.mem_sigma.mp hmr with ⟨hM_mem, hr_mem⟩
    dsimp only at hM_mem hr_mem ⊢
    rcases Finset.mem_filter.mp hM_mem with ⟨hM_ioc, hM_odd, hωM⟩
    rcases Finset.mem_Ioc.mp hM_ioc with ⟨hE_lt_M, _⟩
    rcases Finset.mem_filter.mp hr_mem with ⟨hr_ioc, hr_pr, hDp, hpN, hpr⟩
    rcases Finset.mem_Ioc.mp hr_ioc with ⟨hmax_lt_r, _⟩
    have hz_le_r : z ≤ r := by have := (max_lt_iff.mp hmax_lt_r).1; omega
    have hmp_lt_r : maxPrimeFac M < r := (max_lt_iff.mp hmax_lt_r).2
    set p := M * r - 2
    have hMr_ge4 : 4 ≤ M * r := Nat.mul_le_mul (by omega : 2 ≤ M) (by omega : 2 ≤ r)
    have hp2_eq : p + 2 = M * r := by omega
    rcases maxPrimeFac_mul_prime_eq_and_not_sq_dvd (by omega : 1 ≤ M) hr_pr hmp_lt_r with
      ⟨hmp_Mr, hnsq_Mr⟩
    have hmp_p2 : maxPrimeFac (p + 2) = r := by rw [hp2_eq, hmp_Mr]
    have hdiv_p2 : (p + 2) / maxPrimeFac (p + 2) = M := by
      rw [hmp_p2, hp2_eq, Nat.mul_div_left M hr_pr.pos]
    have hω_p2 : roughOmega z (p + 2) = 1 ∨ roughOmega z (p + 2) = 2 := by
      have hω_eq : roughOmega z (p + 2) = roughOmega z M + 1 := by
        rw [hp2_eq, roughOmega_mul z (by omega) hr_pr.ne_zero,
          roughOmega_prime_of_ge hr_pr hz_le_r]
      omega
    refine ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hDp, hpN⟩, hpr, hω_p2⟩, ?_⟩, ?_⟩, ?_⟩
    · dsimp [sqPred]; rwa [hmp_p2, hp2_eq]
    · rwa [hdiv_p2]
    · exact Sigma.ext hdiv_p2 (heq_of_eq hmp_p2)
  · intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_nsq, _⟩
    rcases Finset.mem_filter.mp hp_nsq with ⟨hp12, _⟩
    rcases Finset.mem_filter.mp hp12 with ⟨hp_ioc, hpr, hω12⟩
    have hp_gt2 : 2 < p := lt_of_le_of_lt hD (Finset.mem_Ioc.mp hp_ioc).1
    have hk_odd : (p + 2) % 2 = 1 := by
      have := hpr.eq_two_or_odd.resolve_left (by omega); omega
    set r := maxPrimeFac (p + 2)
    set M := (p + 2) / r
    rcases maxPrimeFac_prime_and_dvd (by omega : 2 ≤ p + 2) with ⟨hr_pr, hr_dvd⟩
    have hMr : M * r = p + 2 := by rw [mul_comm]; exact Nat.mul_div_cancel' hr_dvd
    have hr_ge_z : z ≤ r := by
      have hex : ∃ q ∈ (p + 2).primeFactorsList, z ≤ q := by
        by_contra hno
        push Not at hno
        have h0 : roughOmega z (p + 2) = 0 := by
          unfold roughOmega
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro q hq; simp [show ¬ (z ≤ q) from not_le.mpr (hno q hq)]
        rcases hω12 with h1 | h2 <;> omega
      rcases hex with ⟨q, hq_mem, hzq⟩
      exact hzq.trans (le_maxPrimeFac_of_prime_dvd (by omega)
        (Nat.prime_of_mem_primeFactorsList hq_mem)
        (Nat.dvd_of_mem_primeFactorsList hq_mem))
    have hr_odd : r % 2 = 1 := hr_pr.eq_two_or_odd.resolve_left (by omega)
    have hM_odd : M % 2 = 1 := by
      have hm := congrArg (· % 2) hMr
      rw [Nat.mul_mod, hr_odd, mul_one, Nat.mod_mod, hk_odd] at hm; exact hm
    have hneg := (oddHyperbolaRegimeII_mul_rough_prime hE₀ hM_odd hr_pr hr_odd hr_ge_z).2
    rw [hMr] at hneg
    dsimp
    rw [hneg, Int.cast_neg]

/-- Uniform short-cutoff upper bound `|(oddHyperbolaRegimeII z E₀ k : ℝ)| ≤ E₀` for all odd `k`. -/
theorem abs_oddHyperbolaRegimeII_le_E₀
    (z E₀ : ℕ) {k : ℕ} (hk_odd : k % 2 = 1) (hE₀ : 1 ≤ E₀) :
    |(oddHyperbolaRegimeII z E₀ k : ℝ)| ≤ (E₀ : ℝ) := by
  have hk_ne : k ≠ 0 := by omega
  by_cases hle : smoothPart z k ≤ E₀
  · rw [oddHyperbolaRegimeII_eq_zero_of_smoothPart_le hk_ne hle, Int.cast_zero, abs_zero]
    exact Nat.cast_nonneg E₀
  · rw [oddHyperbolaRegimeII_eq_neg_regimeI_of_smoothPart_gt hk_odd hE₀ (not_le.mp hle),
      Int.cast_neg, abs_neg]
    unfold hyperbolaRegimeI
    push_cast
    have hsub : (smoothSqfreeDivisors z k).filter (· ≤ E₀) ⊆ Finset.Icc 1 E₀ := by
      intro e he
      rcases Finset.mem_filter.mp he with ⟨he_sm, he_hi⟩
      have hek : e ∣ k := (Nat.mem_divisors.mp (Finset.mem_filter.mp he_sm).1).1
      exact Finset.mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hek (by omega), he_hi⟩
    calc
      |∑ e ∈ (smoothSqfreeDivisors z k).filter (· ≤ E₀), (liouvilleSign (k / e) : ℝ)|
          ≤ ∑ e ∈ (smoothSqfreeDivisors z k).filter (· ≤ E₀),
              |(liouvilleSign (k / e) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ (smoothSqfreeDivisors z k).filter (· ≤ E₀), (1 : ℝ) := by
          refine Finset.sum_le_sum fun e _ => ?_
          rw [abs_liouvilleSign_cast]
      _ = (((smoothSqfreeDivisors z k).filter (· ≤ E₀)).card : ℝ) := by simp
      _ ≤ ((Finset.Icc 1 E₀).card : ℝ) := Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ = (E₀ : ℝ) := by simp

/-- **Unconditional `O(E₀ (N + 2) / (z - 1))` Upper Bound on `crossingCollarR2DiagSum`**:
Every prime `p` in `crossingCollarR2DiagSum` has `r ^ 2 ∣ (p + 2)` for some `r ∈ [z, N + 2]`, so
telescoping `1 / r^2 ≤ 1 / (r - 1) - 1 / r` bounds `|crossingCollarR2DiagSum|` by
`E₀ * (N + 2) / (z - 1)`. -/
theorem abs_crossingCollarR2DiagSum_le
    {z E₀ D : ℕ} (hz : 2 ≤ z) (hE₀ : 1 ≤ E₀) (hD : 2 ≤ D) (N : ℕ) :
    |crossingCollarR2DiagSum z E₀ D N| ≤
      ((E₀ : ℝ) * ((N + 2 : ℕ) : ℝ)) / ((z - 1 : ℕ) : ℝ) := by
  classical
  unfold crossingCollarR2DiagSum
  let S_diag := (Finset.Ioc D N).filter
    (fun p => Nat.Prime p ∧ roughOmega z (p + 2) = 2 ∧ (maxPrimeFac (p + 2)) ^ 2 ∣ (p + 2))
  have hterm_le :
      |∑ p ∈ S_diag, (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ)| ≤
        (E₀ : ℝ) * (S_diag.card : ℝ) := by
    calc
      |∑ p ∈ S_diag, (oddHyperbolaRegimeII z E₀ (p + 2) : ℝ)|
          ≤ ∑ p ∈ S_diag, |(oddHyperbolaRegimeII z E₀ (p + 2) : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ S_diag, (E₀ : ℝ) := by
          refine Finset.sum_le_sum fun p hp => ?_
          rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hpr, _, _⟩
          have hp_gt2 : 2 < p := lt_of_le_of_lt hD (Finset.mem_Ioc.mp hp_ioc).1
          have hk_odd : (p + 2) % 2 = 1 := by
            have := hpr.eq_two_or_odd.resolve_left (by omega); omega
          exact abs_oddHyperbolaRegimeII_le_E₀ z E₀ hk_odd hE₀
      _ = (E₀ : ℝ) * (S_diag.card : ℝ) := by simp [mul_comm]
  have hsub_union :
      S_diag ⊆ (Finset.Icc z (N + 2)).biUnion
        (fun r => (Finset.Ioc D N).filter (fun p => r ^ 2 ∣ (p + 2))) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_ioc, _, hω2, hsq⟩
    have hp_le : p ≤ N := (Finset.mem_Ioc.mp hp_ioc).2
    have hr_ge_z : z ≤ maxPrimeFac (p + 2) := by
      have hex : ∃ q ∈ (p + 2).primeFactorsList, z ≤ q := by
        by_contra hno
        push Not at hno
        have h0 : roughOmega z (p + 2) = 0 := by
          unfold roughOmega
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro q hq; simp [show ¬ (z ≤ q) from not_le.mpr (hno q hq)]
        omega
      rcases hex with ⟨q, hq_mem, hzq⟩
      exact hzq.trans (le_maxPrimeFac_of_prime_dvd (by omega)
        (Nat.prime_of_mem_primeFactorsList hq_mem)
        (Nat.dvd_of_mem_primeFactorsList hq_mem))
    have hr_le : maxPrimeFac (p + 2) ≤ N + 2 := by
      have hdvd := (maxPrimeFac_prime_and_dvd (by omega : 2 ≤ p + 2)).2
      exact (Nat.le_of_dvd (by omega : 0 < p + 2) hdvd).trans (by omega)
    exact Finset.mem_biUnion.mpr
      ⟨maxPrimeFac (p + 2), Finset.mem_Icc.mpr ⟨hr_ge_z, hr_le⟩,
        Finset.mem_filter.mpr ⟨hp_ioc, hsq⟩⟩
  have hslice_card : ∀ r ∈ Finset.Icc z (N + 2),
      (((Finset.Ioc D N).filter (fun p => r ^ 2 ∣ (p + 2))).card : ℝ) ≤
        ((N + 2 : ℕ) : ℝ) / (r : ℝ) ^ 2 := by
    intro r hr
    have hr_ge2 : 2 ≤ r := hz.trans (Finset.mem_Icc.mp hr).1
    have hr2_pos : 0 < r ^ 2 := by positivity
    let f : ℕ → ℕ := fun p => (p + 2) / r ^ 2
    have himg : ((Finset.Ioc D N).filter (fun p => r ^ 2 ∣ (p + 2))).image f ⊆
        Finset.Icc 1 ((N + 2) / r ^ 2) := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hdvd⟩
      have hp_le : p ≤ N := (Finset.mem_Ioc.mp hp_ioc).2
      have hpos : 1 ≤ (p + 2) / r ^ 2 :=
        Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hr2_pos
      exact Finset.mem_Icc.mpr ⟨hpos, Nat.div_le_div_right (by omega)⟩
    have hinj : Set.InjOn f (((Finset.Ioc D N).filter (fun p => r ^ 2 ∣ (p + 2))) : Set ℕ) := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hd₁ : r ^ 2 ∣ (p₁ + 2) := (Finset.mem_filter.mp hp₁).2
      have hd₂ : r ^ 2 ∣ (p₂ + 2) := (Finset.mem_filter.mp hp₂).2
      have hm₁ := Nat.div_mul_cancel hd₁
      have hm₂ := Nat.div_mul_cancel hd₂
      dsimp [f] at heq
      rw [heq] at hm₁
      have : p₁ + 2 = p₂ + 2 := hm₁.symm.trans hm₂
      omega
    have hcard_nat : ((Finset.Ioc D N).filter (fun p => r ^ 2 ∣ (p + 2))).card ≤
        (N + 2) / r ^ 2 := by
      calc ((Finset.Ioc D N).filter (fun p => r ^ 2 ∣ (p + 2))).card
          = (((Finset.Ioc D N).filter (fun p => r ^ 2 ∣ (p + 2))).image f).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 ((N + 2) / r ^ 2)).card := Finset.card_le_card himg
        _ = (N + 2) / r ^ 2 := by simp
    have hr2_r_pos : (0 : ℝ) < (r : ℝ) ^ 2 := by positivity
    rw [le_div_iff₀ hr2_r_pos]
    have hmul_nat : ((N + 2) / r ^ 2) * r ^ 2 ≤ N + 2 := Nat.div_mul_le_self _ _
    have hmul_r : (((N + 2) / r ^ 2 : ℕ) : ℝ) * (r : ℝ) ^ 2 ≤ ((N + 2 : ℕ) : ℝ) := by
      exact_mod_cast hmul_nat
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard_nat) hr2_r_pos.le).trans hmul_r
  have htel :
      (∑ r ∈ Finset.Icc z (N + 2), (1 : ℝ) / (r : ℝ) ^ 2) ≤
        1 / ((z - 1 : ℕ) : ℝ) := by
    by_cases hle : z ≤ N + 2
    · set K := N + 2 - z + 1
      have hIcc_eq : Finset.Icc z (N + 2) =
          (Finset.range K).map ⟨(· + z), add_left_injective z⟩ := by
        ext r
        simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨h1, h2⟩; refine ⟨r - z, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [hIcc_eq, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      have hstep :
          (∑ j ∈ Finset.range K, (1 : ℝ) / (((j + z : ℕ) : ℝ) ^ 2)) ≤
            ∑ j ∈ Finset.range K,
              (1 / (((j + (z - 1) : ℕ) : ℝ)) - 1 / (((j + 1 + (z - 1) : ℕ) : ℝ))) := by
        refine Finset.sum_le_sum fun j _ => ?_
        have hjz : j + 1 + (z - 1) = j + z := by omega
        rw [hjz]
        set a : ℝ := ((j + (z - 1) : ℕ) : ℝ)
        set b : ℝ := ((j + z : ℕ) : ℝ)
        have ha_pos : 0 < a := Nat.cast_pos.mpr (by omega)
        have hb_pos : 0 < b := Nat.cast_pos.mpr (by omega)
        have hba : b - a = 1 := by
          dsimp [a, b]
          have : (j + z : ℕ) = (j + (z - 1)) + 1 := by omega
          rw [this]; push_cast; ring
        have hab_le : a * b ≤ b ^ 2 := by nlinarith
        have hdiff : 1 / a - 1 / b = 1 / (a * b) := by
          field_simp [ha_pos.ne', hb_pos.ne']; linarith
        rw [hdiff]
        exact one_div_le_one_div_of_le (mul_pos ha_pos hb_pos) hab_le
      have hsub_tel := Finset.sum_range_sub' (fun j => (1 : ℝ) / (((j + (z - 1) : ℕ) : ℝ))) K
      rw [hsub_tel] at hstep
      have hnonneg : (0 : ℝ) ≤ 1 / (((K + (z - 1) : ℕ) : ℝ)) := by positivity
      simp only [zero_add] at hstep
      linarith
    · have hempty : Finset.Icc z (N + 2) = ∅ := Finset.Icc_eq_empty hle
      rw [hempty, Finset.sum_empty]
      positivity
  have hcard_le : (S_diag.card : ℝ) ≤ ((N + 2 : ℕ) : ℝ) / ((z - 1 : ℕ) : ℝ) := by
    have hc1 : S_diag.card ≤
        ∑ r ∈ Finset.Icc z (N + 2),
          ((Finset.Ioc D N).filter (fun p => r ^ 2 ∣ (p + 2))).card :=
      (Finset.card_le_card hsub_union).trans (Finset.card_biUnion_le)
    calc
      (S_diag.card : ℝ)
          ≤ ∑ r ∈ Finset.Icc z (N + 2),
              (((Finset.Ioc D N).filter (fun p => r ^ 2 ∣ (p + 2))).card : ℝ) := by
            exact_mod_cast hc1
      _ ≤ ∑ r ∈ Finset.Icc z (N + 2), ((N + 2 : ℕ) : ℝ) / (r : ℝ) ^ 2 :=
          Finset.sum_le_sum hslice_card
      _ = ((N + 2 : ℕ) : ℝ) * ∑ r ∈ Finset.Icc z (N + 2), (1 : ℝ) / (r : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ((N + 2 : ℕ) : ℝ) * (1 / ((z - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left htel (Nat.cast_nonneg _)
      _ = ((N + 2 : ℕ) : ℝ) / ((z - 1 : ℕ) : ℝ) := mul_one_div _ _
  calc
    |crossingCollarR2DiagSum z E₀ D N|
        ≤ (E₀ : ℝ) * (S_diag.card : ℝ) := hterm_le
    _ ≤ (E₀ : ℝ) * (((N + 2 : ℕ) : ℝ) / ((z - 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hcard_le (Nat.cast_nonneg _)
    _ = ((E₀ : ℝ) * ((N + 2 : ℕ) : ℝ)) / ((z - 1 : ℕ) : ℝ) := (mul_div_assoc _ _ _).symm

/-- **Unconditional `o(W)` Discharge of `crossingCollarR2DiagSum` at `(θ_E, β) = (10/100, 27/100)`**:
Because `E₀ * (N + 2) / (z - 1) = O(N^{83/100})`, `|crossingCollarR2DiagSum|` is eventually strictly
less than `ε₀ * twinSieveScale C₂ N` for every `C₂ > 0` and `ε₀ > 0`. -/
theorem eventually_abs_crossingCollarR2DiagSum_lt_twinSieveScale
    {C₂ ε₀ : ℝ} (hC₂ : 0 < C₂) (hε₀ : 0 < ε₀) :
    ∀ᶠ N : ℕ in Filter.atTop,
      |crossingCollarR2DiagSum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N| <
        ε₀ * twinSieveScale C₂ N := by
  have hr27 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hr09 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (9 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 9 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 4,
    hr27.eventually_ge_atTop 4,
    hr09.eventually_gt_atTop (5000 / (2 * ε₀ * C₂))]
    with N hN4 hz4 hgap
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (10 / 100) N
  have hz2 : 2 ≤ z := by have : 4 ≤ z := Nat.le_floor hz4; omega
  have hE1 : 1 ≤ E₀ := one_le_R_scale (10 / 100) N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_pos : (0 : ℝ) < Real.log (N : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hdiag_le := abs_crossingCollarR2DiagSum_le hz2 hE1 hz2 N
  have hz1_lo : (1 / 4 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ ((z - 1 : ℕ) : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((N : ℝ) ^ (27 / 100 : ℝ))
    have hz1_cast : ((z - 1 : ℕ) : ℝ) = (z : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ z), Nat.cast_one]
    rw [hz1_cast]; dsimp [z] at hlt ⊢; linarith
  have hz1_pos : (0 : ℝ) < ((z - 1 : ℕ) : ℝ) := lt_of_lt_of_le (by positivity) hz1_lo
  have hE_hi : (E₀ : ℝ) ≤ (N : ℝ) ^ (10 / 100 : ℝ) :=
    R_scale_cast_le_rpow (by norm_num) (by omega)
  have hN2_hi : ((N + 2 : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
    have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
    push_cast; linarith
  have hquot_hi :
      ((E₀ : ℝ) * ((N + 2 : ℕ) : ℝ)) / ((z - 1 : ℕ) : ℝ) ≤
        8 * (N : ℝ) ^ (83 / 100 : ℝ) := by
    rw [div_le_iff₀ hz1_pos]
    calc
      (E₀ : ℝ) * ((N + 2 : ℕ) : ℝ)
          ≤ (N : ℝ) ^ (10 / 100 : ℝ) * (2 * (N : ℝ)) :=
            mul_le_mul hE_hi hN2_hi (Nat.cast_nonneg _) (by positivity)
      _ = 8 * (N : ℝ) ^ (83 / 100 : ℝ) * ((1 / 4 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) := by
          have hr : (N : ℝ) ^ (83 / 100 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) =
              (N : ℝ) ^ (10 / 100 : ℝ) * (N : ℝ) := by
            nth_rw 4 [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
            congr 1; norm_num
          linear_combination 2 * hr.symm
      _ ≤ 8 * (N : ℝ) ^ (83 / 100 : ℝ) * ((z - 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hz1_lo (by positivity)
  have hlog_sq : (Real.log (N : ℝ)) ^ 2 ≤ 625 * (N : ℝ) ^ (8 / 100 : ℝ) := by
    have hexp := Real.add_one_le_exp ((4 / 100 : ℝ) * Real.log (N : ℝ))
    rw [mul_comm, ← Real.rpow_def_of_pos hN_pos] at hexp
    have hlog1 : Real.log (N : ℝ) ≤ 25 * (N : ℝ) ^ (4 / 100 : ℝ) := by linarith
    calc
      (Real.log (N : ℝ)) ^ 2 ≤ (25 * (N : ℝ) ^ (4 / 100 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hlog_pos.le hlog1 2
      _ = 625 * ((N : ℝ) ^ (4 / 100 : ℝ)) ^ 2 := by ring
      _ = 625 * (N : ℝ) ^ (8 / 100 : ℝ) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ (4 / 100 : ℝ)) 2, ← Real.rpow_mul hN_pos.le]
        congr 2; norm_num
  have hlt_W : 8 * (N : ℝ) ^ (83 / 100 : ℝ) < ε₀ * twinSieveScale C₂ N := by
    unfold twinSieveScale
    rw [mul_div_assoc', lt_div_iff₀ (sq_pos_of_pos hlog_pos)]
    have h1 : 8 * (N : ℝ) ^ (83 / 100 : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤
        5000 * (N : ℝ) ^ (91 / 100 : ℝ) := by
      calc
        8 * (N : ℝ) ^ (83 / 100 : ℝ) * (Real.log (N : ℝ)) ^ 2
            ≤ 8 * (N : ℝ) ^ (83 / 100 : ℝ) * (625 * (N : ℝ) ^ (8 / 100 : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_sq (by positivity)
        _ = 5000 * ((N : ℝ) ^ (83 / 100 : ℝ) * (N : ℝ) ^ (8 / 100 : ℝ)) := by ring
        _ = 5000 * (N : ℝ) ^ (91 / 100 : ℝ) := by
            rw [← Real.rpow_add hN_pos]; congr 2; norm_num
    have h2 : 5000 * (N : ℝ) ^ (91 / 100 : ℝ) < ε₀ * (2 * C₂ * (N : ℝ)) := by
      have hmul : (5000 / (2 * ε₀ * C₂)) * (2 * ε₀ * C₂) <
          (N : ℝ) ^ (9 / 100 : ℝ) * (2 * ε₀ * C₂) :=
        mul_lt_mul_of_pos_right hgap (by positivity)
      rw [div_mul_cancel₀ _ (by positivity : 2 * ε₀ * C₂ ≠ 0)] at hmul
      have h3 := mul_lt_mul_of_pos_right hmul
        (Real.rpow_pos_of_pos hN_pos (91 / 100 : ℝ))
      have hr : (N : ℝ) ^ (9 / 100 : ℝ) * (2 * ε₀ * C₂) * (N : ℝ) ^ (91 / 100 : ℝ) =
          ε₀ * (2 * C₂ * (N : ℝ)) := by
        have hadd : (N : ℝ) ^ (9 / 100 : ℝ) * (N : ℝ) ^ (91 / 100 : ℝ) = (N : ℝ) := by
          rw [← Real.rpow_add hN_pos]
          have : (9 / 100 : ℝ) + (91 / 100 : ℝ) = 1 := by norm_num
          rw [this, Real.rpow_one]
        linear_combination (2 * ε₀ * C₂) * hadd
      rwa [hr] at h3
    exact lt_of_le_of_lt h1 h2
  exact lt_of_le_of_lt (hdiag_le.trans hquot_hi) hlt_W

/-- **Exact Duality-Free 1-Variable Smooth Identity (`hyperbolaRegimeI + oddHyperbolaRegimeII = δ₁`)**:
For **every** odd `< z`-smooth integer `S ≥ 1` (squarefree or non-squarefree),
`hyperbolaRegimeI z E₀ S + oddHyperbolaRegimeII z E₀ S = if S = 1 then 1 else 0`. -/
theorem hyperbolaRegimeI_add_oddRegimeII_of_odd_smooth
    (z E₀ : ℕ) {S : ℕ} (hodd : S % 2 = 1)
    (hall : ∀ p : ℕ, Nat.Prime p → p ∣ S → p < z) :
    (hyperbolaRegimeI z E₀ S : ℝ) + (oddHyperbolaRegimeII z E₀ S : ℝ) =
      if S = 1 then 1 else 0 := by
  have hS1 : 1 ≤ S := by omega
  have h1 := rough_liouvilleSign_eq_hyperbolaRegimeI_add_regimeII z E₀ hS1
  have h2 := (oddSieveWeight_smoothShortOddModuli_eq_hyperbolaRegimeI_of_odd z E₀ hS1 hodd).2
  rw [← h2] at h1
  by_cases hS_eq : S = 1
  · subst hS_eq
    have hr1 : IsRough z 1 := fun p hp hd => absurd hd hp.not_dvd_one
    simp only [hr1, ↓reduceIte, liouvilleSign, bigOmega, Nat.primeFactorsList_one,
      List.length_nil, pow_zero] at h1
    simp only [↓reduceIte]
    exact_mod_cast h1.symm
  · have hnr : ¬ IsRough z S := by
      intro hr
      have hpr : Nat.Prime S.minFac := Nat.minFac_prime hS_eq
      have hdvd : S.minFac ∣ S := Nat.minFac_dvd S
      exact not_le_of_gt (hall S.minFac hpr hdvd) (hr S.minFac hpr hdvd)
    simp only [hnr, ↓reduceIte] at h1
    simp only [hS_eq, ↓reduceIte]
    exact_mod_cast h1.symm

/-! ### Part 2: Exact 1-Step Buchstab Prime-Collar Identity & Split-Well-Factorable Corollaries -/

/-- Primes `p ∈ (D, N]` whose twin shift `p + 2` has smallest prime factor `p₁`. -/
noncomputable def siftedTwinPrimeCollarSlice (p₁ D N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ (p + 2).minFac = p₁)

/-- **Exact 1-Step Buchstab Prime-Collar Identity on `siftedTwinCandidates`** (underlying Pascadi
`arXiv:2505.00653`, Theorem 5.4's factorized-modulus `p₁ * c` decomposition of `E_disc`):
For `2 ≤ z₀ ≤ z` and any `D, N : ℕ`,
`(siftedTwinCandidates z D N).card + ∑_{p₁ ∈ [z₀, z) prime} (siftedTwinPrimeCollarSlice p₁ D N).card
  = (siftedTwinCandidates z₀ D N).card`. -/
theorem siftedTwinCandidates_card_eq_base_sub_collar
    {z₀ z : ℕ} (hz₀ : 2 ≤ z₀) (hzz : z₀ ≤ z) (D N : ℕ) :
    (siftedTwinCandidates z D N).card +
        ∑ p₁ ∈ (Finset.Ico z₀ z).filter Nat.Prime,
          (siftedTwinPrimeCollarSlice p₁ D N).card =
      (siftedTwinCandidates z₀ D N).card := by
  classical
  let base := siftedTwinCandidates z₀ D N
  have hpart := Finset.card_filter_add_card_filter_not (s := base)
    (p := fun p => IsRough z (p + 2))
  have hleft : base.filter (fun p => IsRough z (p + 2)) = siftedTwinCandidates z D N := by
    ext p
    simp only [base, siftedTwinCandidates, Finset.mem_filter]
    constructor
    · rintro ⟨⟨hp_ioc, hpr, _⟩, hrz⟩
      exact ⟨hp_ioc, hpr, hrz⟩
    · rintro ⟨hp_ioc, hpr, hrz⟩
      exact ⟨⟨hp_ioc, hpr, fun q hq hqd => hzz.trans (hrz q hq hqd)⟩, hrz⟩
  have hdisj : Set.PairwiseDisjoint (((Finset.Ico z₀ z).filter Nat.Prime) : Set ℕ)
      (fun p₁ => siftedTwinPrimeCollarSlice p₁ D N) := by
    intro p₁ _ p₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have h1 : (p + 2).minFac = p₁ := (Finset.mem_filter.mp hp₁).2.2
    have h2 : (p + 2).minFac = p₂ := (Finset.mem_filter.mp hp₂).2.2
    exact hne (h1.symm.trans h2)
  have hright : base.filter (fun p => ¬ IsRough z (p + 2)) =
      ((Finset.Ico z₀ z).filter Nat.Prime).biUnion
        (fun p₁ => siftedTwinPrimeCollarSlice p₁ D N) := by
    ext p
    simp only [base, siftedTwinCandidates, siftedTwinPrimeCollarSlice,
      Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hp_ioc, hpr, hrz₀⟩, hnrz⟩
      have hne1 : p + 2 ≠ 1 := by omega
      have hmf_pr : Nat.Prime (p + 2).minFac := Nat.minFac_prime hne1
      have hmf_dvd : (p + 2).minFac ∣ (p + 2) := Nat.minFac_dvd (p + 2)
      have hz₀_le : z₀ ≤ (p + 2).minFac := hrz₀ (p + 2).minFac hmf_pr hmf_dvd
      have hlt_z : (p + 2).minFac < z := by
        by_contra hge
        have hge' : z ≤ (p + 2).minFac := not_lt.mp hge
        apply hnrz
        intro q hq hqd
        exact hge'.trans (Nat.minFac_le_of_dvd hq.two_le hqd)
      exact ⟨(p + 2).minFac, ⟨⟨hz₀_le, hlt_z⟩, hmf_pr⟩, hp_ioc, hpr, rfl⟩
    · rintro ⟨p₁, ⟨⟨hz₀_le, hlt_z⟩, hp₁_pr⟩, hp_ioc, hpr, hmf_eq⟩
      have hrz₀ : IsRough z₀ (p + 2) := by
        intro q hq hqd
        have : p₁ ≤ q := hmf_eq ▸ Nat.minFac_le_of_dvd hq.two_le hqd
        exact hz₀_le.trans this
      have hnrz : ¬ IsRough z (p + 2) := by
        intro hrz
        have hdvd : p₁ ∣ (p + 2) := hmf_eq ▸ Nat.minFac_dvd (p + 2)
        exact not_le_of_gt hlt_z (hrz p₁ hp₁_pr hdvd)
      exact ⟨⟨hp_ioc, hpr, hrz₀⟩, hnrz⟩
  have _ := hz₀
  rw [← hpart, hleft, hright, Finset.card_biUnion hdisj]

/-- **Split-Well-Factorable Half-Exponent `(1 + log N)^{-23/2}` Two-Point Corollary**:
Connects the `(1 + log N)^{-23/2}` 2-point constant-shift progression sufficient condition directly
to `twinPrimeConjecture_of_splitWellFactorable_twoPointMeanSquare_and_roughPartSlices`, using
`IsOddSplitWellFactorable J` (exact Maynard II Section 9 quantifier order) and box-adaptive
`IsOddBoundedConvolution` bounds `E_box_conv N b`. -/
theorem twinPrimeConjecture_of_splitWellFactorable_expHalf23_twoPoint_and_roughPartSlices
    {C₂ C_BV C_pt θ_switch ε : ℝ} (J : ℕ)
    (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hθ_hi : θ_switch ≤ 545 / 1000)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 1000)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv_liouville : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ^ 3 ≤ X), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (η₂ : ℕ → ℝ)
    (hη_nn : ∀ᶠ N : ℕ in Filter.atTop, 0 ≤ η₂ N)
    (hη_hi : ∀ᶠ N : ℕ in Filter.atTop,
      η₂ N ≤ C_pt / (1 + Real.log (N : ℝ)) ^ (23 / 2 : ℝ))
    (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ)
    (E_disc E_switch_main : ℕ → ℝ) (E_box_conv : ℕ → ℕ → ℝ)
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddSplitWellFactorable J (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            triprimeShortPrimeMainTerm ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch_main N ∧
      (∀ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
        ∀ α β : ℕ → ℝ,
          IsOddBoundedConvolution
            (topBandMaynardSplitQ₁ ε N b)
            (topBandMaynardSplitQ₂ θ_switch ε N b) α β →
          |∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
            (∑ mn ∈ d.divisorsAntidiagonal, α mn.1 * β mn.2) *
              triprimeShortPrimeDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d| ≤
            E_box_conv N b) ∧
      (∀ b ∈ subBVLongInnerFineBoxes N,
        ∀ e ∈ smoothShortOddModuli ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N),
        ∀ h ∈ Finset.Icc 1 ((concreteU₂ N b - concreteU₁ N b) / e),
        ∀ x ∈ (Finset.Ioc (concreteU₁ N b) (concreteU₂ N b - h * e)).filter
            (fun x => Nat.Coprime x e),
          |∑ m ∈ dividedOutLinearizedProg e x h (concreteV₁ N b) (concreteV₂ N b),
            (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)| ≤
            η₂ N * (((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) / (e : ℝ))) ∧
      (crossingCollarRoughPartSlice 0 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 1 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 2 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 3 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * (E_switch_main N +
          (J : ℝ) * ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N, E_box_conv N b)) ≤
        (1 / 500 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  have hev_sq := eventually_weightedTwoPointSq_bound_of_expHalf23 (C_pt := C_pt) η₂ hη_nn hη_hi
  refine twinPrimeConjecture_of_splitWellFactorable_twoPointMeanSquare_and_roughPartSlices
    (C_ms := 2 * C_pt ^ 2) J hC₂ hCBV (by positivity) hθ hθ_hi hε_pos hε_hi
    M_BV hM_nn hM_ap hbv_liouville D_switch lamPlus E_disc E_switch_main E_box_conv ?_
  refine (hfreq.and_eventually hev_sq).mono ?_
  rintro N ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, hpt, h10⟩, hsq_hi⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, h10⟩
  exact (weightedLongInnerTwoPointSqSum_le_of_pointwise_twoPoint
    (one_le_R_scale (10 / 100) N) hpt).trans hsq_hi

/-- **Split-Well-Factorable Random-Walk Two-Point Corollary**:
Connects the polylogarithmically-relaxed square-root cancellation condition directly to
`twinPrimeConjecture_of_splitWellFactorable_twoPointMeanSquare_and_roughPartSlices` with
`IsOddSplitWellFactorable J` and box-adaptive `IsOddBoundedConvolution` bounds `E_box_conv N b`. -/
theorem twinPrimeConjecture_of_splitWellFactorable_randomWalk_twoPoint_and_roughPartSlices
    {C₂ C_BV C_rw θ_switch ε : ℝ} (J B : ℕ)
    (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV) (hCrw : 0 ≤ C_rw)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hθ_hi : θ_switch ≤ 545 / 1000)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 1000)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv_liouville : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ^ 3 ≤ X), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ)
    (E_disc E_switch_main : ℕ → ℝ) (E_box_conv : ℕ → ℕ → ℝ)
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddSplitWellFactorable J (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            triprimeShortPrimeMainTerm ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch_main N ∧
      (∀ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
        ∀ α β : ℕ → ℝ,
          IsOddBoundedConvolution
            (topBandMaynardSplitQ₁ ε N b)
            (topBandMaynardSplitQ₂ θ_switch ε N b) α β →
          |∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
            (∑ mn ∈ d.divisorsAntidiagonal, α mn.1 * β mn.2) *
              triprimeShortPrimeDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d| ≤
            E_box_conv N b) ∧
      (∀ b ∈ subBVLongInnerFineBoxes N,
        ∀ e ∈ smoothShortOddModuli ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N),
        ∀ h ∈ Finset.Icc 1 ((concreteU₂ N b - concreteU₁ N b) / e),
        ∀ x ∈ (Finset.Ioc (concreteU₁ N b) (concreteU₂ N b - h * e)).filter
            (fun x => Nat.Coprime x e),
          (∑ m ∈ dividedOutLinearizedProg e x h (concreteV₁ N b) (concreteV₂ N b),
            (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)) ^ 2 ≤
            (C_rw * (1 + Real.log (N : ℝ)) ^ B) *
              (((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) / (e : ℝ))) ∧
      (crossingCollarRoughPartSlice 0 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 1 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 2 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 3 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * (E_switch_main N +
          (J : ℝ) * ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N, E_box_conv N b)) ≤
        (1 / 500 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  have hev_sc := (Filter.eventually_ge_atTop 1).and
    (eventually_subBV_randomWalk_scale_le_rpow61 hCrw B)
  refine twinPrimeConjecture_of_splitWellFactorable_twoPointMeanSquare_and_roughPartSlices
    (C_ms := 1) J hC₂ hCBV zero_le_one hθ hθ_hi hε_pos hε_hi
    M_BV hM_nn hM_ap hbv_liouville D_switch lamPlus E_disc E_switch_main E_box_conv ?_
  refine (hfreq.and_eventually hev_sc).mono ?_
  rintro N ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, hrwN, h10⟩, hN1, hsc1, hsc2⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_, h10⟩
  have hL_nn : (0 : ℝ) ≤ 1 + Real.log (N : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hN1))
  have hR_nn : 0 ≤ C_rw * (1 + Real.log (N : ℝ)) ^ B := mul_nonneg hCrw (pow_nonneg hL_nn B)
  exact ((weightedLongInnerTwoPointSqSum_le_of_randomWalk hR_nn hrwN).2.trans hsc1).trans hsc2


/-! ### Part 3: Duality-Free 1-Variable Smooth Model Collapse, Polynomial `N^{199/200}` Random-Walk Type-II Bound, and Literature Sieve Bridges -/

/-- **Exact Duality-Free 1-Variable Model Collapse (`∑_{S > E₀} ρ_II(S) F(S) = F(1) - ∑_{e ≤ E₀} ∑_t λ(t) F(e t)`)**:
For any `1 ≤ E₀`, `1 ≤ M_max`, and any twin-prime-free 1-variable model `F : ℕ → ℝ` (for instance
weighting 1-variable `z`-rough prime/semiprime/triprime counts by singular-series factors without
referencing `|twinPrimesInWindow D N|`), the Regime-II smooth-weight sum collapses algebraically to
`F 1` minus a short-modulus (`e ≤ E₀`) `< z`-smooth Liouville sum. -/
theorem regimeIIModelSum_eq_at_one_sub_shortSmoothLiouville
    (z : ℕ) {E₀ M_max : ℕ} (hE₀ : 1 ≤ E₀) (hM : 1 ≤ M_max) (F : ℕ → ℝ) :
    (∑ S ∈ (Finset.Ioc E₀ M_max).filter
        (fun S => S % 2 = 1 ∧ ∀ p : ℕ, Nat.Prime p → p ∣ S → p < z),
      (oddHyperbolaRegimeII z E₀ S : ℝ) * F S) =
    F 1 -
      ∑ e ∈ smoothShortOddModuli z E₀,
        ∑ t ∈ (Finset.Icc 1 (M_max / e)).filter
            (fun t => t % 2 = 1 ∧ ∀ p : ℕ, Nat.Prime p → p ∣ t → p < z),
          (liouvilleSign t : ℝ) * F (e * t) := by
  let S_all := (Finset.Icc 1 M_max).filter
    (fun S => S % 2 = 1 ∧ ∀ p : ℕ, Nat.Prime p → p ∣ S → p < z)
  let T_set (e : ℕ) := (Finset.Icc 1 (M_max / e)).filter
    (fun t => t % 2 = 1 ∧ ∀ p : ℕ, Nat.Prime p → p ∣ t → p < z)
  have hS_ext :
      (∑ S ∈ (Finset.Ioc E₀ M_max).filter
          (fun S => S % 2 = 1 ∧ ∀ p : ℕ, Nat.Prime p → p ∣ S → p < z),
        (oddHyperbolaRegimeII z E₀ S : ℝ) * F S) =
      ∑ S ∈ S_all, (oddHyperbolaRegimeII z E₀ S : ℝ) * F S := by
    refine Finset.sum_subset (fun S hS => ?_) (fun S hS hnot => ?_)
    · rcases Finset.mem_filter.mp hS with ⟨hS_ioc, hodd, hall⟩
      rcases Finset.mem_Ioc.mp hS_ioc with ⟨hE_lt, hS_hi⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hS_hi⟩, hodd, hall⟩
    · rcases Finset.mem_filter.mp hS with ⟨hS_icc, hodd, hall⟩
      rcases Finset.mem_Icc.mp hS_icc with ⟨hS1, hS_hi⟩
      have hS_le : S ≤ E₀ := by
        by_contra hgt
        exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨not_le.mp hgt, hS_hi⟩, hodd, hall⟩)
      have hsm_le : smoothPart z S ≤ E₀ := by
        rw [smoothPart_eq_self_of_lt_z (by omega) hall]
        exact hS_le
      rw [oddHyperbolaRegimeII_eq_zero_of_smoothPart_le (by omega) hsm_le, Int.cast_zero, zero_mul]
  rw [hS_ext]
  have hpt : ∀ S ∈ S_all,
      (oddHyperbolaRegimeII z E₀ S : ℝ) * F S =
        (if S = 1 then (1 : ℝ) else 0) * F S - (hyperbolaRegimeI z E₀ S : ℝ) * F S := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨_, hodd, hall⟩
    have hid := hyperbolaRegimeI_add_oddRegimeII_of_odd_smooth z E₀ hodd hall
    have hreg : (oddHyperbolaRegimeII z E₀ S : ℝ) =
        (if S = 1 then (1 : ℝ) else 0) - (hyperbolaRegimeI z E₀ S : ℝ) := by
      linarith only [hid]
    rw [hreg, sub_mul]
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib]
  have h1_mem : 1 ∈ S_all :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hM⟩, rfl,
      fun p hp hd => absurd hd hp.not_dvd_one⟩
  have hdelta : (∑ S ∈ S_all, (if S = 1 then (1 : ℝ) else 0) * F S) = F 1 := by
    have hrw : ∀ S ∈ S_all, (if S = 1 then (1 : ℝ) else 0) * F S =
        if S = 1 then F 1 else 0 := by
      intro S _; by_cases h1 : S = 1 <;> simp [h1]
    rw [Finset.sum_congr rfl hrw, Finset.sum_ite_eq' S_all 1 (fun _ => F 1)]
    simp [h1_mem]
  rw [hdelta]
  congr 1
  -- Match `∑ S ∈ S_all, hyperbolaRegimeI z E₀ S * F S` with the short-modulus double sum:
  have hlhs_sig :
      (∑ S ∈ S_all, (hyperbolaRegimeI z E₀ S : ℝ) * F S) =
        ∑ se ∈ S_all.sigma (fun S => (smoothSqfreeDivisors z S).filter (· ≤ E₀)),
          (liouvilleSign (se.1 / se.2) : ℝ) * F se.1 := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun S _ => ?_
    unfold hyperbolaRegimeI
    push_cast
    rw [Finset.sum_mul]
  have hrhs_sig :
      (∑ e ∈ smoothShortOddModuli z E₀, ∑ t ∈ T_set e, (liouvilleSign t : ℝ) * F (e * t)) =
        ∑ et ∈ (smoothShortOddModuli z E₀).sigma T_set,
          (liouvilleSign et.2 : ℝ) * F (et.1 * et.2) := by
    rw [Finset.sum_sigma]
  rw [hlhs_sig, hrhs_sig]
  refine Finset.sum_bij (fun se _ => ⟨se.2, se.1 / se.2⟩) ?hmem ?hinj ?hsurj ?hval
  · rintro ⟨S, e⟩ hse
    rcases Finset.mem_sigma.mp hse with ⟨hS, he⟩
    dsimp only at hS he ⊢
    rcases Finset.mem_filter.mp hS with ⟨hS_icc, hS_odd, hS_lt⟩
    rcases Finset.mem_Icc.mp hS_icc with ⟨hS1, hS_hi⟩
    rcases Finset.mem_filter.mp he with ⟨he_sm, he_hi⟩
    unfold smoothSqfreeDivisors at he_sm
    rcases Finset.mem_filter.mp he_sm with ⟨he_div, he_sq, he_lt⟩
    have heS : e ∣ S := (Nat.mem_divisors.mp he_div).1
    have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos heS hS1
    have hmul : e * (S / e) = S := Nat.mul_div_cancel' heS
    have he_odd : e % 2 = 1 := by
      have hm := congrArg (· % 2) hmul
      rw [Nat.mul_mod, hS_odd] at hm
      rcases Nat.mod_two_eq_zero_or_one e with h0 | h1
      · rw [h0, zero_mul, Nat.zero_mod] at hm; omega
      · exact h1
    have ht_pos : 1 ≤ S / e := by
      rcases Nat.eq_zero_or_pos (S / e) with h0 | hp
      · rw [h0, mul_zero] at hmul; omega
      · exact hp
    have ht_hi : S / e ≤ M_max / e := Nat.div_le_div_right hS_hi
    have ht_odd : (S / e) % 2 = 1 := by
      have hm := congrArg (· % 2) hmul
      rw [Nat.mul_mod, he_odd, one_mul, Nat.mod_mod, hS_odd] at hm; exact hm
    have ht_lt : ∀ p : ℕ, Nat.Prime p → p ∣ (S / e) → p < z := fun p hp hpt =>
      hS_lt p hp (hmul ▸ dvd_mul_of_dvd_right hpt e)
    have he_mem : e ∈ smoothShortOddModuli z E₀ := by
      unfold smoothShortOddModuli
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨he_pos, he_hi⟩, he_odd, he_sq, he_lt⟩
    exact Finset.mem_sigma.mpr
      ⟨he_mem, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht_pos, ht_hi⟩, ht_odd, ht_lt⟩⟩
  · rintro ⟨S₁, e₁⟩ h₁ ⟨S₂, e₂⟩ h₂ heq
    rcases Sigma.mk.inj_iff.mp heq with ⟨he_eq, ht_eq⟩
    dsimp only at he_eq
    subst he_eq
    have ht_eq' : S₁ / e₁ = S₂ / e₁ := eq_of_heq ht_eq
    have hd₁ : e₁ ∣ S₁ :=
      (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_sigma.mp h₁).2).1).1).1
    have hd₂ : e₁ ∣ S₂ :=
      (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_sigma.mp h₂).2).1).1).1
    have hS_eq : S₁ = S₂ := by
      calc S₁ = e₁ * (S₁ / e₁) := (Nat.mul_div_cancel' hd₁).symm
        _ = e₁ * (S₂ / e₁) := by rw [ht_eq']
        _ = S₂ := Nat.mul_div_cancel' hd₂
    subst hS_eq; rfl
  · rintro ⟨e, t⟩ het
    rcases Finset.mem_sigma.mp het with ⟨he_mem, ht_mem⟩
    dsimp only at he_mem ht_mem ⊢
    unfold smoothShortOddModuli at he_mem
    rcases Finset.mem_filter.mp he_mem with ⟨he_icc, he_odd, he_sq, he_lt⟩
    rcases Finset.mem_Icc.mp he_icc with ⟨he1, he_hi⟩
    rcases Finset.mem_filter.mp ht_mem with ⟨ht_icc, ht_odd, ht_lt⟩
    rcases Finset.mem_Icc.mp ht_icc with ⟨ht1, ht_hi⟩
    have hS1 : 1 ≤ e * t := Nat.mul_pos he1 ht1
    have hS_hi : e * t ≤ M_max := by
      calc e * t ≤ e * (M_max / e) := Nat.mul_le_mul_left e ht_hi
        _ ≤ M_max := Nat.mul_div_le M_max e
    have hS_odd : (e * t) % 2 = 1 := by rw [Nat.mul_mod, he_odd, ht_odd]
    have hS_lt : ∀ p : ℕ, Nat.Prime p → p ∣ e * t → p < z := by
      intro p hp hp_dvd
      rcases hp.dvd_mul.mp hp_dvd with hpe | hpt
      · exact he_lt p hp hpe
      · exact ht_lt p hp hpt
    have hS_mem : e * t ∈ S_all :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hS1, hS_hi⟩, hS_odd, hS_lt⟩
    have he_sm : e ∈ (smoothSqfreeDivisors z (e * t)).filter (· ≤ E₀) := by
      unfold smoothSqfreeDivisors
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right e t, by omega⟩, he_sq, he_lt⟩, he_hi⟩
    have hdiv : (e * t) / e = t := Nat.mul_div_right t he1
    have _ := hE₀
    refine ⟨⟨e * t, e⟩, Finset.mem_sigma.mpr ⟨hS_mem, he_sm⟩, ?_⟩
    exact Sigma.ext rfl (heq_of_eq hdiv)
  · rintro ⟨S, e⟩ hse
    have hd : e ∣ S :=
      (Nat.mem_divisors.mp (Finset.mem_filter.mp (Finset.mem_filter.mp
        (Finset.mem_sigma.mp hse).2).1).1).1
    dsimp only
    rw [Nat.mul_div_cancel' hd]

/-- **Maynard II Proposition 8.2 (`arXiv:2006.07088`, p. 19) Local-Scale Box Polylogarithmic Error**:
Bounds a single `IsOddBoundedConvolution` discrepancy on box `b` at its local product scale
`x_b = triQ₂ N b * triL₂ N b` by `C_M2 * x_b / (1 + log x_b)^A`. -/
noncomputable def maynardIIBoxPolylogBound (C_M2 : ℝ) (A : ℕ) (N b : ℕ) : ℝ :=
  C_M2 * (((triQ₂ N b * triL₂ N b : ℕ) : ℝ) /
    (1 + Real.log (((triQ₂ N b * triL₂ N b : ℕ) : ℝ))) ^ A)

/-- **Unconditional `o(W)` Aggregation of Maynard II Proposition 8.2 Per-Box Bounds Across
`triprimeTopBandBoxes` (`41 ≤ A`)**:
Because `(triprimeTopBandBoxes).card ≤ O((log N)^38)` and every top-band box satisfies
`N^{99/100} < x_b ≤ N + 2`, any polylogarithmic exponent `A ≥ 41` drives
`(J : ℝ) * ∑_{b ∈ triprimeTopBandBoxes} maynardIIBoxPolylogBound C_M2 A N b` strictly below
`ε₀ * twinSieveScale C₂ N` eventually for all `N`. -/
theorem eventually_sum_triprimeTopBandBoxes_maynardIIPolylog_lt_twinSieveScale
    {C₂ C_M2 ε₀ : ℝ} (J : ℕ) {A : ℕ} (hA : 41 ≤ A)
    (hC₂ : 0 < C₂) (hCM2 : 0 ≤ C_M2) (hε₀ : 0 < ε₀) :
    ∀ᶠ N : ℕ in Filter.atTop,
      (J : ℝ) *
        (∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
            ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
          maynardIIBoxPolylogBound C_M2 A N b) <
        ε₀ * twinSieveScale C₂ N := by
  have hev_top := eventually_triprimeTopBandBoxes_localScale_maynardII_doubleFactorable
    (θ_switch := 54 / 100) (ε_loc := 1 / 1000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog_tend : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 16, hev_top,
    hlog_tend.eventually_gt_atTop (((J : ℝ) * C_M2 * (2 : ℝ) ^ 82 + 1) / (2 * ε₀ * C₂))]
    with N hN16 htop hlog_big
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set L : ℝ := 1 + Real.log (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN16_r : (16 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN16
  have hlog_pos : (0 : ℝ) < Real.log (N : ℝ) := Real.log_pos (by linarith)
  have hL_ge1 : (1 : ℝ) ≤ L := by dsimp [L]; linarith
  have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hper_box : ∀ b ∈ triprimeTopBandBoxes z z N,
      maynardIIBoxPolylogBound C_M2 A N b ≤
        C_M2 * (2 : ℝ) ^ 42 * (N : ℝ) / L ^ 41 := by
    intro b hb
    rcases htop b hb with ⟨hxb_lo, hxb_hi, _, _, _, _⟩
    set x_b : ℝ := ((triQ₂ N b * triL₂ N b : ℕ) : ℝ)
    have hxb_pos : (0 : ℝ) < x_b := lt_trans (Real.rpow_pos_of_pos hN_pos _) hxb_lo
    have hlog_xb : (99 / 100 : ℝ) * Real.log (N : ℝ) ≤ Real.log x_b := by
      have h1 := Real.log_le_log (Real.rpow_pos_of_pos hN_pos _) hxb_lo.le
      rwa [Real.log_rpow hN_pos] at h1
    have h1log_xb : (1 / 2 : ℝ) * L ≤ 1 + Real.log x_b := by dsimp [L]; linarith
    have h1log_xb_ge1 : (1 : ℝ) ≤ 1 + Real.log x_b := by linarith
    have hpowA : ((1 / 2 : ℝ) * L) ^ 41 ≤ (1 + Real.log x_b) ^ A :=
      (pow_le_pow_left₀ (by positivity) h1log_xb 41).trans
        (pow_le_pow_right₀ h1log_xb_ge1 hA)
    have hxb_2N : x_b ≤ 2 * (N : ℝ) := by linarith
    unfold maynardIIBoxPolylogBound
    change C_M2 * (x_b / (1 + Real.log x_b) ^ A) ≤ _
    have hdiv_le : x_b / (1 + Real.log x_b) ^ A ≤ (2 * (N : ℝ)) / (((1 / 2 : ℝ) * L) ^ 41) :=
      div_le_div₀ (by positivity) hxb_2N (by positivity) hpowA
    calc
      C_M2 * (x_b / (1 + Real.log x_b) ^ A)
          ≤ C_M2 * ((2 * (N : ℝ)) / (((1 / 2 : ℝ) * L) ^ 41)) :=
            mul_le_mul_of_nonneg_left hdiv_le hCM2
      _ = C_M2 * (2 : ℝ) ^ 42 * (N : ℝ) / L ^ 41 := by
          rw [mul_pow]; field_simp [hL_pos.ne']
  have hlog2_N2 : ((Nat.log 2 (N + 2) + 1 : ℕ) : ℝ) ≤ 4 * L := by
    set ℓ := Nat.log 2 (N + 2)
    have h2ℓ : 2 ^ ℓ ≤ N + 2 := Nat.pow_log_le_self 2 (by omega)
    have hN2_le : ((N + 2 : ℕ) : ℝ) ≤ (N : ℝ) ^ 2 := by push_cast; nlinarith
    have hlog_le : (ℓ : ℝ) * Real.log 2 ≤ 2 * Real.log (N : ℝ) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ ℓ : ℕ) : ℝ))
        ((by exact_mod_cast h2ℓ : ((2 ^ ℓ : ℕ) : ℝ) ≤ ((N + 2 : ℕ) : ℝ)).trans hN2_le)
      have hcast : ((2 ^ ℓ : ℕ) : ℝ) = (2 : ℝ) ^ ℓ := by exact_mod_cast rfl
      rwa [hcast, Real.log_pow, Real.log_pow] at h1
    have hℓ_hi : (ℓ : ℝ) ≤ 3 * Real.log (N : ℝ) := by
      nlinarith [hlog_le, two_div_three_le_log_two]
    have hc : ((ℓ + 1 : ℕ) : ℝ) = (ℓ : ℝ) + 1 := by push_cast; ring
    rw [hc]; dsimp [L]; linarith
  have hcard_hi : ((triprimeTopBandBoxes z z N).card : ℝ) ≤ (2 : ℝ) ^ 40 * L ^ 38 := by
    have hc_nat : ((triprimeTopBandBoxes z z N).card : ℝ) ≤
        ((Nat.log 2 (N + 2) + 1 : ℕ) : ℝ) ^ 2 * (fineSubdivStep N : ℝ) ^ 2 := by
      exact_mod_cast triprimeTopBandBoxes_card_le z z N
    have hstep_hi := (fineSubdivStep_bounds (by omega : 2 ≤ N)).1
    have hsq1 : ((Nat.log 2 (N + 2) + 1 : ℕ) : ℝ) ^ 2 ≤ (4 * L) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hlog2_N2 2
    have hsq2 : (fineSubdivStep N : ℝ) ^ 2 ≤ ((2 : ℝ) ^ 18 * L ^ 18) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hstep_hi 2
    calc
      ((triprimeTopBandBoxes z z N).card : ℝ)
          ≤ (4 * L) ^ 2 * ((2 : ℝ) ^ 18 * L ^ 18) ^ 2 :=
            hc_nat.trans (mul_le_mul hsq1 hsq2 (by positivity) (by positivity))
      _ = (2 : ℝ) ^ 40 * L ^ 38 := by ring
  have hsum_le :
      (J : ℝ) * (∑ b ∈ triprimeTopBandBoxes z z N, maynardIIBoxPolylogBound C_M2 A N b) ≤
        ((J : ℝ) * C_M2 * (2 : ℝ) ^ 82) * (N : ℝ) / L ^ 3 := by
    calc
      (J : ℝ) * (∑ b ∈ triprimeTopBandBoxes z z N, maynardIIBoxPolylogBound C_M2 A N b)
          ≤ (J : ℝ) * ∑ _b ∈ triprimeTopBandBoxes z z N,
              (C_M2 * (2 : ℝ) ^ 42 * (N : ℝ) / L ^ 41) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hper_box) (Nat.cast_nonneg J)
      _ = (J : ℝ) * (((triprimeTopBandBoxes z z N).card : ℝ) *
            (C_M2 * (2 : ℝ) ^ 42 * (N : ℝ) / L ^ 41)) := by simp
      _ ≤ (J : ℝ) * (((2 : ℝ) ^ 40 * L ^ 38) *
            (C_M2 * (2 : ℝ) ^ 42 * (N : ℝ) / L ^ 41)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hcard_hi (by positivity)) (Nat.cast_nonneg J)
      _ = ((J : ℝ) * C_M2 * (2 : ℝ) ^ 82) * (N : ℝ) / L ^ 3 := by
            field_simp [hL_pos.ne']
  have hlt_W :
      ((J : ℝ) * C_M2 * (2 : ℝ) ^ 82) * (N : ℝ) / L ^ 3 < ε₀ * twinSieveScale C₂ N := by
    unfold twinSieveScale
    rw [mul_div_assoc', div_lt_div_iff₀ (pow_pos hL_pos 3) (sq_pos_of_pos hlog_pos)]
    have hlog_le_L : Real.log (N : ℝ) ≤ L := by dsimp [L]; linarith
    have hsq_le : (Real.log (N : ℝ)) ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ hlog_pos.le hlog_le_L 2
    have h1 : ((J : ℝ) * C_M2 * (2 : ℝ) ^ 82) * (N : ℝ) * (Real.log (N : ℝ)) ^ 2 ≤
        ((J : ℝ) * C_M2 * (2 : ℝ) ^ 82) * (N : ℝ) * L ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_le (by positivity)
    have h2 : ((J : ℝ) * C_M2 * (2 : ℝ) ^ 82) * (N : ℝ) * L ^ 2 <
        (ε₀ * (2 * C₂ * (N : ℝ))) * L ^ 3 := by
      have hL_gt : ((J : ℝ) * C_M2 * (2 : ℝ) ^ 82 + 1) / (2 * ε₀ * C₂) < L := by
        dsimp [L]; linarith
      have hmul1 : ((J : ℝ) * C_M2 * (2 : ℝ) ^ 82 + 1) < (2 * ε₀ * C₂) * L := by
        have hm := mul_lt_mul_of_pos_right hL_gt (by positivity : (0 : ℝ) < 2 * ε₀ * C₂)
        rw [div_mul_cancel₀ _ (by positivity : 2 * ε₀ * C₂ ≠ 0)] at hm
        linarith
      have hstrict : (J : ℝ) * C_M2 * (2 : ℝ) ^ 82 < (2 * ε₀ * C₂) * L := by linarith
      have hm2 := mul_lt_mul_of_pos_right hstrict (mul_pos hN_pos (pow_pos hL_pos 2))
      linarith
    exact lt_of_le_of_lt h1 h2
  exact lt_of_le_of_lt hsum_le hlt_W

/-- **Certified Polynomial Power Saving `≤ N^{199/200}` on the Full Type-II Sum Under Random-Walk
Cancellation**:
Replacing the `(1 + log N)^{-59}` boundary clamp in `eventually_subBV_typeIIBoxSum_le_of_weightedTwoPointSq`
by the genuine `10/100 < 14/100` sub-BV polynomial gap `(4 * e) / ΔV_b ≤ N^{-3/100} / L^2` together
with the `√(E₀ / U₂) ≤ 2 N^{-2/100}` diagonal saving proves that under random-walk 2-point
cancellation, the entire `|vaughanTypeIISmoothBoxFiberSum|` (diagonal + off-diagonal) satisfies
`|vaughanTypeIISmoothBoxFiberSum| ≤ N^{199/200}` eventually for all `N`. -/
theorem eventually_subBV_typeIIBoxSum_le_rpow199_div_200_of_randomWalk
    {C_rw : ℝ} (hC : 0 ≤ C_rw) (B : ℕ)
    (hrw : ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (10 / 100) N
      ∀ b ∈ subBVLongInnerFineBoxes N, ∀ e ∈ smoothShortOddModuli z E₀,
      ∀ h ∈ Finset.Icc 1 ((concreteU₂ N b - concreteU₁ N b) / e),
      ∀ x ∈ (Finset.Ioc (concreteU₁ N b) (concreteU₂ N b - h * e)).filter
          (fun x => Nat.Coprime x e),
        (∑ m ∈ dividedOutLinearizedProg e x h (concreteV₁ N b) (concreteV₂ N b),
          (liouvilleSign m : ℝ) * (liouvilleSign (m + 2 * h) : ℝ)) ^ 2 ≤
          (C_rw * (1 + Real.log (N : ℝ)) ^ B) *
            (((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) / (e : ℝ))) :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (10 / 100) N
      |vaughanTypeIISmoothBoxFiberSum z E₀ (subBVCutoff N) (subBVCutoff N) (subBVFineBoxes N)
        (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N)| ≤
        (N : ℝ) ^ (199 / 200 : ℝ) := by
  have hev_rw61 := eventually_subBV_randomWalk_weightedTwoPointSqSum_le_rpow61 hC B hrw
  have hr_0025 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 400 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 400)).comp tendsto_natCast_atTop_atTop
  have hr_36 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (36 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 36 / 100)).comp tendsto_natCast_atTop_atTop
  -- Polylogarithmic growth domination `2^22 * L^21 ≤ (1/2) * N^{1/400}` via `L ≤ (2/η) N^η`:
  have hev_poly_dom : ∀ᶠ N : ℕ in Filter.atTop,
      (2 : ℝ) ^ 22 * (1 + Real.log (N : ℝ)) ^ 21 ≤
        (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 400 : ℝ) := by
    let η : ℝ := (1 / 400 : ℝ) / 22
    have hη_pos : 0 < η := by dsimp [η]; norm_num
    have hr_η : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ η) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hη_pos).comp tendsto_natCast_atTop_atTop
    have hlog_tend : Filter.Tendsto (fun N : ℕ => Real.log (N : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop 3,
      hlog_tend.eventually_ge_atTop 1,
      hr_η.eventually_ge_atTop (2 * (2 : ℝ) ^ 22 * (2 / η) ^ 21)] with N hN3 hlog1 hNη
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    set L : ℝ := 1 + Real.log (N : ℝ)
    have hL_pos : 0 < L := by dsimp [L]; linarith
    have hexp := Real.add_one_le_exp (η * Real.log (N : ℝ))
    rw [mul_comm, ← Real.rpow_def_of_pos hN_pos] at hexp
    have hL_le : L ≤ (2 / η) * (N : ℝ) ^ η := by
      have hlog_le : Real.log (N : ℝ) ≤ (1 / η) * (N : ℝ) ^ η := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ hη_pos]; linarith
      dsimp [L]; calc 1 + Real.log (N : ℝ) ≤ 2 * Real.log (N : ℝ) := by linarith
        _ ≤ 2 * ((1 / η) * (N : ℝ) ^ η) := mul_le_mul_of_nonneg_left hlog_le zero_le_two
        _ = (2 / η) * (N : ℝ) ^ η := by ring
    calc
      (2 : ℝ) ^ 22 * L ^ 21
          ≤ (2 : ℝ) ^ 22 * ((2 / η) * (N : ℝ) ^ η) ^ 21 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL_pos.le hL_le 21) (by positivity)
      _ = ((2 : ℝ) ^ 22 * (2 / η) ^ 21) * ((N : ℝ) ^ η) ^ 21 := by rw [mul_pow]; ring
      _ = ((2 : ℝ) ^ 22 * (2 / η) ^ 21) * (N : ℝ) ^ ((21 : ℝ) * η) := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ η) 21, ← Real.rpow_mul hN_pos.le]
          congr 2; norm_num
      _ ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ η) * (N : ℝ) ^ ((21 : ℝ) * η) :=
          mul_le_mul_of_nonneg_right (by linarith only [hNη]) (by positivity)
      _ = (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 400 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hN_pos]
          congr 2; dsimp [η]; norm_num
  filter_upwards [Filter.eventually_ge_atTop 4,
    hev_rw61, hev_poly_dom,
    hr_36.eventually_ge_atTop (2 * C_rw + 1),
    eventually_fineSubdivExp_le_subBVCutoffExp,
    eventually_subBVFineBoxes_tiling,
    eventually_subBVFineBoxes_mass,
    eventually_subBVFineBoxes_fine]
    with N hN4 ⟨hrw_sq, _⟩ hpoly_dom hCrw_dom hrk ⟨hbox_sub, hbox_disj⟩ hmass hfine
  dsimp only
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (10 / 100) N
  set L : ℝ := 1 + Real.log (N : ℝ)
  have hN1 : 1 ≤ N := by omega
  have hN1_r : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hE₀1 : 1 ≤ E₀ := one_le_R_scale (10 / 100) N
  have hL_ge1 : (1 : ℝ) ≤ L := by dsimp [L]; linarith [Real.log_nonneg hN1_r]
  have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le zero_lt_one hL_ge1
  have hE_rpow : (E₀ : ℝ) ≤ (N : ℝ) ^ (10 / 100 : ℝ) :=
    R_scale_cast_le_rpow (by norm_num) hN1
  have h1logE_le_L : 1 + Real.log (E₀ : ℝ) ≤ L := by
    have hE_le_N : (E₀ : ℝ) ≤ (N : ℝ) :=
      hE_rpow.trans ((Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num)).trans_eq (Real.rpow_one _))
    have := Real.log_le_log (Nat.cast_pos.mpr hE₀1) hE_le_N
    dsimp [L]; linarith
  -- Step 1: Bound `(4 * e) / ΔV_b ≤ (N : ℝ) ^ (-3 / 100 : ℝ) / L ^ 2` across all `(b, e)`:
  have hratio_poly : ∀ b ∈ subBVFineBoxes N, ∀ e ∈ smoothShortOddModuli z E₀,
      (4 * (e : ℝ)) / ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ≤
        (N : ℝ) ^ (-3 / 100 : ℝ) / L ^ 2 := by
    intro b hb e he
    have he_short := smoothShortOddModuli_subset_shortOddModuli z E₀ he
    unfold shortOddModuli at he_short
    have he_le_E₀ : e ≤ E₀ := (Finset.mem_Icc.mp (Finset.mem_filter.mp he_short).1).2
    rcases mem_subBVFineBoxes_unpack hb with ⟨ℓ_u, i_u, ℓ_v, i_v, hb_eq, _, _, hℓv, _, _, _⟩
    have hk_lv : subBVCutoffExp N ≤ ℓ_v := (Finset.mem_Icc.mp hℓv).1
    have hΔV_ge : 2 ^ (subBVCutoffExp N - fineSubdivExp N) ≤ concreteV₂ N b - concreteV₁ N b := by
      rw [hb_eq]; unfold concreteV₁ concreteV₂
      simp only [decodeBoxIdx_encodeBoxIdx, dyadSubHi_sub_dyadSubLo]
      exact Nat.pow_le_pow_right (by norm_num) (Nat.sub_le_sub_right hk_lv _)
    have hpow_mul :
        ((2 ^ (subBVCutoffExp N - fineSubdivExp N) : ℕ) : ℝ) * (fineSubdivStep N : ℝ) =
          (subBVCutoff N : ℝ) := by
      unfold fineSubdivStep subBVCutoff
      have hnat : 2 ^ (subBVCutoffExp N - fineSubdivExp N) * 2 ^ fineSubdivExp N =
          2 ^ subBVCutoffExp N := by rw [← Nat.pow_add]; congr 1; omega
      exact_mod_cast hnat
    have hcut_lo := (subBVCutoff_bounds hN1).2.2
    have hstep_hi := (fineSubdivStep_bounds (by omega : 2 ≤ N)).1
    have hΔV_r_lo :
        ((1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ)) ≤
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) * ((2 : ℝ) ^ 18 * L ^ 18) := by
      calc
        (1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ)
            ≤ (subBVCutoff N : ℝ) := hcut_lo
        _ = ((2 ^ (subBVCutoffExp N - fineSubdivExp N) : ℕ) : ℝ) * (fineSubdivStep N : ℝ) :=
            hpow_mul.symm
        _ ≤ ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) * ((2 : ℝ) ^ 18 * L ^ 18) :=
            mul_le_mul (Nat.cast_le.mpr hΔV_ge) hstep_hi (Nat.cast_nonneg _) (by positivity)
    have hΔV_pos : (0 : ℝ) < ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := by
      by_contra hle
      have h0 : ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ≤ 0 := not_lt.mp hle
      have hprod_le : ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) * ((2 : ℝ) ^ 18 * L ^ 18) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h0 (by positivity)
      have : (0 : ℝ) < (1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ) := by positivity
      linarith
    rw [div_le_div_iff₀ hΔV_pos (sq_pos_of_pos hL_pos)]
    have he_r : (e : ℝ) ≤ (N : ℝ) ^ (10 / 100 : ℝ) := (Nat.cast_le.mpr he_le_E₀).trans hE_rpow
    have hL20_le : (2 : ℝ) ^ 22 * L ^ 20 ≤ (N : ℝ) ^ (1 / 100 : ℝ) := by
      have hL20_21 : L ^ 20 ≤ L ^ 21 := pow_le_pow_right₀ hL_ge1 (by decide)
      have h1 : (2 : ℝ) ^ 22 * L ^ 20 ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 400 : ℝ) :=
        (mul_le_mul_of_nonneg_left hL20_21 (by positivity)).trans hpoly_dom
      have h2 : (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 400 : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) := by
        have hr : (N : ℝ) ^ (1 / 400 : ℝ) ≤ (N : ℝ) ^ (1 / 100 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num)
        linarith [Real.rpow_pos_of_pos hN_pos (1 / 400 : ℝ)]
      exact h1.trans h2
    calc
      4 * (e : ℝ) * L ^ 2
          ≤ 4 * (N : ℝ) ^ (10 / 100 : ℝ) * L ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he_r (by norm_num)) (by positivity)
      _ = (16 * L ^ 2 * (N : ℝ) ^ (-4 / 100 : ℝ)) *
            ((1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ)) := by
            have hr : (N : ℝ) ^ (-4 / 100 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ) =
                (N : ℝ) ^ (10 / 100 : ℝ) := by
              rw [← Real.rpow_add hN_pos]; congr 1; norm_num
            linear_combination (4 * L ^ 2) * hr.symm
      _ ≤ (16 * L ^ 2 * (N : ℝ) ^ (-4 / 100 : ℝ)) *
            (((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) * ((2 : ℝ) ^ 18 * L ^ 18)) :=
            mul_le_mul_of_nonneg_left hΔV_r_lo (by positivity)
      _ = ((2 : ℝ) ^ 22 * L ^ 20) * (N : ℝ) ^ (-4 / 100 : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := by ring
      _ ≤ (N : ℝ) ^ (1 / 100 : ℝ) * (N : ℝ) ^ (-4 / 100 : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hL20_le (by positivity)) hΔV_pos.le
      _ = (N : ℝ) ^ (-3 / 100 : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := by
            rw [← Real.rpow_add hN_pos]; congr 2; norm_num
  -- Step 2: Apply `abs_vaughanTypeIISmoothBoxFiberSum_le_of_weightedFourthMoment` with polynomial endpoint ratio:
  let locRatio (b' e : ℕ) : ℝ :=
    ((e : ℝ) ^ 3 *
      positiveShiftTwoPointSqSum
        (concreteU₁ N b') (concreteU₂ N b') (concreteV₁ N b') (concreteV₂ N b') e) /
      (((concreteU₂ N b' - concreteU₁ N b' : ℕ) : ℝ) ^ 2 *
        ((concreteV₂ N b' - concreteV₁ N b' : ℕ) : ℝ) ^ 2)
  let η_poly (b e : ℕ) : ℝ :=
    (if concreteU₂ N b ≤ concreteV₂ N b then locRatio b e else 0) +
    (if concreteV₂ N b ≤ concreteU₂ N b then locRatio (swapBoxIdx b) e else 0) +
    (N : ℝ) ^ (-3 / 100 : ℝ) / L ^ 2
  have hloc_nn : ∀ b' e, 0 ≤ locRatio b' e := by
    intro b' e
    dsimp [locRatio]
    have hnn : 0 ≤ positiveShiftTwoPointSqSum
        (concreteU₁ N b') (concreteU₂ N b') (concreteV₁ N b') (concreteV₂ N b') e :=
      positiveShiftTwoPointSqSum_nonneg _ _ _ _ _
    positivity
  have hη_poly_nn : ∀ b ∈ subBVFineBoxes N, ∀ e ∈ smoothShortOddModuli z E₀, 0 ≤ η_poly b e := by
    intro b _ e _
    dsimp [η_poly]
    have h1 : 0 ≤ if concreteU₂ N b ≤ concreteV₂ N b then locRatio b e else 0 := by
      split_ifs <;> [exact hloc_nn b e; exact le_rfl]
    have h2 : 0 ≤ if concreteV₂ N b ≤ concreteU₂ N b then locRatio (swapBoxIdx b) e else 0 := by
      split_ifs <;> [exact hloc_nn (swapBoxIdx b) e; exact le_rfl]
    have h3 : (0 : ℝ) ≤ (N : ℝ) ^ (-3 / 100 : ℝ) / L ^ 2 := by positivity
    linarith
  have hη_poly_loc : ∀ b ∈ subBVFineBoxes N, ∀ e ∈ smoothShortOddModuli z E₀,
      (∑ a ∈ unitResiduesMod e,
        fourthMomentProgressionOffDiag
          (residueFiber (Finset.Ioc (concreteU₁ N b) (concreteU₂ N b)) e a)
          (residueFiber (Finset.Ioc (concreteV₁ N b) (concreteV₂ N b)) e (partnerModTwo e a))) ≤
        η_poly b e *
          (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by
    intro b hb e he
    have hodd : e % 2 = 1 := odd_of_mem_smoothShortOddModuli he
    have he_short := smoothShortOddModuli_subset_shortOddModuli z E₀ he
    unfold shortOddModuli at he_short
    rcases Finset.mem_Icc.mp (Finset.mem_filter.mp he_short).1 with ⟨he1, he_le_E₀⟩
    have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr he1
    rcases hfine b hb with ⟨hU1_1, _, _, _, hV1_1, _, _, _, _, hEV, _, _⟩
    have hb_sw := swapBoxIdx_mem_subBVFineBoxes hb
    have hEU : E₀ ≤ concreteU₂ N b - concreteU₁ N b := by
      have hsw_EV := (hfine (swapBoxIdx b) hb_sw).2.2.2.2.2.2.2.2.2.1
      rwa [concreteV₂_swapBoxIdx, concreteV₁_swapBoxIdx] at hsw_EV
    have heU : e ≤ concreteU₂ N b - concreteU₁ N b := he_le_E₀.trans hEU
    have heV : e ≤ concreteV₂ N b - concreteV₁ N b := he_le_E₀.trans hEV
    have hdU_pos : (0 : ℝ) < ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (he1.trans heU))
    have hdV_pos : (0 : ℝ) < ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (he1.trans heV))
    let η_base :=
      (if concreteU₂ N b ≤ concreteV₂ N b then locRatio b e else 0) +
      (if concreteV₂ N b ≤ concreteU₂ N b then locRatio (swapBoxIdx b) e else 0)
    have hstep1 :
        (∑ a ∈ unitResiduesMod e,
          fourthMomentProgressionOffDiag
            (residueFiber (Finset.Ioc (concreteU₁ N b) (concreteU₂ N b)) e a)
            (residueFiber (Finset.Ioc (concreteV₁ N b) (concreteV₂ N b)) e (partnerModTwo e a))) ≤
        (η_base + (4 * (e : ℝ)) / ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
          (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by
      refine residueAvg_le_of_longInnerSide_positiveShift hodd hU1_1 hV1_1 heU heV ⟨?_, ?_⟩
      · intro hUV
        rw [positiveShiftBoxFourthMoment_eq_twoPointSqSum _ _ _ _ hodd]
        have hex : locRatio b e *
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) =
            positiveShiftTwoPointSqSum
              (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e := by
          dsimp [locRatio]; field_simp [he_pos.ne', hdU_pos.ne', hdV_pos.ne']
        have hη_ge : locRatio b e ≤ η_base := by
          dsimp [η_base]; simp only [hUV, ↓reduceIte]
          have : 0 ≤ if concreteV₂ N b ≤ concreteU₂ N b then locRatio (swapBoxIdx b) e else 0 := by
            split_ifs <;> [exact hloc_nn _ _; exact le_rfl]
          linarith
        calc
          positiveShiftTwoPointSqSum
              (concreteU₁ N b) (concreteU₂ N b) (concreteV₁ N b) (concreteV₂ N b) e
              = locRatio b e *
                  ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
                    ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) := hex.symm
          _ ≤ η_base *
                ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) :=
                mul_le_mul_of_nonneg_right hη_ge (by positivity)
          _ = η_base *
                (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 :=
                (mul_div_assoc _ _ _).symm
      · intro hVU
        rw [positiveShiftBoxFourthMoment_eq_twoPointSqSum _ _ _ _ hodd]
        have hex : locRatio (swapBoxIdx b) e *
            ((((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) =
            positiveShiftTwoPointSqSum
              (concreteV₁ N b) (concreteV₂ N b) (concreteU₁ N b) (concreteU₂ N b) e := by
          dsimp [locRatio]
          rw [concreteU₁_swapBoxIdx, concreteU₂_swapBoxIdx,
            concreteV₁_swapBoxIdx, concreteV₂_swapBoxIdx]
          field_simp [he_pos.ne', hdU_pos.ne', hdV_pos.ne']
        have hη_ge : locRatio (swapBoxIdx b) e ≤ η_base := by
          dsimp [η_base]; simp only [hVU, ↓reduceIte]
          have : 0 ≤ if concreteU₂ N b ≤ concreteV₂ N b then locRatio b e else 0 := by
            split_ifs <;> [exact hloc_nn _ _; exact le_rfl]
          linarith
        calc
          positiveShiftTwoPointSqSum
              (concreteV₁ N b) (concreteV₂ N b) (concreteU₁ N b) (concreteU₂ N b) e
              = locRatio (swapBoxIdx b) e *
                  ((((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2 *
                    ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) := hex.symm
          _ ≤ η_base *
                ((((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2 *
                  ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) :=
                mul_le_mul_of_nonneg_right hη_ge (by positivity)
          _ = η_base *
                (((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2 *
                  ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 :=
                (mul_div_assoc _ _ _).symm
    have hmass_nn : (0 : ℝ) ≤ (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
        ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 := by positivity
    have hrat := hratio_poly b hb e he
    calc
      _ ≤ (η_base + (4 * (e : ℝ)) / ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) := by
            simpa only [mul_div_assoc] using hstep1
      _ ≤ η_poly b e *
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3) := by
            refine mul_le_mul_of_nonneg_right ?_ hmass_nn
            dsimp [η_poly, η_base]; linarith only [hrat]
      _ = η_poly b e *
            (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) ^ 2 *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) ^ 2) / (e : ℝ) ^ 3 :=
            (mul_div_assoc _ _ _).symm
  have hbox_cond : ∀ b ∈ subBVFineBoxes N,
      1 ≤ concreteU₂ N b ∧ 2 ≤ concreteV₂ N b ∧
        concreteV₁ N b ≤ concreteV₂ N b ∧ E₀ ≤ concreteV₂ N b - concreteV₁ N b := by
    intro b hb
    rcases hfine b hb with ⟨h1, h12, _, _, _, hV2, hV12, _, _, hEV, _, _⟩
    exact ⟨h1.trans h12, hV2, hV12, hEV⟩
  have hmain_disp := abs_vaughanTypeIISmoothBoxFiberSum_le_of_weightedFourthMoment
    (subBVFineBoxes N) (z := z) (E₀ := E₀) (U₀ := subBVCutoff N) (V₀ := subBVCutoff N)
    (D := z) (N := N) hN1 hE₀1 (concreteU₁ N) (concreteU₂ N) (concreteV₁ N) (concreteV₂ N)
    hbox_sub hbox_disj hbox_cond η_poly hη_poly_nn hη_poly_loc
  -- Step 3: Bound the weighted fourth-moment sum by `2 * weightedLongInnerTwoPointSqSum + N^{97/100}`:
  have hm1 :
      (∑ b ∈ subBVFineBoxes N,
        ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
          ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) ≤ (N : ℝ) * L := by
    have h1 : (1 : ℝ) * (N : ℝ) * L ^ 1 = (N : ℝ) * L := by ring
    dsimp [L] at h1; linarith only [hmass, h1]
  have hsum_η_le :
      (∑ b ∈ subBVFineBoxes N, ∑ e ∈ smoothShortOddModuli z E₀,
        η_poly b e *
          ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) ≤
        2 * weightedLongInnerTwoPointSqSum z E₀ N + (N : ℝ) ^ (97 / 100 : ℝ) := by
    let B_long := subBVLongInnerFineBoxes N
    let B_rev := (subBVFineBoxes N).filter fun b => concreteV₂ N b ≤ concreteU₂ N b
    let term (b' : ℕ) : ℝ :=
      ∑ e ∈ smoothShortOddModuli z E₀,
        locRatio b' e *
          ((((concreteU₂ N b' - concreteU₁ N b' : ℕ) : ℝ) *
            ((concreteV₂ N b' - concreteV₁ N b' : ℕ) : ℝ)) / (e : ℝ))
    have hterm_nn : ∀ b', 0 ≤ term b' := fun b' =>
      Finset.sum_nonneg fun e _ => mul_nonneg (hloc_nn b' e) (by positivity)
    have hsplit_sum :
        (∑ b ∈ subBVFineBoxes N, ∑ e ∈ smoothShortOddModuli z E₀,
          η_poly b e *
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) =
        (∑ b ∈ B_long, term b) +
        (∑ b ∈ B_rev, term (swapBoxIdx b)) +
        ((N : ℝ) ^ (-3 / 100 : ℝ) / L ^ 2) *
          (∑ b ∈ subBVFineBoxes N, ∑ e ∈ smoothShortOddModuli z E₀,
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) := by
      have hbox_pt : ∀ b ∈ subBVFineBoxes N,
          (∑ e ∈ smoothShortOddModuli z E₀,
            η_poly b e *
              ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) =
          (if concreteU₂ N b ≤ concreteV₂ N b then term b else 0) +
          (if concreteV₂ N b ≤ concreteU₂ N b then term (swapBoxIdx b) else 0) +
          ((N : ℝ) ^ (-3 / 100 : ℝ) / L ^ 2) *
            (∑ e ∈ smoothShortOddModuli z E₀,
              ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) := by
        intro b _
        dsimp only [η_poly]
        simp_rw [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hleft :
            (∑ e ∈ smoothShortOddModuli z E₀,
              (if concreteU₂ N b ≤ concreteV₂ N b then locRatio b e else 0) *
                ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) =
            if concreteU₂ N b ≤ concreteV₂ N b then term b else 0 := by
          by_cases hUV : concreteU₂ N b ≤ concreteV₂ N b <;> simp [hUV, term]
        have hmid :
            (∑ e ∈ smoothShortOddModuli z E₀,
              (if concreteV₂ N b ≤ concreteU₂ N b then locRatio (swapBoxIdx b) e else 0) *
                ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) =
            if concreteV₂ N b ≤ concreteU₂ N b then term (swapBoxIdx b) else 0 := by
          by_cases hVU : concreteV₂ N b ≤ concreteU₂ N b
          · simp only [hVU, ↓reduceIte, term,
              concreteU₁_swapBoxIdx, concreteU₂_swapBoxIdx,
              concreteV₁_swapBoxIdx, concreteV₂_swapBoxIdx]
            refine Finset.sum_congr rfl fun e _ => by ring
          · simp [hVU]
        rw [hleft, hmid]
      rw [Finset.sum_congr rfl hbox_pt, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      have hB_long_eq :
          (∑ b ∈ subBVFineBoxes N, if concreteU₂ N b ≤ concreteV₂ N b then term b else 0) =
            ∑ b ∈ B_long, term b := by rw [← Finset.sum_filter]; rfl
      have hB_rev_eq :
          (∑ b ∈ subBVFineBoxes N,
            if concreteV₂ N b ≤ concreteU₂ N b then term (swapBoxIdx b) else 0) =
            ∑ b ∈ B_rev, term (swapBoxIdx b) := by rw [← Finset.sum_filter]
      rw [hB_long_eq, hB_rev_eq]
    have hrev_le : (∑ b ∈ B_rev, term (swapBoxIdx b)) ≤ ∑ b' ∈ B_long, term b' := by
      have hinj : Set.InjOn swapBoxIdx (B_rev : Set ℕ) := by
        intro b₁ hb₁ b₂ hb₂ heq
        have hb₁_all : b₁ ∈ subBVFineBoxes N := (Finset.mem_filter.mp hb₁).1
        have hb₂_all : b₂ ∈ subBVFineBoxes N := (Finset.mem_filter.mp hb₂).1
        have := congrArg swapBoxIdx heq
        rwa [swapBoxIdx_invol_of_mem_subBVFineBoxes hb₁_all,
          swapBoxIdx_invol_of_mem_subBVFineBoxes hb₂_all] at this
      have himg_sub : B_rev.image swapBoxIdx ⊆ B_long := by
        intro b' hb'
        rcases Finset.mem_image.mp hb' with ⟨b, hb, rfl⟩
        rcases Finset.mem_filter.mp hb with ⟨hb_all, hVU⟩
        refine Finset.mem_filter.mpr ⟨swapBoxIdx_mem_subBVFineBoxes hb_all, ?_⟩
        rwa [concreteU₂_swapBoxIdx, concreteV₂_swapBoxIdx]
      rw [← Finset.sum_image hinj]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun b' _ _ => hterm_nn b'
    have hlong_eq : (∑ b ∈ B_long, term b) = weightedLongInnerTwoPointSqSum z E₀ N := by
      unfold weightedLongInnerTwoPointSqSum
      refine Finset.sum_congr rfl fun b hb => ?_
      have hb_all : b ∈ subBVFineBoxes N := (Finset.mem_filter.mp hb).1
      rcases hfine b hb_all with ⟨_, _, _, _, _, _, _, _, _, hEV, _, _⟩
      have hb_sw := swapBoxIdx_mem_subBVFineBoxes hb_all
      have hEU : E₀ ≤ concreteU₂ N b - concreteU₁ N b := by
        have hsw_EV := (hfine (swapBoxIdx b) hb_sw).2.2.2.2.2.2.2.2.2.1
        rwa [concreteV₂_swapBoxIdx, concreteV₁_swapBoxIdx] at hsw_EV
      have hdU_pos : (0 : ℝ) < ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hE₀1.trans hEU))
      have hdV_pos : (0 : ℝ) < ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (hE₀1.trans hEV))
      dsimp [term, locRatio]
      refine Finset.sum_congr rfl fun e he => ?_
      have hodd : e % 2 = 1 := odd_of_mem_smoothShortOddModuli he
      have he_pos : (0 : ℝ) < (e : ℝ) := Nat.cast_pos.mpr (by omega)
      field_simp [he_pos.ne', hdU_pos.ne', hdV_pos.ne']
    have htail_le :
        ((N : ℝ) ^ (-3 / 100 : ℝ) / L ^ 2) *
          (∑ b ∈ subBVFineBoxes N, ∑ e ∈ smoothShortOddModuli z E₀,
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) ≤
        (N : ℝ) ^ (97 / 100 : ℝ) := by
      have hsub_e : smoothShortOddModuli z E₀ ⊆ Finset.Icc 1 E₀ := by
        intro e he
        have hs := smoothShortOddModuli_subset_shortOddModuli z E₀ he
        unfold shortOddModuli at hs; exact (Finset.mem_filter.mp hs).1
      have hharm : (∑ e ∈ smoothShortOddModuli z E₀, (1 : ℝ) / (e : ℝ)) ≤ L := by
        calc
          (∑ e ∈ smoothShortOddModuli z E₀, (1 : ℝ) / (e : ℝ))
              ≤ ∑ e ∈ Finset.Icc 1 E₀, (1 : ℝ) / (e : ℝ) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub_e fun _ _ _ => by positivity
          _ ≤ 1 + Real.log (E₀ : ℝ) := harmonicSum_Icc_le_one_add_log hE₀1
          _ ≤ L := h1logE_le_L
      have harea_harm :
          (∑ b ∈ subBVFineBoxes N, ∑ e ∈ smoothShortOddModuli z E₀,
            ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ))) ≤ (N : ℝ) * L ^ 2 := by
        calc
          _ = (∑ b ∈ subBVFineBoxes N,
                ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
              (∑ e ∈ smoothShortOddModuli z E₀, (1 : ℝ) / (e : ℝ)) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun e _ => by ring
          _ ≤ ((N : ℝ) * L) * L :=
                mul_le_mul hm1 hharm (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          _ = (N : ℝ) * L ^ 2 := by ring
      calc
        ((N : ℝ) ^ (-3 / 100 : ℝ) / L ^ 2) * _
            ≤ ((N : ℝ) ^ (-3 / 100 : ℝ) / L ^ 2) * ((N : ℝ) * L ^ 2) :=
              mul_le_mul_of_nonneg_left harea_harm (by positivity)
        _ = (N : ℝ) ^ (-3 / 100 : ℝ) * (N : ℝ) := by field_simp [hL_pos.ne']
        _ = (N : ℝ) ^ (97 / 100 : ℝ) := by
              nth_rw 2 [← Real.rpow_one (N : ℝ)]
              rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    linarith only [hsplit_sum, hrev_le, hlong_eq, htail_le]
  -- Step 4: Bound both the fourth-root off-diagonal and the Type-II diagonal by `(1/2) * N^{199/200}`:
  have h1logE_nn : (0 : ℝ) ≤ 1 + Real.log (E₀ : ℝ) :=
    add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hE₀1))
  have hfourth_area :
      Real.sqrt (Real.sqrt
        ((∑ b ∈ subBVFineBoxes N,
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
          (1 + Real.log (E₀ : ℝ)))) ≤
      Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt L := by
    have hprod_le :
        (∑ b ∈ subBVFineBoxes N,
          ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
            ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
          (1 + Real.log (E₀ : ℝ)) ≤ (N : ℝ) * L ^ 2 := by
      calc _ ≤ ((N : ℝ) * L) * L := mul_le_mul hm1 h1logE_le_L h1logE_nn (by positivity)
        _ = (N : ℝ) * L ^ 2 := by ring
    calc
      Real.sqrt (Real.sqrt _) ≤ Real.sqrt (Real.sqrt ((N : ℝ) * L ^ 2)) :=
        Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hprod_le)
      _ = Real.sqrt (Real.sqrt (N : ℝ) * L) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg N), Real.sqrt_sq hL_pos.le]
      _ = Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt L :=
        Real.sqrt_mul (Real.sqrt_nonneg _) _
  have hrw97 : 2 * weightedLongInnerTwoPointSqSum z E₀ N + (N : ℝ) ^ (97 / 100 : ℝ) ≤
      (16 : ℝ) * ((N : ℝ) ^ (97 / 400 : ℝ)) ^ 4 := by
    have h4 : ((N : ℝ) ^ (97 / 400 : ℝ)) ^ 4 = (N : ℝ) ^ (97 / 100 : ℝ) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ (97 / 400 : ℝ)) 4, ← Real.rpow_mul hN_pos.le]
      congr 1; norm_num
    rw [h4]
    have h2Crw : 2 * (C_rw * (N : ℝ) ^ (61 / 100 : ℝ)) ≤ (N : ℝ) ^ (97 / 100 : ℝ) := by
      have h1 : 2 * C_rw ≤ (N : ℝ) ^ (36 / 100 : ℝ) := by linarith only [hCrw_dom]
      calc
        2 * (C_rw * (N : ℝ) ^ (61 / 100 : ℝ))
            = (2 * C_rw) * (N : ℝ) ^ (61 / 100 : ℝ) := by ring
        _ ≤ (N : ℝ) ^ (36 / 100 : ℝ) * (N : ℝ) ^ (61 / 100 : ℝ) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (N : ℝ) ^ (97 / 100 : ℝ) := by
            rw [← Real.rpow_add hN_pos]; congr 1; norm_num
    have h97_nn : (0 : ℝ) ≤ (N : ℝ) ^ (97 / 100 : ℝ) := by positivity
    linarith only [hrw_sq, h2Crw, h97_nn]
  have hfourth_η :
      Real.sqrt (Real.sqrt (2 * weightedLongInnerTwoPointSqSum z E₀ N + (N : ℝ) ^ (97 / 100 : ℝ))) ≤
        2 * (N : ℝ) ^ (97 / 400 : ℝ) := by
    calc
      Real.sqrt (Real.sqrt _)
          ≤ Real.sqrt (Real.sqrt ((16 : ℝ) * ((N : ℝ) ^ (97 / 400 : ℝ)) ^ 4)) :=
            Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hrw97)
      _ = Real.sqrt (4 * ((N : ℝ) ^ (97 / 400 : ℝ)) ^ 2) := by
            have h16 : (16 : ℝ) * ((N : ℝ) ^ (97 / 400 : ℝ)) ^ 4 =
                (4 * ((N : ℝ) ^ (97 / 400 : ℝ)) ^ 2) ^ 2 := by ring
            rw [h16, Real.sqrt_sq (by positivity)]
      _ = 2 * (N : ℝ) ^ (97 / 400 : ℝ) := by
            have h4 : 4 * ((N : ℝ) ^ (97 / 400 : ℝ)) ^ 2 =
                (2 * (N : ℝ) ^ (97 / 400 : ℝ)) ^ 2 := by ring
            rw [h4, Real.sqrt_sq (by positivity)]
  have hoff_hi :
      4 * Real.sqrt (N : ℝ) * L ^ 2 * Real.sqrt (1 + Real.log (E₀ : ℝ)) *
          Real.sqrt (Real.sqrt
            ((∑ b ∈ subBVFineBoxes N,
              ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
              (1 + Real.log (E₀ : ℝ)))) *
          Real.sqrt (Real.sqrt
            (∑ b ∈ subBVFineBoxes N, ∑ e ∈ smoothShortOddModuli z E₀,
              η_poly b e *
                ((((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) / (e : ℝ)))) ≤
        (1 / 2 : ℝ) * (N : ℝ) ^ (199 / 200 : ℝ) := by
    have hsE : Real.sqrt (1 + Real.log (E₀ : ℝ)) ≤ Real.sqrt L := Real.sqrt_le_sqrt h1logE_le_L
    have hsη := (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hsum_η_le)).trans hfourth_η
    have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
    have hpref :
        4 * Real.sqrt (N : ℝ) * L ^ 2 * Real.sqrt (1 + Real.log (E₀ : ℝ)) *
            Real.sqrt (Real.sqrt
              ((∑ b ∈ subBVFineBoxes N,
                ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
                (1 + Real.log (E₀ : ℝ)))) ≤
          4 * (N : ℝ) ^ (3 / 4 : ℝ) * L ^ 3 := by
      have hN34 : Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ)) = (N : ℝ) ^ (3 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hN_pos.le, ← Real.rpow_add hN_pos]
        congr 1; norm_num
      calc
        _ ≤ 4 * Real.sqrt (N : ℝ) * L ^ 2 * Real.sqrt L *
              (Real.sqrt (Real.sqrt (N : ℝ)) * Real.sqrt L) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hsE (by positivity))
              hfourth_area (Real.sqrt_nonneg _) (by positivity)
        _ = 4 * (Real.sqrt (N : ℝ) * Real.sqrt (Real.sqrt (N : ℝ))) *
              (L ^ 2 * (Real.sqrt L * Real.sqrt L)) := by ring
        _ = 4 * (N : ℝ) ^ (3 / 4 : ℝ) * L ^ 3 := by rw [hN34, hsqL]; ring
    have h8L3 : 8 * L ^ 3 ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 400 : ℝ) := by
      have h1 : 8 * L ^ 3 ≤ (2 : ℝ) ^ 22 * L ^ 21 := by
        have hpow : L ^ 3 ≤ L ^ 21 := pow_le_pow_right₀ hL_ge1 (by decide)
        calc 8 * L ^ 3 ≤ (2 : ℝ) ^ 22 * L ^ 3 :=
              mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ ≤ (2 : ℝ) ^ 22 * L ^ 21 := mul_le_mul_of_nonneg_left hpow (by positivity)
      exact h1.trans hpoly_dom
    calc
      _ ≤ (4 * (N : ℝ) ^ (3 / 4 : ℝ) * L ^ 3) * (2 * (N : ℝ) ^ (97 / 400 : ℝ)) :=
          mul_le_mul hpref hsη (Real.sqrt_nonneg _) (by positivity)
      _ = (8 * L ^ 3) * ((N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (97 / 400 : ℝ)) := by ring
      _ ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 400 : ℝ)) *
            ((N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (97 / 400 : ℝ)) :=
          mul_le_mul_of_nonneg_right h8L3 (by positivity)
      _ = (1 / 2 : ℝ) * (N : ℝ) ^ (199 / 200 : ℝ) := by
          rw [mul_assoc, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
          congr 2; norm_num
  -- Diagonal bound `≤ (1/2) * N^{199/200}`:
  have hdiag_hi :
      (∑ b ∈ subBVFineBoxes N,
        4 * Real.sqrt (E₀ : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) *
          Real.sqrt ((concreteU₂ N b : ℝ) * (1 + Real.log (concreteU₂ N b : ℝ)) ^ 3)) ≤
        (1 / 2 : ℝ) * (N : ℝ) ^ (199 / 200 : ℝ) := by
    have hsqrtE : Real.sqrt (E₀ : ℝ) ≤ (N : ℝ) ^ (5 / 100 : ℝ) := by
      rw [Real.sqrt_eq_rpow]
      calc (E₀ : ℝ) ^ (1 / 2 : ℝ)
          ≤ ((N : ℝ) ^ (10 / 100 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hE_rpow (by norm_num)
        _ = (N : ℝ) ^ (5 / 100 : ℝ) := by
            rw [← Real.rpow_mul hN_pos.le]; congr 1; norm_num
    have hper_diag : ∀ b ∈ subBVFineBoxes N,
        4 * Real.sqrt (E₀ : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) *
            Real.sqrt ((concreteU₂ N b : ℝ) * (1 + Real.log (concreteU₂ N b : ℝ)) ^ 3) ≤
          ((2 : ℝ) ^ 22 * L ^ 20 * (N : ℝ) ^ (-2 / 100 : ℝ)) *
            (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) := by
      intro b hb
      rcases hfine b hb with ⟨hU1_1, hU12, hUleN, hUlo, _, _, _, _, _, _, hdy, _⟩
      have hU2_pos : 1 ≤ concreteU₂ N b := hU1_1.trans hU12
      have h1logU_le : 1 + Real.log (concreteU₂ N b : ℝ) ≤ L := by
        have := Real.log_le_log (Nat.cast_pos.mpr hU2_pos) (Nat.cast_le.mpr hUleN)
        dsimp [L]; linarith
      have h1logU_3 : (1 + Real.log (concreteU₂ N b : ℝ)) ^ 3 ≤ L ^ 4 := by
        have hnn : 0 ≤ 1 + Real.log (concreteU₂ N b : ℝ) :=
          add_nonneg zero_le_one (Real.log_nonneg (Nat.one_le_cast.mpr hU2_pos))
        exact (pow_le_pow_left₀ hnn h1logU_le 3).trans (pow_le_pow_right₀ hL_ge1 (by decide))
      have hsqrtU : Real.sqrt (concreteU₂ N b : ℝ) ≤
          2 * (N : ℝ) ^ (-7 / 100 : ℝ) * (concreteU₂ N b : ℝ) := by
        have hlo_sqrt : (1 / 2 : ℝ) * (N : ℝ) ^ (7 / 100 : ℝ) ≤ Real.sqrt (concreteU₂ N b : ℝ) := by
          have h1 : (1 / 2 : ℝ) * (N : ℝ) ^ (7 / 100 : ℝ) =
              Real.sqrt ((1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ)) := by
            have hsq : ((1 / 2 : ℝ) * (N : ℝ) ^ (7 / 100 : ℝ)) ^ 2 =
                (1 / 4 : ℝ) * (N : ℝ) ^ (14 / 100 : ℝ) := by
              rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (7 / 100 : ℝ)) 2,
                ← Real.rpow_mul hN_pos.le]
              congr 1 <;> norm_num
            rw [← hsq, Real.sqrt_sq (by positivity)]
          rw [h1]; exact Real.sqrt_le_sqrt hUlo
        have hmul_self : Real.sqrt (concreteU₂ N b : ℝ) * Real.sqrt (concreteU₂ N b : ℝ) =
            (concreteU₂ N b : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)
        have hprod1 : ((1 / 2 : ℝ) * (N : ℝ) ^ (7 / 100 : ℝ)) * Real.sqrt (concreteU₂ N b : ℝ) ≤
            (concreteU₂ N b : ℝ) :=
          (mul_le_mul_of_nonneg_right hlo_sqrt (Real.sqrt_nonneg _)).trans_eq hmul_self
        have hm := mul_le_mul_of_nonneg_left hprod1
          (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ) ^ (-7 / 100 : ℝ))
        have hcancel : (2 * (N : ℝ) ^ (-7 / 100 : ℝ)) *
            (((1 / 2 : ℝ) * (N : ℝ) ^ (7 / 100 : ℝ)) * Real.sqrt (concreteU₂ N b : ℝ)) =
            Real.sqrt (concreteU₂ N b : ℝ) := by
          have hr : (N : ℝ) ^ (-7 / 100 : ℝ) * (N : ℝ) ^ (7 / 100 : ℝ) = 1 := by
            rw [← Real.rpow_add hN_pos]
            have : (-7 / 100 : ℝ) + (7 / 100 : ℝ) = 0 := by norm_num
            rw [this, Real.rpow_zero]
          linear_combination Real.sqrt (concreteU₂ N b : ℝ) * hr
        rwa [hcancel] at hm
      have hsqrt_prod :
          Real.sqrt ((concreteU₂ N b : ℝ) * (1 + Real.log (concreteU₂ N b : ℝ)) ^ 3) ≤
            2 * L ^ 2 * (N : ℝ) ^ (-7 / 100 : ℝ) * (concreteU₂ N b : ℝ) := by
        calc
          Real.sqrt ((concreteU₂ N b : ℝ) * (1 + Real.log (concreteU₂ N b : ℝ)) ^ 3)
              ≤ Real.sqrt ((concreteU₂ N b : ℝ) * L ^ 4) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h1logU_3 (Nat.cast_nonneg _))
          _ = Real.sqrt (concreteU₂ N b : ℝ) * L ^ 2 := by
                rw [Real.sqrt_mul (Nat.cast_nonneg _),
                  show L ^ 4 = (L ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
          _ ≤ (2 * (N : ℝ) ^ (-7 / 100 : ℝ) * (concreteU₂ N b : ℝ)) * L ^ 2 :=
                mul_le_mul_of_nonneg_right hsqrtU (by positivity)
          _ = 2 * L ^ 2 * (N : ℝ) ^ (-7 / 100 : ℝ) * (concreteU₂ N b : ℝ) := by ring
      calc
        4 * Real.sqrt (E₀ : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) *
            Real.sqrt ((concreteU₂ N b : ℝ) * (1 + Real.log (concreteU₂ N b : ℝ)) ^ 3)
            ≤ (4 * (N : ℝ) ^ (5 / 100 : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) *
                (2 * L ^ 2 * (N : ℝ) ^ (-7 / 100 : ℝ) * (concreteU₂ N b : ℝ)) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrtE (by norm_num))
                  (Nat.cast_nonneg _))
                hsqrt_prod (Real.sqrt_nonneg _) (by positivity)
        _ = (8 * L ^ 2 * ((N : ℝ) ^ (5 / 100 : ℝ) * (N : ℝ) ^ (-7 / 100 : ℝ))) *
              (concreteU₂ N b : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := by ring
        _ = (8 * L ^ 2 * (N : ℝ) ^ (-2 / 100 : ℝ)) *
              (concreteU₂ N b : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := by
              rw [← Real.rpow_add hN_pos]; congr 3; norm_num
        _ ≤ (8 * L ^ 2 * (N : ℝ) ^ (-2 / 100 : ℝ)) *
              ((2 : ℝ) ^ 19 * L ^ (2 * 9) * ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ)) *
              ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hdy (by positivity)) (Nat.cast_nonneg _)
        _ = ((2 : ℝ) ^ 22 * L ^ 20 * (N : ℝ) ^ (-2 / 100 : ℝ)) *
              (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) := by ring
    calc
      (∑ b ∈ subBVFineBoxes N,
        4 * Real.sqrt (E₀ : ℝ) * ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) *
          Real.sqrt ((concreteU₂ N b : ℝ) * (1 + Real.log (concreteU₂ N b : ℝ)) ^ 3))
          ≤ ∑ b ∈ subBVFineBoxes N,
              ((2 : ℝ) ^ 22 * L ^ 20 * (N : ℝ) ^ (-2 / 100 : ℝ)) *
                (((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                  ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ)) :=
            Finset.sum_le_sum hper_diag
      _ = ((2 : ℝ) ^ 22 * L ^ 20 * (N : ℝ) ^ (-2 / 100 : ℝ)) *
            ∑ b ∈ subBVFineBoxes N,
              ((concreteU₂ N b - concreteU₁ N b : ℕ) : ℝ) *
                ((concreteV₂ N b - concreteV₁ N b : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ ((2 : ℝ) ^ 22 * L ^ 20 * (N : ℝ) ^ (-2 / 100 : ℝ)) * ((N : ℝ) * L) :=
            mul_le_mul_of_nonneg_left hm1 (by positivity)
      _ = ((2 : ℝ) ^ 22 * L ^ 21) * ((N : ℝ) ^ (-2 / 100 : ℝ) * (N : ℝ)) := by ring
      _ ≤ ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 400 : ℝ)) * ((N : ℝ) ^ (-2 / 100 : ℝ) * (N : ℝ)) :=
            mul_le_mul_of_nonneg_right hpoly_dom (by positivity)
      _ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (199 / 200 : ℝ) := by
            have hr1 : ((1 / 2 : ℝ) * (N : ℝ) ^ (1 / 400 : ℝ)) *
                ((N : ℝ) ^ (-2 / 100 : ℝ) * (N : ℝ)) =
                (1 / 2 : ℝ) * (N : ℝ) ^ (393 / 400 : ℝ) := by
              nth_rw 3 [← Real.rpow_one (N : ℝ)]
              rw [mul_assoc, ← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
              congr 2; norm_num
            rw [hr1]
            exact mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hN1_r (by norm_num)) (by norm_num)
  linarith only [hmain_disp, hdiag_hi, hoff_hi]

/-- **Upgraded Master `TwinPrimeConjecture` Reduction Directly on the Single Bilinear `R₁ + R₂` Sum
(`crossingCollarR12BilinearSum`), Short-Modulus `-RegI₀`, and Maynard II Proposition 8.2 Box Bounds**:
Eliminates `R₀` (`= -RegI₀ - M₁`, with `M₁` discharged unconditionally), collapses `R₁ + R₂` into
the single `(M, r)` bilinear shifted-prime sum `crossingCollarR12BilinearSum` (with `R₂_diag`
discharged unconditionally in `O(N^{83/100}) = o(W)`), and discharges the top-band switched-triprime
convolution error `(J : ℝ) * ∑_b E_box_conv N b` directly from Maynard II Proposition 8.2's
local-scale polylogarithmic bound `maynardIIBoxPolylogBound C_M2 41 N b` along a single common
infinite subsequence `∃ᶠ N : ℕ in Filter.atTop`. -/
theorem twinPrimeConjecture_of_bilinearR1R2_maynardIIProp82_and_twoPointMeanSquare
    {C₂ C_BV C_ms C_M2 θ_switch ε : ℝ} (J : ℕ)
    (hC₂ : 0 < C₂) (hCBV : 0 ≤ C_BV) (hCms : 0 ≤ C_ms) (hCM2 : 0 ≤ C_M2)
    (hθ : 54 / 100 ≤ θ_switch - ε) (hθ_hi : θ_switch ≤ 545 / 1000)
    (hε_pos : 0 < ε) (hε_hi : ε ≤ 1 / 1000)
    (M_BV : ℕ → ℕ → ℝ)
    (hM_nn : ∀ X d : ℕ, 0 ≤ M_BV X d)
    (hM_ap : ∀ X A d r : ℕ, 1 ≤ d →
      ∀ K ∈ Finset.Ioc A X,
        |∑ k ∈ apIoc A K d r, (liouvilleSign k : ℝ)| ≤ M_BV X d)
    (hbv_liouville : ∀ᶠ X : ℕ in Filter.atTop,
      (∑ d ∈ (Finset.Icc 1 X).filter (fun d => d ^ 3 ≤ X), M_BV X d) ≤
        C_BV * (X : ℝ) / (Real.log (X : ℝ)) ^ 4)
    (D_switch : ℕ → ℕ) (lamPlus : ℕ → ℕ → ℝ)
    (E_disc E_switch_main : ℕ → ℝ)
    (hfreq : ∃ᶠ N : ℕ in Filter.atTop,
      (N : ℝ) ^ (θ_switch - ε) ≤ (D_switch N : ℝ) ∧
      (D_switch N : ℝ) ≤ (N : ℝ) ^ θ_switch ∧
      IsOddSplitWellFactorable J (D_switch N : ℝ) (lamPlus N) ∧
      (∀ n : ℕ, 1 ≤ n →
        0 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ n then lamPlus N d else 0) ∧
      (∀ p : ℕ, Nat.Prime p → ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ < p →
        1 ≤ ∑ d ∈ Finset.Icc 1 (D_switch N), if d ∣ p then lamPlus N d else 0) ∧
      ((pascadiBuchstabDensity (27 / 100) - 4 * ε) * twinSieveScale C₂ N - E_disc N) ≤
        ((siftedTwinCandidates ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N).card : ℝ) ∧
      (∑ d ∈ Finset.Icc 1 (D_switch N),
        lamPlus N d *
          ∑ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
              ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
            triprimeShortPrimeMainTerm ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d) ≤
        (2 / (θ_switch - ε)) *
          (triprimeSimpsonAntideriv (1 / 3) - triprimeSimpsonAntideriv (27 / 100)) *
          twinSieveScale C₂ N + E_switch_main N ∧
      (∀ b ∈ triprimeTopBandBoxes ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N,
        ∀ α β : ℕ → ℝ,
          IsOddBoundedConvolution
            (topBandMaynardSplitQ₁ ε N b)
            (topBandMaynardSplitQ₂ θ_switch ε N b) α β →
          |∑ d ∈ Finset.Icc 1 ⌊(N : ℝ) ^ θ_switch⌋₊,
            (∑ mn ∈ d.divisorsAntidiagonal, α mn.1 * β mn.2) *
              triprimeShortPrimeDiscrepancy ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N b d| ≤
            maynardIIBoxPolylogBound C_M2 41 N b) ∧
      weightedLongInnerTwoPointSqSum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N) N ≤
        C_ms * (N : ℝ) / (1 + Real.log (N : ℝ)) ^ 21 ∧
      (crossingCollarR12BilinearSum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 3 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N -
        regimeIShiftedPrimeSlice 0 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * E_switch_main N) ≤
        (1 / 1000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  have hr27 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ)) Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hev_z3 : ∀ᶠ N : ℕ in Filter.atTop, 3 ≤ ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ :=
    (hr27.eventually_ge_atTop 3).mono fun _ h => Nat.le_floor h
  have hev_diag := eventually_abs_crossingCollarR2DiagSum_lt_twinSieveScale
    (C₂ := C₂) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num)
  have hev_m1 := eventually_crossingCollarMOnePrimeSum_lt
    (C₂ := C₂) (ε₀ := (1 / 4000 : ℝ)) hC₂ (by norm_num)
  have hev_m2 := eventually_sum_triprimeTopBandBoxes_maynardIIPolylog_lt_twinSieveScale
    (C₂ := C₂) (C_M2 := C_M2) (ε₀ := (1 / 4000 : ℝ)) J (le_refl 41) hC₂ hCM2 (by norm_num)
  refine twinPrimeConjecture_of_splitWellFactorable_twoPointMeanSquare_and_roughPartSlices
    J hC₂ hCBV hCms hθ hθ_hi hε_pos hε_hi
    M_BV hM_nn hM_ap hbv_liouville D_switch lamPlus E_disc E_switch_main
    (maynardIIBoxPolylogBound C_M2 41) ?_
  refine (hfreq.and_eventually (hev_z3.and (hev_diag.and (hev_m1.and hev_m2)))).mono ?_
  rintro N ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hbilin⟩, hz3, hdiag_lt, ⟨hm1_nn, _⟩, hm2_lt⟩
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, ?_⟩
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (10 / 100) N
  have hE1 : 1 ≤ E₀ := one_le_R_scale (10 / 100) N
  have hz2 : 2 ≤ z := by omega
  have h0_dual := crossingCollarRoughPartSlice_zero_duality z hE1 hz2 N
  have h12_col := crossingCollarR1AddR2_eq_bilinear_add_diag hz3 hE1 hz2 N
  have hdiag_hi : crossingCollarR2DiagSum z E₀ z N ≤ (1 / 4000 : ℝ) * twinSieveScale C₂ N :=
    (le_abs_self _).trans hdiag_lt.le
  have hW_nn : 0 ≤ twinSieveScale C₂ N := by
    unfold twinSieveScale
    exact div_nonneg (by positivity) (sq_nonneg _)
  linarith only [hbilin, h0_dual, h12_col, hdiag_hi, hm1_nn, hm2_lt.le, hW_nn]

/-- **Pascadi Theorem 5.4 (`arXiv:2505.00653`, p. 28) Factorized-Modulus `(p₁, c)` Linear-Sieve
Transfer to `siftedTwinCandidates` and `E_disc`**:
Combining the exact 1-step Buchstab collar identity `siftedTwinCandidates_card_eq_base_sub_collar`
(`2 ≤ z₀ ≤ z`) with a base lower-bound sieve weight `lamMinus` on `[1, D₀]` and, for each collar
prime `p₁ ∈ [z₀, z)`, a non-negative upper-bound sieve weight `lamCollar p₁` on `[1, C_collar p₁]`
(producing factorized moduli `d = p₁ * c`, where `two_mul_le_pascadiWellExp` ensures `p₁^2 ≤
N^{ϑ(t₁)}` across `[1/7, 27/100]`), derives `|siftedTwinCandidates z D N| ≥ Main - E_disc` with
`E_disc = |BaseDisc| + ∑_{p₁ ∈ [z₀, z)} |CollarDisc(p₁)|`. -/
theorem siftedTwinCandidates_ge_of_baseLower_and_collarUpperSieve
    {z₀ z D N D₀ : ℕ} (hz₀ : 2 ≤ z₀) (hzz : z₀ ≤ z)
    (lamMinus : ℕ → ℝ) (C_collar : ℕ → ℕ) (lamCollar : ℕ → ℕ → ℝ)
    (hlow : ∀ p ∈ (Finset.Ioc D N).filter Nat.Prime,
      (∑ d ∈ Finset.Icc 1 D₀, if d ∣ (p + 2) then lamMinus d else 0) ≤
        if IsRough z₀ (p + 2) then (1 : ℝ) else 0)
    (hhigh_nn : ∀ p₁ ∈ (Finset.Ico z₀ z).filter Nat.Prime,
      ∀ p ∈ (Finset.Ioc D N).filter Nat.Prime,
        (0 : ℝ) ≤ ∑ c ∈ Finset.Icc 1 (C_collar p₁),
          if p₁ * c ∣ (p + 2) then lamCollar p₁ c else 0)
    (hhigh_one : ∀ p₁ ∈ (Finset.Ico z₀ z).filter Nat.Prime,
      ∀ p ∈ siftedTwinPrimeCollarSlice p₁ D N,
        (1 : ℝ) ≤ ∑ c ∈ Finset.Icc 1 (C_collar p₁),
          if p₁ * c ∣ (p + 2) then lamCollar p₁ c else 0)
    (M_base : ℕ → ℝ) (M_collar : ℕ → ℕ → ℝ) :
    ((∑ d ∈ Finset.Icc 1 D₀, lamMinus d * M_base d) -
      ∑ p₁ ∈ (Finset.Ico z₀ z).filter Nat.Prime,
        ∑ c ∈ Finset.Icc 1 (C_collar p₁), lamCollar p₁ c * M_collar p₁ c) -
    (|(∑ d ∈ Finset.Icc 1 D₀,
        lamMinus d *
          ((((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ d ∣ (p + 2))).card : ℝ) - M_base d))| +
      ∑ p₁ ∈ (Finset.Ico z₀ z).filter Nat.Prime,
        |∑ c ∈ Finset.Icc 1 (C_collar p₁),
          lamCollar p₁ c *
            ((((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ) -
              M_collar p₁ c)|) ≤
      ((siftedTwinCandidates z D N).card : ℝ) := by
  let P_win := (Finset.Ioc D N).filter Nat.Prime
  have hbuch : ((siftedTwinCandidates z D N).card : ℝ) +
      ∑ p₁ ∈ (Finset.Ico z₀ z).filter Nat.Prime,
        ((siftedTwinPrimeCollarSlice p₁ D N).card : ℝ) =
      ((siftedTwinCandidates z₀ D N).card : ℝ) := by
    exact_mod_cast siftedTwinCandidates_card_eq_base_sub_collar hz₀ hzz D N
  -- Base lower bound:
  have hbase_le :
      (∑ d ∈ Finset.Icc 1 D₀,
        lamMinus d * (((P_win.filter (fun p => d ∣ (p + 2))).card : ℝ))) ≤
      ((siftedTwinCandidates z₀ D N).card : ℝ) := by
    have h1 : (∑ d ∈ Finset.Icc 1 D₀,
        lamMinus d * (((P_win.filter (fun p => d ∣ (p + 2))).card : ℝ))) =
        ∑ p ∈ P_win, ∑ d ∈ Finset.Icc 1 D₀, if d ∣ (p + 2) then lamMinus d else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter]
      simp [mul_comm]
    have h2 : (∑ p ∈ P_win, if IsRough z₀ (p + 2) then (1 : ℝ) else 0) =
        ((siftedTwinCandidates z₀ D N).card : ℝ) := by
      rw [← Finset.sum_filter]
      have hset : P_win.filter (fun p => IsRough z₀ (p + 2)) = siftedTwinCandidates z₀ D N := by
        ext p; simp only [P_win, siftedTwinCandidates, Finset.mem_filter]; tauto
      rw [hset]; simp
    rw [h1, ← h2]
    exact Finset.sum_le_sum hlow
  -- Collar upper bound for each `p₁`:
  have hcollar_le : ∀ p₁ ∈ (Finset.Ico z₀ z).filter Nat.Prime,
      ((siftedTwinPrimeCollarSlice p₁ D N).card : ℝ) ≤
        ∑ c ∈ Finset.Icc 1 (C_collar p₁),
          lamCollar p₁ c * (((P_win.filter (fun p => p₁ * c ∣ (p + 2))).card : ℝ)) := by
    intro p₁ hp₁
    have hsub : siftedTwinPrimeCollarSlice p₁ D N ⊆ P_win := by
      intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp_ioc, hpr, _⟩
      exact Finset.mem_filter.mpr ⟨hp_ioc, hpr⟩
    have h1 : ((siftedTwinPrimeCollarSlice p₁ D N).card : ℝ) ≤
        ∑ p ∈ siftedTwinPrimeCollarSlice p₁ D N,
          ∑ c ∈ Finset.Icc 1 (C_collar p₁),
            if p₁ * c ∣ (p + 2) then lamCollar p₁ c else 0 := by
      calc ((siftedTwinPrimeCollarSlice p₁ D N).card : ℝ)
          = ∑ _p ∈ siftedTwinPrimeCollarSlice p₁ D N, (1 : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum (hhigh_one p₁ hp₁)
    have h2 : (∑ p ∈ siftedTwinPrimeCollarSlice p₁ D N,
        ∑ c ∈ Finset.Icc 1 (C_collar p₁),
          if p₁ * c ∣ (p + 2) then lamCollar p₁ c else 0) ≤
        ∑ p ∈ P_win,
          ∑ c ∈ Finset.Icc 1 (C_collar p₁),
            if p₁ * c ∣ (p + 2) then lamCollar p₁ c else 0 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hpP _ => hhigh_nn p₁ hp₁ p hpP
    have h3 : (∑ p ∈ P_win,
        ∑ c ∈ Finset.Icc 1 (C_collar p₁),
          if p₁ * c ∣ (p + 2) then lamCollar p₁ c else 0) =
        ∑ c ∈ Finset.Icc 1 (C_collar p₁),
          lamCollar p₁ c * (((P_win.filter (fun p => p₁ * c ∣ (p + 2))).card : ℝ)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← Finset.sum_filter]
      simp [mul_comm]
    exact (h1.trans h2).trans_eq h3
  have hsum_collar := Finset.sum_le_sum hcollar_le
  -- Match `P_win.filter (fun p => ... ∣ (p + 2))` with `(Finset.Ioc D N).filter (fun p => p.Prime ∧ ...)`:
  have hbase_filt : ∀ d : ℕ,
      P_win.filter (fun p => d ∣ (p + 2)) =
        (Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ d ∣ (p + 2)) := by
    intro d; ext p; simp only [P_win, Finset.mem_filter]; tauto
  simp_rw [hbase_filt] at hbase_le hsum_collar
  have hbase_id :
      (∑ d ∈ Finset.Icc 1 D₀,
        lamMinus d *
          (((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ d ∣ (p + 2))).card : ℝ)) =
      (∑ d ∈ Finset.Icc 1 D₀, lamMinus d * M_base d) +
      (∑ d ∈ Finset.Icc 1 D₀,
        lamMinus d *
          ((((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ d ∣ (p + 2))).card : ℝ) - M_base d)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hbase_abs := neg_abs_le
    (∑ d ∈ Finset.Icc 1 D₀,
      lamMinus d *
        ((((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ d ∣ (p + 2))).card : ℝ) - M_base d))
  have hcol_pt : ∀ p₁ ∈ (Finset.Ico z₀ z).filter Nat.Prime,
      (∑ c ∈ Finset.Icc 1 (C_collar p₁),
        lamCollar p₁ c *
          (((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ)) ≤
      (∑ c ∈ Finset.Icc 1 (C_collar p₁), lamCollar p₁ c * M_collar p₁ c) +
      |∑ c ∈ Finset.Icc 1 (C_collar p₁),
        lamCollar p₁ c *
          ((((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ) -
            M_collar p₁ c)| := by
    intro p₁ _
    have hid :
        (∑ c ∈ Finset.Icc 1 (C_collar p₁),
          lamCollar p₁ c *
            (((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ)) =
        (∑ c ∈ Finset.Icc 1 (C_collar p₁), lamCollar p₁ c * M_collar p₁ c) +
        (∑ c ∈ Finset.Icc 1 (C_collar p₁),
          lamCollar p₁ c *
            ((((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ) -
              M_collar p₁ c)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => by ring
    have habs := le_abs_self
      (∑ c ∈ Finset.Icc 1 (C_collar p₁),
        lamCollar p₁ c *
          ((((Finset.Ioc D N).filter (fun p => Nat.Prime p ∧ p₁ * c ∣ (p + 2))).card : ℝ) -
            M_collar p₁ c))
    linarith only [hid, habs]
  have hcol_sum2 := Finset.sum_le_sum hcol_pt
  rw [Finset.sum_add_distrib] at hcol_sum2
  linarith only [hbuch, hbase_le, hbase_id, hbase_abs, hsum_collar, hcol_sum2]

end TruthMines.TwinPrimeParityBarrier
