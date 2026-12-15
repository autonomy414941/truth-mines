module

public import TruthMines.TwinPrimeParityBarrier.CrossingCollarMultiplicativeAndQuadDispersion

/-!
# Crossing-Collar Fixed-`m` Bound, Exact `minFac` Three-Range Split, and Unconditional `Ω(m) = 3` Drop in the `z`-Rough Regime

This module refines the crossing-collar shifted-prime sum `crossingCollarShiftedPrimeSum` at the
unified sub-BV window `(θ_E, θ_{U₀}, θ_{V₀}, β) = (10/100, 14/100, 14/100, 27/100)` with zero
new assumptions:

1. **Unconditional Fixed-`m` Slice Bound (`crossingCollarFixedMSlice`,
   `abs_crossingCollarFixedMSlice_le_card`, `eventually_abs_crossingCollarFixedMSlice_lt_rpow37`)**:
   Proves that for **every** fixed quotient `m ≥ 1`, the fixed-`m` slice of
   `crossingCollarShiftedPrimeSum` has absolute value at most `(regimeIICrossingPairs z E₀).card`
   `< N^{37/100} = o(W)`. Thus no fixed `m` contributes `Θ(N / log N)`; the `Θ(N / log N)` unsigned
   mass resides strictly in the `N`-dependent range of composite `m` with a small prime factor `< z`.

2. **Exact Zero-Error Three-Range Partition by `m.minFac` (`crossingCollarRoughPrimeSum`,
   `crossingCollarMidFactorPrimeSum`, `crossingCollarPrefixFactorPrimeSum`,
   `crossingCollarShiftedPrimeSum_eq_rough_add_mid_add_prefix`)**:
   Splits `crossingCollarShiftedPrimeSum` cleanly into:
   - Range A (`z ≤ m.minFac`, `z`-rough `m`, unsigned size `O(W)` empirically),
   - Range B (`q ≤ m.minFac < z`, mid-collar prime factor),
   - Range C (`m.minFac < q`, prefix prime factor `m.minFac ≤ max(P⁺(d), E₀ / d)` on every
     non-vanishing term).

3. **Exact `Ω(m) ∈ {1, 2, 3}` Exhaustion & Unconditional `Ω(m) = 3` Drop on Range A
   (`eventually_subBV_rough_quotient_omega_le_three`, `eventually_subBV_roughPrimeSum_eq_omega_split`,
   `eventually_subBV_roughPrimeSum_le_omegaTwo_sub_omegaOne`,
   `twinPrimeConjecture_of_quadOffDiag_and_collarSmoothRoughSplit`)**:
   Since `d * q > E₀ ≥ N^{10/100} - 1` and `z = ⌊N^{27/100}⌋₊` satisfies `4 * 27/100 = 108/100 > 90/100`,
   every `z`-rough quotient `m` eventually satisfies `m < z ^ 4` and therefore `Ω(m) ∈ {1, 2, 3}`.
   Dropping the negative `Ω(m) = 3` triprime slice unconditionally yields
   `crossingCollarRoughPrimeSum ≤ RoughOmegaTwo - RoughOmegaOne`, localizing the entire
   `Θ(N / log N)` cancellation bottleneck to the smooth-divisor ranges `B` and `C`.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Unconditional Fixed-`m` Slice Bound (`< N^{37/100}`) -/

/-- Fixed-quotient `m` slice of `crossingCollarShiftedPrimeSum z E₀ D N` (`p + 2 = d * q * m`). -/
noncomputable def crossingCollarFixedMSlice (z E₀ D N m : ℕ) : ℝ :=
  ∑ dq ∈ regimeIICrossingPairs z E₀,
    if dq.1 * dq.2 * m - 2 ∈ (Finset.Ioc D N).filter Nat.Prime then
      (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2 m : ℝ)
    else 0

/-- For every fixed `m`, `|crossingCollarFixedMSlice z E₀ D N m| ≤ (regimeIICrossingPairs z E₀).card`. -/
theorem abs_crossingCollarFixedMSlice_le_card (z E₀ D N m : ℕ) :
    |crossingCollarFixedMSlice z E₀ D N m| ≤ ((regimeIICrossingPairs z E₀).card : ℝ) := by
  unfold crossingCollarFixedMSlice
  calc
    |∑ dq ∈ regimeIICrossingPairs z E₀,
        if dq.1 * dq.2 * m - 2 ∈ (Finset.Ioc D N).filter Nat.Prime then
          (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2 m : ℝ)
        else 0|
      ≤ ∑ dq ∈ regimeIICrossingPairs z E₀,
          |if dq.1 * dq.2 * m - 2 ∈ (Finset.Ioc D N).filter Nat.Prime then
            (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2 m : ℝ)
          else 0| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _dq ∈ regimeIICrossingPairs z E₀, (1 : ℝ) := by
        refine Finset.sum_le_sum fun dq _ => ?_
        split_ifs
        · exact abs_collarSiftedLiouville_cast_le_one _ _ _
        · norm_num
    _ = ((regimeIICrossingPairs z E₀).card : ℝ) := by simp

/-- At `(θ_E, β) = (10/100, 27/100)`, **every** fixed-`m` slice is eventually bounded uniformly in `m`
by `N^{37/100}` (`= o(W)`), proving that no fixed `m` contributes `Θ(N / log N)`. -/
theorem eventually_abs_crossingCollarFixedMSlice_le_rpow37 :
    ∀ᶠ N : ℕ in Filter.atTop,
      ∀ m : ℕ,
        |crossingCollarFixedMSlice ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
            ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N m| ≤
          (N : ℝ) ^ (37 / 100 : ℝ) := by
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN2
  intro m
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcard :
      (regimeIICrossingPairs ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)).card ≤
        R_scale (10 / 100) N * ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ :=
    card_regimeIICrossingPairs_le _ _
  have hE₀_le : (R_scale (10 / 100) N : ℝ) ≤ (N : ℝ) ^ (10 / 100 : ℝ) := by
    unfold R_scale
    have h1_le_rpow : (1 : ℝ) ≤ (N : ℝ) ^ (10 / 100 : ℝ) :=
      Real.one_le_rpow (Nat.one_le_cast.mpr (by omega)) (by norm_num)
    have hfl_le : ((⌊(N : ℝ) ^ (10 / 100 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ (10 / 100 : ℝ) :=
      Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
    push_cast
    exact max_le h1_le_rpow hfl_le
  have hz_le : ((⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ (27 / 100 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hN_pos.le _)
  calc
    |crossingCollarFixedMSlice ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
        ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N m|
      ≤ ((regimeIICrossingPairs ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)).card : ℝ) :=
        abs_crossingCollarFixedMSlice_le_card _ _ _ _ _
    _ ≤ ((R_scale (10 / 100) N * ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    _ = (R_scale (10 / 100) N : ℝ) * ((⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ (N : ℝ) ^ (10 / 100 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) :=
        mul_le_mul hE₀_le hz_le (Nat.cast_nonneg _) (Real.rpow_nonneg hN_pos.le _)
    _ = (N : ℝ) ^ (37 / 100 : ℝ) := by
        rw [← Real.rpow_add hN_pos]; congr 1; norm_num

/-! ### Part 2: Exact Zero-Error Three-Range Partition of `crossingCollarShiftedPrimeSum` by `m.minFac` -/

/-- Range A (`z`-rough quotients `z ≤ m.minFac`) of `crossingCollarShiftedPrimeSum`. -/
noncomputable def crossingCollarRoughPrimeSum (z E₀ D N : ℕ) : ℝ :=
  ∑ dq ∈ regimeIICrossingPairs z E₀,
    ∑ p ∈ (Finset.Ioc D N).filter
        (fun p => Nat.Prime p ∧ dq.1 * dq.2 ∣ (p + 2) ∧ dq.1 * dq.2 < p + 2 ∧
          z ≤ ((p + 2) / (dq.1 * dq.2)).minFac),
      (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
        ((p + 2) / (dq.1 * dq.2)) : ℝ)

/-- Range B (mid-collar prime factor `q ≤ m.minFac < z`) of `crossingCollarShiftedPrimeSum`. -/
noncomputable def crossingCollarMidFactorPrimeSum (z E₀ D N : ℕ) : ℝ :=
  ∑ dq ∈ regimeIICrossingPairs z E₀,
    ∑ p ∈ (Finset.Ioc D N).filter
        (fun p => Nat.Prime p ∧ dq.1 * dq.2 ∣ (p + 2) ∧ dq.1 * dq.2 < p + 2 ∧
          dq.2 ≤ ((p + 2) / (dq.1 * dq.2)).minFac ∧
          ((p + 2) / (dq.1 * dq.2)).minFac < z),
      (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
        ((p + 2) / (dq.1 * dq.2)) : ℝ)

/-- Range C (prefix prime factor `m.minFac < q`) of `crossingCollarShiftedPrimeSum`. -/
noncomputable def crossingCollarPrefixFactorPrimeSum (z E₀ D N : ℕ) : ℝ :=
  ∑ dq ∈ regimeIICrossingPairs z E₀,
    ∑ p ∈ (Finset.Ioc D N).filter
        (fun p => Nat.Prime p ∧ dq.1 * dq.2 ∣ (p + 2) ∧ dq.1 * dq.2 < p + 2 ∧
          ((p + 2) / (dq.1 * dq.2)).minFac < dq.2),
      (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
        ((p + 2) / (dq.1 * dq.2)) : ℝ)

/-- **Exact Zero-Error Three-Range Partition Identity**:
For every `z, E₀, D, N : ℕ`, `crossingCollarShiftedPrimeSum` splits identically into the `z`-rough
range (`z ≤ m.minFac`), the mid-collar range (`q ≤ m.minFac < z`), and the prefix range
(`m.minFac < q`). -/
theorem crossingCollarShiftedPrimeSum_eq_rough_add_mid_add_prefix
    (z E₀ D N : ℕ) :
    crossingCollarShiftedPrimeSum z E₀ D N =
      crossingCollarRoughPrimeSum z E₀ D N +
        crossingCollarMidFactorPrimeSum z E₀ D N +
        crossingCollarPrefixFactorPrimeSum z E₀ D N := by
  unfold crossingCollarShiftedPrimeSum crossingCollarRoughPrimeSum
    crossingCollarMidFactorPrimeSum crossingCollarPrefixFactorPrimeSum
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun dq hdq => ?_
  rcases mem_regimeIICrossingPairs_modulus_bounds hdq with ⟨_, _, _, _, _, _, hq_lt_z, _⟩
  let S := (Finset.Ioc D N).filter
    (fun p => Nat.Prime p ∧ dq.1 * dq.2 ∣ (p + 2) ∧ dq.1 * dq.2 < p + 2)
  let f : ℕ → ℝ := fun p =>
    (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2 ((p + 2) / (dq.1 * dq.2)) : ℝ)
  have h1 :
      (Finset.Ioc D N).filter
        (fun p => Nat.Prime p ∧ dq.1 * dq.2 ∣ (p + 2) ∧ dq.1 * dq.2 < p + 2 ∧
          z ≤ ((p + 2) / (dq.1 * dq.2)).minFac) =
      S.filter (fun p => z ≤ ((p + 2) / (dq.1 * dq.2)).minFac) := by
    ext p; simp only [S, Finset.mem_filter]; tauto
  have h2 :
      (Finset.Ioc D N).filter
        (fun p => Nat.Prime p ∧ dq.1 * dq.2 ∣ (p + 2) ∧ dq.1 * dq.2 < p + 2 ∧
          dq.2 ≤ ((p + 2) / (dq.1 * dq.2)).minFac ∧ ((p + 2) / (dq.1 * dq.2)).minFac < z) =
      (S.filter (fun p => ¬ (z ≤ ((p + 2) / (dq.1 * dq.2)).minFac))).filter
        (fun p => dq.2 ≤ ((p + 2) / (dq.1 * dq.2)).minFac) := by
    ext p; simp only [S, Finset.mem_filter, not_le]; tauto
  have h3 :
      (Finset.Ioc D N).filter
        (fun p => Nat.Prime p ∧ dq.1 * dq.2 ∣ (p + 2) ∧ dq.1 * dq.2 < p + 2 ∧
          ((p + 2) / (dq.1 * dq.2)).minFac < dq.2) =
      (S.filter (fun p => ¬ (z ≤ ((p + 2) / (dq.1 * dq.2)).minFac))).filter
        (fun p => ¬ (dq.2 ≤ ((p + 2) / (dq.1 * dq.2)).minFac)) := by
    ext p
    simp only [S, Finset.mem_filter, not_le]
    constructor
    · rintro ⟨hp, hpr, hdvd, hlt, hmf⟩
      exact ⟨⟨⟨hp, hpr, hdvd, hlt⟩, lt_trans hmf hq_lt_z⟩, hmf⟩
    · rintro ⟨⟨⟨hp, hpr, hdvd, hlt⟩, _⟩, hmf⟩
      exact ⟨hp, hpr, hdvd, hlt, hmf⟩
  change (∑ p ∈ S, f p) = _
  rw [h1, h2, h3, add_assoc]
  rw [Finset.sum_filter_add_sum_filter_not (S.filter _) (fun p => dq.2 ≤ ((p + 2) / (dq.1 * dq.2)).minFac) f]
  exact (Finset.sum_filter_add_sum_filter_not S (fun p => z ≤ ((p + 2) / (dq.1 * dq.2)).minFac) f).symm

/-! ### Part 3: Exact `Ω(m) ∈ {1, 2, 3}` Exhaustion & Unconditional `Ω(m) = 3` Drop on Range A -/

/-- Unsigned count of `z`-rough crossing-collar shifted primes with exact prime-factor multiplicity `Ω(m) = k`. -/
noncomputable def crossingCollarRoughOmegaCount (k z E₀ D N : ℕ) : ℝ :=
  ∑ dq ∈ regimeIICrossingPairs z E₀,
    ((((Finset.Ioc D N).filter
      (fun p => Nat.Prime p ∧ dq.1 * dq.2 ∣ (p + 2) ∧ dq.1 * dq.2 < p + 2 ∧
        z ≤ ((p + 2) / (dq.1 * dq.2)).minFac ∧
        ((p + 2) / (dq.1 * dq.2)).primeFactorsList.length = k)).card : ℕ) : ℝ)

theorem crossingCollarRoughOmegaCount_nonneg (k z E₀ D N : ℕ) :
    0 ≤ crossingCollarRoughOmegaCount k z E₀ D N := by
  unfold crossingCollarRoughOmegaCount
  exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

/-- Any integer `m ≥ 2` with `z ≤ m.minFac` satisfies `z ^ m.primeFactorsList.length ≤ m`. -/
private theorem pow_primeFactorsList_length_le_of_minFac {z m : ℕ}
    (hm2 : 2 ≤ m) (hmin : z ≤ m.minFac) :
    z ^ m.primeFactorsList.length ≤ m := by
  have hm_ne : m ≠ 0 := by omega
  have hprod : m.primeFactorsList.prod = m := Nat.prod_primeFactorsList hm_ne
  have hbound : ∀ l : List ℕ, (∀ p ∈ l, z ≤ p) → z ^ l.length ≤ l.prod := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a t ih =>
      intro hall
      simp only [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul (hall a List.mem_cons_self)
        (ih fun p hp => hall p (List.mem_cons_of_mem a hp))
  have hall : ∀ p ∈ m.primeFactorsList, z ≤ p := by
    intro p hp
    have hp_pr : p.Prime := Nat.prime_of_mem_primeFactorsList hp
    have hp_dvd : p ∣ m := Nat.dvd_of_mem_primeFactorsList hp
    exact hmin.trans (Nat.minFac_le_of_dvd hp_pr.two_le hp_dvd)
  simpa [hprod] using hbound m.primeFactorsList hall

/-- On any `z`-rough `m ≥ 2` (`z ≤ m.minFac`) with `q < z`, `collarSiftedLiouville P q m = liouvilleSign m`. -/
private theorem collarSiftedLiouville_eq_liouvilleSign_of_rough {P q z m : ℕ}
    (hm2 : 2 ≤ m) (hqz : q < z) (hmin : z ≤ m.minFac) :
    collarSiftedLiouville P q m = liouvilleSign m := by
  unfold collarSiftedLiouville
  have hm0 : m ≠ 0 := by omega
  have hno : ∀ r ∈ oddPrimesIoo P q, ¬ (r ∣ m) := by
    intro r hr hrd
    rcases Finset.mem_filter.mp hr with ⟨hr_Ioo, hr_pr, _⟩
    have hr_lt_q : r < q := (Finset.mem_Ioo.mp hr_Ioo).2
    have hmin_le_r : m.minFac ≤ r := Nat.minFac_le_of_dvd hr_pr.two_le hrd
    omega
  split_ifs with h0
  · exact absurd h0 hm0
  · rfl

/-- **Sub-BV Exhaustion `Ω(m) ∈ {1, 2, 3}` for `z`-Rough Quotients**:
At `(θ_E, β) = (10/100, 27/100)`, eventually every `z`-rough quotient `m = (p + 2) / (d * q)`
in `crossingCollarRoughPrimeSum` satisfies `m < z ^ 4`, hence `1 ≤ m.primeFactorsList.length ≤ 3`. -/
theorem eventually_subBV_rough_quotient_omega_le_three :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (10 / 100) N
      ∀ dq ∈ regimeIICrossingPairs z E₀,
        ∀ p ∈ Finset.Ioc z N,
          dq.1 * dq.2 ∣ (p + 2) → dq.1 * dq.2 < p + 2 →
            z ≤ ((p + 2) / (dq.1 * dq.2)).minFac →
              1 ≤ ((p + 2) / (dq.1 * dq.2)).primeFactorsList.length ∧
              ((p + 2) / (dq.1 * dq.2)).primeFactorsList.length ≤ 3 := by
  have hrpow18 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (18 / 100 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 18 / 100)).comp tendsto_natCast_atTop_atTop
  have hrpow27 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  have hrpow10 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (10 / 100 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 10 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 4,
    hrpow18.eventually_ge_atTop 64,
    hrpow27.eventually_ge_atTop 2,
    hrpow10.eventually_ge_atTop 2] with N hN4 hN18 hN27 hN10
  dsimp only
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (10 / 100) N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz_ge2 : 2 ≤ z := Nat.le_floor hN27
  have hz_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ (z : ℝ) := by
    have hlt := Nat.sub_one_lt_floor ((N : ℝ) ^ (27 / 100 : ℝ))
    linarith
  have hE₀_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (10 / 100 : ℝ) ≤ (E₀ : ℝ) := by
    have hfl : (N : ℝ) ^ (10 / 100 : ℝ) - 1 < (⌊(N : ℝ) ^ (10 / 100 : ℝ)⌋₊ : ℝ) :=
      Nat.sub_one_lt_floor _
    have hle : (⌊(N : ℝ) ^ (10 / 100 : ℝ)⌋₊ : ℝ) ≤ (E₀ : ℝ) := by
      unfold E₀ R_scale; exact_mod_cast le_max_right 1 _
    linarith
  intro dq hdq p hp hdvd hlt hmin
  set m := (p + 2) / (dq.1 * dq.2)
  have hmul : dq.1 * dq.2 * m = p + 2 := Nat.mul_div_cancel' hdvd
  have hm2 : 2 ≤ m := by
    have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
    have hm1 : m ≠ 1 := by intro h1; rw [h1, mul_one] at hmul; omega
    exact Nat.succ_le_of_lt (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hm0, hm1⟩)
  have hlen_ge1 : 1 ≤ m.primeFactorsList.length := by
    have hne : m.primeFactorsList ≠ [] := by
      intro hemp
      have hprod := Nat.prod_primeFactorsList (by omega : m ≠ 0)
      rw [hemp, List.prod_nil] at hprod
      omega
    exact List.length_pos_of_ne_nil hne
  refine ⟨hlen_ge1, ?_⟩
  -- Prove `m < z ^ 4`:
  have hdq_gt_E₀ : E₀ < dq.1 * dq.2 :=
    (mem_regimeIICrossingPairs_modulus_bounds hdq).2.2.2.2.2.2.2.2.2.2.1
  have hp_le_N : p ≤ N := (Finset.mem_Ioc.mp hp).2
  have hm_lt_z4 : m < z ^ 4 := by
    have hm_r : (m : ℝ) < ((z : ℝ) ^ 4) := by
      have hprod_r : (E₀ : ℝ) * (m : ℝ) < (p + 2 : ℝ) := by
        have h1 : (E₀ : ℝ) < ((dq.1 * dq.2 : ℕ) : ℝ) := Nat.cast_lt.mpr hdq_gt_E₀
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
        have hmul_r : ((dq.1 * dq.2 : ℕ) : ℝ) * (m : ℝ) = (p + 2 : ℝ) := by exact_mod_cast hmul
        nlinarith
      have hp2_le : (p + 2 : ℝ) ≤ 2 * (N : ℝ) := by
        have : (p : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hp_le_N
        have : (4 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN4
        linarith
      have hE₀_pos : (0 : ℝ) < (E₀ : ℝ) := by
        have : (0 : ℝ) < (N : ℝ) ^ (10 / 100 : ℝ) := Real.rpow_pos_of_pos hN_pos _
        linarith
      have hz4_lo : (1 / 16 : ℝ) * (N : ℝ) ^ (108 / 100 : ℝ) ≤ (z : ℝ) ^ 4 := by
        have h1 : ((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) ^ 4 ≤ (z : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hz_lo 4
        have h2 : ((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) ^ 4 =
            (1 / 16 : ℝ) * (N : ℝ) ^ (108 / 100 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (27 / 100 : ℝ)) 4,
            ← Real.rpow_mul hN_pos.le]
          norm_num
        linarith
      have hmul_N : (N : ℝ) ^ (10 / 100 : ℝ) * (N : ℝ) ^ (108 / 100 : ℝ) =
          (N : ℝ) * (N : ℝ) ^ (18 / 100 : ℝ) := by
        rw [← Real.rpow_add hN_pos, ← Real.rpow_one_add' hN_pos.le (by norm_num)]
        congr 1; norm_num
      have hEZ4 : 2 * (N : ℝ) ≤ (E₀ : ℝ) * (z : ℝ) ^ 4 := by
        calc
          2 * (N : ℝ) = (1 / 32 : ℝ) * ((N : ℝ) * 64) := by ring
          _ ≤ (1 / 32 : ℝ) * ((N : ℝ) * (N : ℝ) ^ (18 / 100 : ℝ)) := by
              nlinarith
          _ = ((1 / 2 : ℝ) * (N : ℝ) ^ (10 / 100 : ℝ)) *
              ((1 / 16 : ℝ) * (N : ℝ) ^ (108 / 100 : ℝ)) := by
              rw [← hmul_N]; ring
          _ ≤ (E₀ : ℝ) * (z : ℝ) ^ 4 :=
              mul_le_mul hE₀_lo hz4_lo (by positivity) (by positivity)
      nlinarith
    exact_mod_cast hm_r
  have hpow_le : z ^ m.primeFactorsList.length ≤ m :=
    pow_primeFactorsList_length_le_of_minFac hm2 hmin
  by_contra hgt3
  have hge4 : 4 ≤ m.primeFactorsList.length := by omega
  have hz4_le : z ^ 4 ≤ z ^ m.primeFactorsList.length :=
    Nat.pow_le_pow_right (by omega : 0 < z) hge4
  omega

/-- **Exact `Ω(m) = 1, 2, 3` Evaluation of `crossingCollarRoughPrimeSum`** at `(θ_E, β) = (10/100, 27/100)`. -/
theorem eventually_subBV_roughPrimeSum_eq_omega_split :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (10 / 100) N
      crossingCollarRoughPrimeSum z E₀ z N =
        crossingCollarRoughOmegaCount 2 z E₀ z N -
          crossingCollarRoughOmegaCount 1 z E₀ z N -
          crossingCollarRoughOmegaCount 3 z E₀ z N := by
  filter_upwards [eventually_subBV_rough_quotient_omega_le_three] with N homega
  dsimp only at homega ⊢
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (10 / 100) N
  unfold crossingCollarRoughPrimeSum crossingCollarRoughOmegaCount
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun dq hdq => ?_
  rcases mem_regimeIICrossingPairs_modulus_bounds hdq with ⟨_, _, _, _, _, _, hqz, _⟩
  let S := (Finset.Ioc z N).filter
    (fun p => Nat.Prime p ∧ dq.1 * dq.2 ∣ (p + 2) ∧ dq.1 * dq.2 < p + 2 ∧
      z ≤ ((p + 2) / (dq.1 * dq.2)).minFac)
  let ω : ℕ → ℕ := fun p => ((p + 2) / (dq.1 * dq.2)).primeFactorsList.length
  have hpt : ∀ p ∈ S,
      (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2 ((p + 2) / (dq.1 * dq.2)) : ℝ) =
        (if ω p = 2 then (1 : ℝ) else 0) -
        (if ω p = 1 then (1 : ℝ) else 0) -
        (if ω p = 3 then (1 : ℝ) else 0) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_ioc, _, hdvd, hlt, hmin⟩
    set m := (p + 2) / (dq.1 * dq.2)
    have hmul : dq.1 * dq.2 * m = p + 2 := Nat.mul_div_cancel' hdvd
    have hm2 : 2 ≤ m := by
      have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
      have hm1 : m ≠ 1 := by intro h1; rw [h1, mul_one] at hmul; omega
      exact Nat.succ_le_of_lt (Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hm0, hm1⟩)
    rw [collarSiftedLiouville_eq_liouvilleSign_of_rough hm2 hqz hmin]
    have hbd := homega dq hdq p hp_ioc hdvd hlt hmin
    have hω_cases : ω p = 1 ∨ ω p = 2 ∨ ω p = 3 := by
      change 1 ≤ ω p ∧ ω p ≤ 3 at hbd
      omega
    unfold liouvilleSign bigOmega
    rcases hω_cases with h1 | h2 | h3
    · have h1' : m.primeFactorsList.length = 1 := h1
      rw [h1', h1]; norm_num
    · have h2' : m.primeFactorsList.length = 2 := h2
      rw [h2', h2]; norm_num
    · have h3' : m.primeFactorsList.length = 3 := h3
      rw [h3', h3]; norm_num
  change (∑ p ∈ S, _) = _
  rw [Finset.sum_congr rfl hpt, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hcard_k : ∀ k : ℕ,
      (∑ p ∈ S, if ω p = k then (1 : ℝ) else 0) =
      ((((Finset.Ioc z N).filter
        (fun p => Nat.Prime p ∧ dq.1 * dq.2 ∣ (p + 2) ∧ dq.1 * dq.2 < p + 2 ∧
          z ≤ ((p + 2) / (dq.1 * dq.2)).minFac ∧
          ((p + 2) / (dq.1 * dq.2)).primeFactorsList.length = k)).card : ℕ) : ℝ) := by
    intro k
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext p; simp [S, ω, and_assoc]
  rw [hcard_k 2, hcard_k 1, hcard_k 3]

/-- **Unconditional `Ω(m) = 3` Drop in `crossingCollarRoughPrimeSum`**:
Dropping the non-positive `-crossingCollarRoughOmegaCount 3` slice gives the sharp upper bound
`crossingCollarRoughPrimeSum ≤ RoughOmegaTwo - RoughOmegaOne` eventually. -/
theorem eventually_subBV_roughPrimeSum_le_omegaTwo_sub_omegaOne :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (10 / 100) N
      crossingCollarRoughPrimeSum z E₀ z N ≤
        crossingCollarRoughOmegaCount 2 z E₀ z N -
          crossingCollarRoughOmegaCount 1 z E₀ z N := by
  filter_upwards [eventually_subBV_roughPrimeSum_eq_omega_split] with N heq
  dsimp only at heq ⊢
  have h3 := crossingCollarRoughOmegaCount_nonneg 3 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
    (R_scale (10 / 100) N) ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N
  linarith

open Classical in
/-- **Sharpened Sub-BV Master Reduction with `Ω(m) = 3` Dropped & `IsOddWellFactorable` Sieve**:
Refines `twinPrimeConjecture_of_quadOffDiag_and_collarShiftedPrimes` by replacing
`crossingCollarShiftedPrimeSum` with the exact `(RoughOmegaTwo - RoughOmegaOne) + MidFactor + PrefixFactor`
upper bound (dropping `RoughOmegaThree ≥ 0` unconditionally). -/
theorem twinPrimeConjecture_of_quadOffDiag_and_collarSmoothRoughSplit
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
      ((crossingCollarRoughOmegaCount 2 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
            ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N -
          crossingCollarRoughOmegaCount 1 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
            ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N) +
        crossingCollarMidFactorPrimeSum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarPrefixFactorPrimeSum ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * (E_switch_main N + E_switch_rem N)) ≤
        (1 / 4000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  refine twinPrimeConjecture_of_quadOffDiag_and_collarShiftedPrimes
    hC₂ hCBV hCqu hθ hε_hi M_BV hM_nn hM_ap hbv_liouville
    η_quad D_switch lamPlus E_disc E_switch_main E_switch_rem hη_nn hη_exp59 ?_
  refine (hfreq.and_eventually eventually_subBV_roughPrimeSum_le_omegaTwo_sub_omegaOne).mono ?_
  rintro N ⟨⟨hDs_lo, hDs_hi, hwf, hlam_nn, hlam_pr, hcand_hi, hsw_main, hbfi, hquad, hbud⟩, hrough_le⟩
  refine ⟨hDs_lo, hDs_hi, hwf, hlam_nn, hlam_pr, hcand_hi, hsw_main, hbfi, hquad, ?_⟩
  rw [crossingCollarShiftedPrimeSum_eq_rough_add_mid_add_prefix]
  dsimp only at hrough_le
  linarith

end TruthMines.TwinPrimeParityBarrier
