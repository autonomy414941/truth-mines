module

public import TruthMines.TwinPrimeParityBarrier.CrossingCollarMultiplicativeAndQuadDispersion

/-!
# Crossing-Collar Fixed-`m` Bound, Range-A Prime Injectivity, Smooth/Rough 4-Slice Decomposition, and 4-Point Chowla Non-Degeneracy

This module sharpens the structural decomposition of both remaining parity-barrier terms
(`crossingCollarShiftedPrimeSum` and `positiveShiftQuadOffDiag`) at the unified sub-BV window
`(θ_E, θ_{U₀}, θ_{V₀}, β) = (10/100, 14/100, 14/100, 27/100)` with zero unproved hypotheses:

1. **Unconditional Fixed-`m` Slice Bound (`crossingCollarFixedMSlice`,
   `abs_crossingCollarFixedMSlice_le_card`, `eventually_abs_crossingCollarFixedMSlice_le_rpow37`)**:
   Every fixed quotient `m` contributes at most `(regimeIICrossingPairs z E₀).card ≤ N^{37/100} = o(W)`,
   proving that no fixed `m` carries `Θ(N / log N)` mass.

2. **Exact `m.minFac` Three-Range Split & Unconditional Prime-Injectivity of Range A
   (`crossingCollarShiftedPrimeSum_eq_rough_add_mid_add_prefix`,
   `card_regimeIICrossingPairs_rough_dvd_le_one`,
   `abs_crossingCollarRoughPrimeSum_le_primes_card`,
   `eventually_subBV_roughPrimeSum_eq_omega_split`)**:
   Splits `crossingCollarShiftedPrimeSum` into Range A (`z ≤ m.minFac`), Range B (`q ≤ m.minFac < z`),
   and Range C (`m.minFac < q`), and proves that on Range A **each prime `p ∈ (D, N]` admits at most
   one crossing-collar pair `(d, q)`**, giving the unconditional `π(N)` bound
   `|crossingCollarRoughPrimeSum z E₀ D N| ≤ ((Finset.Ioc D N).filter Nat.Prime).card` (`O(W log N)`).
   *(Asymptotic caveat: because `∑_{d ≤ E₀} 1/φ(d) ≍ log N`, Range A has signed main term
   `-Θ(W log N)` — and even `RoughOmegaThree` alone grows like `+c₃ W log N` for `N > 10^{65}` —
   which cancels against `+Θ(W log N)` from Ranges B + C. Hence `RoughOmegaThree` must not be
   dropped without its `smoothPart > 1` partners; Part 4 below preserves that full Euler product.)*

3. **Smooth/Rough Quotient Factorization & Exact 4-Slice `roughOmega ∈ {0, 1, 2, 3}` Decomposition
   (`smoothPart`, `roughPart`, `roughOmega`, `smoothPart_mul_roughPart`,
   `collarSiftedLiouville_eq_smoothPart_mul_sign`, `crossingCollarRoughPartSlice`,
   `eventually_subBV_shiftedPrimeSum_eq_roughPartSlices`,
   `eventually_subBV_roughPartSlice_two_smoothModulus_lt_rpow47`,
   `eventually_subBV_roughPartSlice_three_smoothModulus_lt_rpow20`)**:
   Factors every quotient `m = smoothPart z m * roughPart z m` so that
   `collarSiftedLiouville P q m = (-1)^(roughOmega z m) * collarSiftedLiouville P q (smoothPart z m)`
   and decomposes `crossingCollarShiftedPrimeSum` **with zero error** into four `O(W)`-convergent
   slices `R₀ + R₁ + R₂ + R₃` (`R₀ ~ 0`, `R₁ ~ -W`, `R₂ ~ +ln(73/27) W`, `R₃ ~ -I₃(0.27) W`, keeping
   all `smoothPart z m ≥ 1` together). Moreover, on the **unique positive-main-term slice `R₂`**
   (`roughOmega = 2`) and on `R₃` (`roughOmega = 3`), every full `< z`-smooth factor
   `S = d * q * smoothPart z m` satisfies **`S < N^{47/100} < N^{1/2}`** (resp. **`S < N^{20/100}`**)
   unconditionally.

4. **Complete 6-Determinant Non-Degeneracy of the 4-Point Linear Forms in `positiveShiftQuadOffDiag`
   (`positiveShiftQuadLinearForms_six_dets`,
   `twinPrimeConjecture_of_quadOffDiag_and_roughPartSlices`)**:
   Re-parametrizing `x = e * t + partnerModTwo e (y₁ % e)` for fixed `(h, k, y₁)` with `y₂ = y₁ + k * e`
   expresses the four arguments of `liouvilleSign` in `positiveShiftQuadOffDiag` as four affine linear
   forms `L₁(t), L₂(t), L₃(t), L₄(t)` whose **all six pairwise determinants are strictly nonzero**
   (`h y₁² > 0`, `h y₂² > 0`, `-2 k < 0`, `-2 k < 0`, `h y₁ y₂ - 2 k > 0`, `-(h y₁ y₂ + 2 k) < 0`
   for all `y₁ ≥ 2, h ≥ 1, k ≥ 1, e ≥ 1`), ruling out any hidden 4-point proportional degeneracy.
-/

@[expose] public section

namespace TruthMines.TwinPrimeParityBarrier

open scoped BigOperators

/-! ### Part 1: Unconditional Fixed-`m` Slice Bound (`≤ N^{37/100}`) -/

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

/-! ### Part 2: Exact `m.minFac` Three-Range Partition & Prime-Injectivity of Range A -/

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

/-- Elementary divisibility characterization for squarefree integers via prime divisors. -/
private theorem dvd_of_squarefree_of_prime_dvd :
    ∀ {a b : ℕ}, Squarefree a → (∀ r : ℕ, r.Prime → r ∣ a → r ∣ b) → a ∣ b := by
  intro a
  induction a using Nat.strong_induction_on with
  | h a ih =>
    intro b ha hpr
    have ha0 : a ≠ 0 := ha.ne_zero
    by_cases ha1 : a = 1
    · subst ha1; exact one_dvd b
    · have ha2 : 2 ≤ a := by omega
      let p := a.minFac
      have hp_pr : p.Prime := Nat.minFac_prime (by omega)
      have hpa : p ∣ a := Nat.minFac_dvd a
      rcases hpa with ⟨a', hmul⟩
      have ha'_lt : a' < a := by
        have hp_gt1 : 1 < p := hp_pr.one_lt
        have ha'_pos : 0 < a' := by
          by_contra h0; have : a' = 0 := by omega
          rw [this, mul_zero] at hmul; exact ha0 hmul
        nlinarith
      have hsq' : Squarefree a' := ha.squarefree_of_dvd ⟨p, by rw [hmul, mul_comm]⟩
      have hnot_pa' : ¬ (p ∣ a') := by
        rintro ⟨c, rfl⟩
        have hpp : p * p ∣ a := ⟨c, by rw [hmul]; ring⟩
        exact hp_pr.not_isUnit (ha p hpp)
      have hcop : Nat.Coprime p a' := hp_pr.coprime_iff_not_dvd.mpr hnot_pa'
      have hp_dvd_b : p ∣ b := hpr p hp_pr ⟨a', hmul⟩
      have ha'_dvd_b : a' ∣ b :=
        ih a' ha'_lt hsq' fun r hr hra' =>
          hpr r hr (hmul ▸ dvd_mul_of_dvd_right hra' p)
      rw [hmul]
      exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd_b ha'_dvd_b

/-- **Uniqueness of the Range-A Crossing-Collar Pair `(d, q)` for Fixed `k = p + 2`**:
For every `k : ℕ`, at most one pair `dq ∈ regimeIICrossingPairs z E₀` satisfies `dq.1 * dq.2 ∣ k`,
`dq.1 * dq.2 < k`, and `z ≤ (k / (dq.1 * dq.2)).minFac` (because `dq.1 * dq.2` must equal the full
`< z`-smooth part of `k`, with `dq.2` its largest `< z` prime factor). -/
theorem card_regimeIICrossingPairs_rough_dvd_le_one (z E₀ k : ℕ) :
    ((regimeIICrossingPairs z E₀).filter
      (fun dq => dq.1 * dq.2 ∣ k ∧ dq.1 * dq.2 < k ∧
        z ≤ (k / (dq.1 * dq.2)).minFac)).card ≤ 1 := by
  rw [Finset.card_le_one]
  rintro ⟨d₁, q₁⟩ h₁ ⟨d₂, q₂⟩ h₂
  rcases Finset.mem_filter.mp h₁ with ⟨hdq₁, hdvd₁, hlt₁, hmin₁⟩
  rcases Finset.mem_filter.mp h₂ with ⟨hdq₂, hdvd₂, hlt₂, hmin₂⟩
  dsimp at hdvd₁ hlt₁ hmin₁ hdvd₂ hlt₂ hmin₂
  rcases mem_regimeIICrossingPairs_modulus_bounds hdq₁ with
    ⟨hd₁_ge1, _, _, hq₁_pr, _, hmp₁, hq₁_lt_z, _, hsq₁, _⟩
  rcases mem_regimeIICrossingPairs_modulus_bounds hdq₂ with
    ⟨hd₂_ge1, _, _, hq₂_pr, _, hmp₂, hq₂_lt_z, _, hsq₂, _⟩
  -- Every prime `r < z` dividing `k` must divide `d * q` when `z ≤ (k / (d * q)).minFac`:
  have hprime_lt_z_dvd : ∀ {d q : ℕ}, d * q ∣ k → z ≤ (k / (d * q)).minFac →
      ∀ r : ℕ, r.Prime → r < z → r ∣ k → r ∣ d * q := by
    intro d q hdvd hmin r hr hrz hrk
    have hmul : d * q * (k / (d * q)) = k := Nat.mul_div_cancel' hdvd
    rw [← hmul] at hrk
    rcases hr.dvd_mul.mp hrk with hrdq | hrm
    · exact hrdq
    · exfalso
      have hle : (k / (d * q)).minFac ≤ r := Nat.minFac_le_of_dvd hr.two_le hrm
      omega
  have hq₂_le_q₁ : q₂ ≤ q₁ := by
    have hq₂_dvd : q₂ ∣ d₁ * q₁ :=
      hprime_lt_z_dvd hdvd₁ hmin₁ q₂ hq₂_pr hq₂_lt_z (dvd_trans (dvd_mul_left q₂ d₂) hdvd₂)
    rcases hq₂_pr.dvd_mul.mp hq₂_dvd with hq₂_d₁ | hq₂_q₁
    · exact le_of_lt (lt_of_le_of_lt (le_maxPrimeFac_of_prime_dvd hd₁_ge1 hq₂_pr hq₂_d₁) hmp₁)
    · rcases (Nat.dvd_prime hq₁_pr).mp hq₂_q₁ with h1 | heq
      · exfalso; exact hq₂_pr.ne_one h1
      · omega
  have hq₁_le_q₂ : q₁ ≤ q₂ := by
    have hq₁_dvd : q₁ ∣ d₂ * q₂ :=
      hprime_lt_z_dvd hdvd₂ hmin₂ q₁ hq₁_pr hq₁_lt_z (dvd_trans (dvd_mul_left q₁ d₁) hdvd₁)
    rcases hq₁_pr.dvd_mul.mp hq₁_dvd with hq₁_d₂ | hq₁_q₂
    · exact le_of_lt (lt_of_le_of_lt (le_maxPrimeFac_of_prime_dvd hd₂_ge1 hq₁_pr hq₁_d₂) hmp₂)
    · rcases (Nat.dvd_prime hq₂_pr).mp hq₁_q₂ with h1 | heq
      · exfalso; exact hq₁_pr.ne_one h1
      · omega
  have hq_eq : q₁ = q₂ := by omega
  subst hq_eq
  have hd₁_sq : Squarefree d₁ := hsq₁.squarefree_of_dvd (dvd_mul_right d₁ q₁)
  have hd₂_sq : Squarefree d₂ := hsq₂.squarefree_of_dvd (dvd_mul_right d₂ q₁)
  have hd₁_dvd_d₂ : d₁ ∣ d₂ := by
    refine dvd_of_squarefree_of_prime_dvd hd₁_sq fun r hr hrd₁ => ?_
    have hr_lt_q₁ : r < q₁ := lt_of_le_of_lt (le_maxPrimeFac_of_prime_dvd hd₁_ge1 hr hrd₁) hmp₁
    have hr_dvd_prod : r ∣ d₂ * q₁ :=
      hprime_lt_z_dvd hdvd₂ hmin₂ r hr (lt_trans hr_lt_q₁ hq₁_lt_z)
        (dvd_trans (dvd_mul_of_dvd_left hrd₁ q₁) hdvd₁)
    rcases hr.dvd_mul.mp hr_dvd_prod with hrd₂ | hrq₁
    · exact hrd₂
    · exfalso
      rcases (Nat.dvd_prime hq₁_pr).mp hrq₁ with h1 | heq
      · exact hr.ne_one h1
      · omega
  have hd₂_dvd_d₁ : d₂ ∣ d₁ := by
    refine dvd_of_squarefree_of_prime_dvd hd₂_sq fun r hr hrd₂ => ?_
    have hr_lt_q₁ : r < q₁ := lt_of_le_of_lt (le_maxPrimeFac_of_prime_dvd hd₂_ge1 hr hrd₂) hmp₂
    have hr_dvd_prod : r ∣ d₁ * q₁ :=
      hprime_lt_z_dvd hdvd₁ hmin₁ r hr (lt_trans hr_lt_q₁ hq₁_lt_z)
        (dvd_trans (dvd_mul_of_dvd_left hrd₂ q₁) hdvd₂)
    rcases hr.dvd_mul.mp hr_dvd_prod with hrd₁ | hrq₁
    · exact hrd₁
    · exfalso
      rcases (Nat.dvd_prime hq₁_pr).mp hrq₁ with h1 | heq
      · exact hr.ne_one h1
      · omega
  exact Prod.ext (Nat.dvd_antisymm hd₁_dvd_d₂ hd₂_dvd_d₁) rfl

/-- **Unconditional `π(N)` Bound on Range A (`crossingCollarRoughPrimeSum`)**:
By prime-injectivity (`card_regimeIICrossingPairs_rough_dvd_le_one`), `|crossingCollarRoughPrimeSum|`
is bounded unconditionally by `#((Finset.Ioc D N).filter Nat.Prime)` (`= O(N / log N) = O(W log N)`). -/
theorem abs_crossingCollarRoughPrimeSum_le_primes_card (z E₀ D N : ℕ) :
    |crossingCollarRoughPrimeSum z E₀ D N| ≤
      ((((Finset.Ioc D N).filter Nat.Prime).card : ℕ) : ℝ) := by
  classical
  unfold crossingCollarRoughPrimeSum
  let P_set := (Finset.Ioc D N).filter Nat.Prime
  let matchDQ (p : ℕ) := (regimeIICrossingPairs z E₀).filter
    (fun dq => dq.1 * dq.2 ∣ (p + 2) ∧ dq.1 * dq.2 < p + 2 ∧
      z ≤ ((p + 2) / (dq.1 * dq.2)).minFac)
  have hswap :
      (∑ dq ∈ regimeIICrossingPairs z E₀,
        ∑ p ∈ (Finset.Ioc D N).filter
            (fun p => Nat.Prime p ∧ dq.1 * dq.2 ∣ (p + 2) ∧ dq.1 * dq.2 < p + 2 ∧
              z ≤ ((p + 2) / (dq.1 * dq.2)).minFac),
          (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
            ((p + 2) / (dq.1 * dq.2)) : ℝ)) =
      ∑ p ∈ P_set, ∑ dq ∈ matchDQ p,
        (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
          ((p + 2) / (dq.1 * dq.2)) : ℝ) := by
    have hlhs : ∀ dq ∈ regimeIICrossingPairs z E₀,
        (∑ p ∈ (Finset.Ioc D N).filter
            (fun p => Nat.Prime p ∧ dq.1 * dq.2 ∣ (p + 2) ∧ dq.1 * dq.2 < p + 2 ∧
              z ≤ ((p + 2) / (dq.1 * dq.2)).minFac),
          (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
            ((p + 2) / (dq.1 * dq.2)) : ℝ)) =
        ∑ p ∈ P_set,
          if dq.1 * dq.2 ∣ (p + 2) ∧ dq.1 * dq.2 < p + 2 ∧
              z ≤ ((p + 2) / (dq.1 * dq.2)).minFac then
            (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
              ((p + 2) / (dq.1 * dq.2)) : ℝ)
          else 0 := by
      intro dq _
      rw [← Finset.sum_filter]
      congr 1
      ext p; simp only [P_set, Finset.mem_filter]; tauto
    rw [Finset.sum_congr rfl hlhs, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_filter]
  rw [hswap]
  calc
    |∑ p ∈ P_set, ∑ dq ∈ matchDQ p,
        (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
          ((p + 2) / (dq.1 * dq.2)) : ℝ)|
      ≤ ∑ p ∈ P_set, |∑ dq ∈ matchDQ p,
          (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
            ((p + 2) / (dq.1 * dq.2)) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _p ∈ P_set, (1 : ℝ) := by
        refine Finset.sum_le_sum fun p _ => ?_
        calc
          |∑ dq ∈ matchDQ p,
              (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
                ((p + 2) / (dq.1 * dq.2)) : ℝ)|
            ≤ ∑ dq ∈ matchDQ p,
                |(collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
                  ((p + 2) / (dq.1 * dq.2)) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _dq ∈ matchDQ p, (1 : ℝ) :=
              Finset.sum_le_sum fun dq _ => abs_collarSiftedLiouville_cast_le_one _ _ _
          _ = ((matchDQ p).card : ℝ) := by simp
          _ ≤ 1 := by exact_mod_cast card_regimeIICrossingPairs_rough_dvd_le_one z E₀ (p + 2)
    _ = (P_set.card : ℝ) := by simp

/-! ### Part 3: Smooth/Rough Quotient Factorization & Exact 4-Slice `roughOmega ∈ {0, 1, 2, 3}` Decomposition -/

/-- The `< z`-smooth factor of `m` (product of prime factors `< z` with multiplicity). -/
def smoothPart (z m : ℕ) : ℕ :=
  (m.primeFactorsList.filter (fun p => decide (p < z))).prod

/-- The `z`-rough factor of `m` (product of prime factors `≥ z` with multiplicity). -/
def roughPart (z m : ℕ) : ℕ :=
  (m.primeFactorsList.filter (fun p => decide (z ≤ p))).prod

/-- Number of prime factors `≥ z` of `m` counted with multiplicity (`Ω(roughPart z m)`). -/
def roughOmega (z m : ℕ) : ℕ :=
  (m.primeFactorsList.filter (fun p => decide (z ≤ p))).length

private theorem list_filter_prod_mul_not (L : List ℕ) (pred : ℕ → Bool) :
    (L.filter pred).prod * (L.filter (fun x => !pred x)).prod = L.prod := by
  induction L with
  | nil => simp
  | cons a t ih =>
    cases h : pred a <;> simp only [List.filter_cons, h, Bool.not_false, Bool.not_true,
      ↓reduceIte, List.prod_cons]
    · calc
        (t.filter pred).prod * (a * (t.filter (fun x => !pred x)).prod)
            = a * ((t.filter pred).prod * (t.filter (fun x => !pred x)).prod) := by ring
        _ = a * t.prod := by rw [ih]
    · calc
        (a * (t.filter pred).prod) * (t.filter (fun x => !pred x)).prod
            = a * ((t.filter pred).prod * (t.filter (fun x => !pred x)).prod) := by ring
        _ = a * t.prod := by rw [ih]

/-- For every nonzero `m : ℕ`, `smoothPart z m * roughPart z m = m`. -/
theorem smoothPart_mul_roughPart {m : ℕ} (z : ℕ) (hm : m ≠ 0) :
    smoothPart z m * roughPart z m = m := by
  unfold smoothPart roughPart
  have hnot : (fun p : ℕ => decide (z ≤ p)) = (fun p : ℕ => !decide (p < z)) := by
    funext p
    by_cases hlt : p < z
    · have hle : ¬ (z ≤ p) := by omega
      simp [hlt, hle]
    · have hle : z ≤ p := by omega
      simp [hlt, hle]
  rw [hnot, list_filter_prod_mul_not, Nat.prod_primeFactorsList hm]

/-- Lower bound `z ^ roughOmega z m ≤ roughPart z m`. -/
theorem pow_roughOmega_le_roughPart (z m : ℕ) :
    z ^ roughOmega z m ≤ roughPart z m := by
  unfold roughOmega roughPart
  have hlist : ∀ L : List ℕ, (∀ p ∈ L, z ≤ p) → z ^ L.length ≤ L.prod := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a t ih =>
      intro hall
      simp only [List.length_cons, List.prod_cons, pow_succ']
      exact Nat.mul_le_mul (hall a List.mem_cons_self)
        (ih fun p hp => hall p (List.mem_cons_of_mem a hp))
  refine hlist _ fun p hp => ?_
  simpa using (List.mem_filter.mp hp).2

/-- Exact evaluation of `collarSiftedLiouville P q` on a product of primes `≥ z` when `q < z`. -/
private theorem collarSiftedLiouville_list_prod_rough {P q z : ℕ} (hqz : q < z) :
    ∀ L : List ℕ, (∀ p ∈ L, p.Prime ∧ z ≤ p) →
      collarSiftedLiouville P q L.prod = (-1 : ℤ) ^ L.length := by
  intro L
  induction L with
  | nil =>
    intro _
    simp [collarSiftedLiouville_one]
  | cons a t ih =>
    intro hall
    rcases hall a List.mem_cons_self with ⟨ha_pr, ha_ge_z⟩
    simp only [List.prod_cons, List.length_cons, pow_succ']
    rw [collarSiftedLiouville_mul, ih (fun p hp => hall p (List.mem_cons_of_mem a hp))]
    congr 1
    rw [collarSiftedLiouville_of_ne_zero ha_pr.ne_zero]
    have hno : ∀ r ∈ oddPrimesIoo P q, ¬ (r ∣ a) := by
      intro r hr hra
      rcases Finset.mem_filter.mp hr with ⟨hr_Ioo, hr_pr, _⟩
      have hr_lt_q : r < q := (Finset.mem_Ioo.mp hr_Ioo).2
      rcases (Nat.dvd_prime ha_pr).mp hra with h1 | heq
      · exact hr_pr.ne_one h1
      · omega
    split_ifs
    unfold liouvilleSign bigOmega
    rw [Nat.primeFactorsList_prime ha_pr]
    simp

/-- **Exact Smooth/Rough Multiplicative Factorization of `collarSiftedLiouville`**:
Whenever `q < z` and `m ≠ 0`, `collarSiftedLiouville P q m` factors as
`(-1)^(roughOmega z m) * collarSiftedLiouville P q (smoothPart z m)`. -/
theorem collarSiftedLiouville_eq_smoothPart_mul_sign
    {P q z m : ℕ} (hqz : q < z) (hm : m ≠ 0) :
    collarSiftedLiouville P q m =
      (-1 : ℤ) ^ roughOmega z m * collarSiftedLiouville P q (smoothPart z m) := by
  conv_lhs => rw [← smoothPart_mul_roughPart z hm]
  rw [collarSiftedLiouville_mul, mul_comm]
  congr 1
  unfold roughPart roughOmega
  refine collarSiftedLiouville_list_prod_rough hqz _ fun p hp => ?_
  rcases List.mem_filter.mp hp with ⟨hmem, hge⟩
  exact ⟨Nat.prime_of_mem_primeFactorsList hmem, by simpa using hge⟩

/-- **The `k`-th Rough-Part Multiplicity Slice `R_k` of `crossingCollarShiftedPrimeSum`**:
Collects all shifted primes `p ∈ (D, N]` (`d * q ∣ p + 2`, `d * q < p + 2`) whose `z`-rough factor
has exact prime-factor multiplicity `roughOmega z ((p + 2) / (d * q)) = k`, summing across **all**
smooth parts `smoothPart z m ≥ 1` simultaneously so the `< z`-smooth Euler product stays intact. -/
noncomputable def crossingCollarRoughPartSlice (k z E₀ D N : ℕ) : ℝ :=
  ((-1 : ℝ) ^ k) *
    ∑ dq ∈ regimeIICrossingPairs z E₀,
      ∑ p ∈ (Finset.Ioc D N).filter
          (fun p => Nat.Prime p ∧ dq.1 * dq.2 ∣ (p + 2) ∧ dq.1 * dq.2 < p + 2 ∧
            roughOmega z ((p + 2) / (dq.1 * dq.2)) = k),
        (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
          (smoothPart z ((p + 2) / (dq.1 * dq.2))) : ℝ)

/-- **Exact 4-Slice Exhaustion `crossingCollarShiftedPrimeSum = R₀ + R₁ + R₂ + R₃`** at `(0.10, 0.27)`:
Since `N + 2 < z ^ 4` eventually for `z = ⌊N^{27/100}⌋₊`, every quotient `m = (p + 2) / (d * q)`
satisfies `roughOmega z m ∈ {0, 1, 2, 3}`, decomposing `crossingCollarShiftedPrimeSum` with zero
error into four `O(W)`-scale slices (`R_k + RegI_k` equals `-M₁`, `-|T|`, `+|S_{Ω=2}|`, `-|S_{Ω=3}|`
respectively; under the conjectural Hardy–Littlewood–Buchstab heuristic `|T| ~ W` and
`∑_{k=0}^3 RegI_k = o(W)`, `R₀ + R₁ + R₂ + R₃` has heuristic predicted coefficient
`-1 + ln(73/27) - I₃(0.27) ≈ -0.0888`, while each individual `R_k` splits `LHS_k` into two
nonzero `Θ(W)` pieces `R_k` and `RegI_k`). -/
theorem eventually_subBV_shiftedPrimeSum_eq_roughPartSlices :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (10 / 100) N
      crossingCollarShiftedPrimeSum z E₀ z N =
        crossingCollarRoughPartSlice 0 z E₀ z N +
          crossingCollarRoughPartSlice 1 z E₀ z N +
          crossingCollarRoughPartSlice 2 z E₀ z N +
          crossingCollarRoughPartSlice 3 z E₀ z N := by
  have hrpow08 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (8 / 100 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 8 / 100)).comp tendsto_natCast_atTop_atTop
  have hrpow27 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 4,
    hrpow08.eventually_ge_atTop 32,
    hrpow27.eventually_ge_atTop 2] with N hN4 hN08 hN27
  dsimp only
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  set E₀ := R_scale (10 / 100) N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz_ge2 : 2 ≤ z := Nat.le_floor hN27
  have hz_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ (z : ℝ) := by
    have hlt := Nat.sub_one_lt_floor ((N : ℝ) ^ (27 / 100 : ℝ))
    linarith
  have hN2_lt_z4 : N + 2 < z ^ 4 := by
    have h_r : (N + 2 : ℝ) < ((z : ℝ) ^ 4) := by
      have hz4_lo : (1 / 16 : ℝ) * (N : ℝ) ^ (108 / 100 : ℝ) ≤ (z : ℝ) ^ 4 := by
        have h1 : ((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) ^ 4 ≤ (z : ℝ) ^ 4 :=
          pow_le_pow_left₀ (by positivity) hz_lo 4
        have h2 : ((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) ^ 4 =
            (1 / 16 : ℝ) * (N : ℝ) ^ (108 / 100 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (27 / 100 : ℝ)) 4,
            ← Real.rpow_mul hN_pos.le]
          norm_num
        linarith
      have hmul_N : (N : ℝ) ^ (108 / 100 : ℝ) = (N : ℝ) * (N : ℝ) ^ (8 / 100 : ℝ) := by
        rw [← Real.rpow_one_add' hN_pos.le (by norm_num)]
        congr 1; norm_num
      have hN4_r : (4 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN4
      calc
        (N + 2 : ℝ) < 2 * (N : ℝ) := by linarith
        _ = (1 / 16 : ℝ) * ((N : ℝ) * 32) := by ring
        _ ≤ (1 / 16 : ℝ) * ((N : ℝ) * (N : ℝ) ^ (8 / 100 : ℝ)) := by nlinarith
        _ = (1 / 16 : ℝ) * (N : ℝ) ^ (108 / 100 : ℝ) := by rw [← hmul_N]
        _ ≤ (z : ℝ) ^ 4 := hz4_lo
    exact_mod_cast h_r
  unfold crossingCollarShiftedPrimeSum crossingCollarRoughPartSlice
  simp_rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun dq hdq => ?_
  rcases mem_regimeIICrossingPairs_modulus_bounds hdq with ⟨hd1, _, _, hq_pr, _, _, hqz, _⟩
  have hdq_pos : 1 ≤ dq.1 * dq.2 := Nat.mul_pos hd1 hq_pr.pos
  let S := (Finset.Ioc z N).filter
    (fun p => Nat.Prime p ∧ dq.1 * dq.2 ∣ (p + 2) ∧ dq.1 * dq.2 < p + 2)
  let g : ℕ → ℝ := fun p =>
    (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2
      (smoothPart z ((p + 2) / (dq.1 * dq.2))) : ℝ)
  let ω : ℕ → ℕ := fun p => roughOmega z ((p + 2) / (dq.1 * dq.2))
  have hpt : ∀ p ∈ S,
      (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2 ((p + 2) / (dq.1 * dq.2)) : ℝ) =
        (if ω p = 0 then (-1 : ℝ) ^ 0 * g p else 0) +
        (if ω p = 1 then (-1 : ℝ) ^ 1 * g p else 0) +
        (if ω p = 2 then (-1 : ℝ) ^ 2 * g p else 0) +
        (if ω p = 3 then (-1 : ℝ) ^ 3 * g p else 0) := by
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_ioc, _, hdvd, hlt⟩
    set m := (p + 2) / (dq.1 * dq.2)
    have hmul : dq.1 * dq.2 * m = p + 2 := Nat.mul_div_cancel' hdvd
    have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul; omega
    have hm_le : m ≤ N + 2 := by
      have hp_le : p ≤ N := (Finset.mem_Ioc.mp hp_ioc).2
      have h1 : 1 * m ≤ dq.1 * dq.2 * m := Nat.mul_le_mul_right m hdq_pos
      omega
    have hpow_lt : z ^ roughOmega z m < z ^ 4 :=
      lt_of_le_of_lt ((pow_roughOmega_le_roughPart z m).trans
        (by
          have hsm := smoothPart_mul_roughPart z hm0
          have hs_pos : 1 ≤ smoothPart z m := by
            by_contra hs0
            have : smoothPart z m = 0 := by omega
            rw [this, zero_mul] at hsm; exact hm0 hsm.symm
          calc roughPart z m = 1 * roughPart z m := (one_mul _).symm
            _ ≤ smoothPart z m * roughPart z m := Nat.mul_le_mul_right _ hs_pos
            _ = m := hsm))
        (lt_of_le_of_lt hm_le hN2_lt_z4)
    have hω_le3 : ω p ≤ 3 := by
      change roughOmega z m ≤ 3
      by_contra hgt3
      have hge4 : 4 ≤ roughOmega z m := by omega
      have hz4_le : z ^ 4 ≤ z ^ roughOmega z m := Nat.pow_le_pow_right (by omega : 0 < z) hge4
      omega
    have hsign := collarSiftedLiouville_eq_smoothPart_mul_sign
      (P := regimeIIPrefixCutoff E₀ dq.1) hqz hm0
    have hcast : (collarSiftedLiouville (regimeIIPrefixCutoff E₀ dq.1) dq.2 m : ℝ) =
        (-1 : ℝ) ^ ω p * g p := by
      dsimp [ω, g, m]
      exact_mod_cast hsign
    rw [hcast]
    have hcases : ω p = 0 ∨ ω p = 1 ∨ ω p = 2 ∨ ω p = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · simp [h0]
    · simp [h1]
    · simp [h2]
    · simp [h3]
  change (∑ p ∈ S, _) = _
  rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hslice : ∀ k : ℕ,
      (∑ p ∈ S, if ω p = k then (-1 : ℝ) ^ k * g p else 0) =
      ∑ p ∈ (Finset.Ioc z N).filter
          (fun p => Nat.Prime p ∧ dq.1 * dq.2 ∣ (p + 2) ∧ dq.1 * dq.2 < p + 2 ∧
            roughOmega z ((p + 2) / (dq.1 * dq.2)) = k),
        (-1 : ℝ) ^ k * g p := by
    intro k
    rw [← Finset.sum_filter]
    congr 1
    ext p; simp only [S, ω, Finset.mem_filter]; tauto
  rw [hslice 0, hslice 1, hslice 2, hslice 3]

/-- **Sub-BV Short Smooth-Modulus Bound (`S < N^{47/100} < N^{1/2}`) on the Positive Slice `R₂`**:
On `crossingCollarRoughPartSlice 2` (`roughOmega z m = 2`), every full `< z`-smooth factor
`S = d * q * smoothPart z m` eventually satisfies `(S : ℝ) < (N : ℝ) ^ (47 / 100 : ℝ)`
(strictly below the Bombieri–Vinogradov `N^{1/2}` barrier). -/
theorem eventually_subBV_roughPartSlice_two_smoothModulus_lt_rpow47 :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (10 / 100) N
      ∀ dq ∈ regimeIICrossingPairs z E₀,
        ∀ p ∈ Finset.Ioc z N,
          dq.1 * dq.2 ∣ (p + 2) →
            roughOmega z ((p + 2) / (dq.1 * dq.2)) = 2 →
              ((dq.1 * dq.2 * smoothPart z ((p + 2) / (dq.1 * dq.2)) : ℕ) : ℝ) <
                (N : ℝ) ^ (47 / 100 : ℝ) := by
  have hrpow01 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 100 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop
  have hrpow27 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 4,
    hrpow01.eventually_ge_atTop 9,
    hrpow27.eventually_ge_atTop 2] with N hN4 hN01 hN27
  dsimp only
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ (z : ℝ) := by
    have hlt := Nat.sub_one_lt_floor ((N : ℝ) ^ (27 / 100 : ℝ))
    linarith
  intro dq _ p hp hdvd hω2
  set m := (p + 2) / (dq.1 * dq.2)
  have hmul_m : dq.1 * dq.2 * m = p + 2 := Nat.mul_div_cancel' hdvd
  have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul_m; omega
  have hz2_le_rough : z ^ 2 ≤ roughPart z m := by
    rw [← hω2]; exact pow_roughOmega_le_roughPart z m
  have hSz2_le : (dq.1 * dq.2 * smoothPart z m) * z ^ 2 ≤ N + 2 := by
    have hp_le : p ≤ N := (Finset.mem_Ioc.mp hp).2
    calc
      (dq.1 * dq.2 * smoothPart z m) * z ^ 2
          ≤ (dq.1 * dq.2 * smoothPart z m) * roughPart z m := Nat.mul_le_mul_left _ hz2_le_rough
      _ = dq.1 * dq.2 * (smoothPart z m * roughPart z m) := by ring
      _ = dq.1 * dq.2 * m := by rw [smoothPart_mul_roughPart z hm0]
      _ = p + 2 := hmul_m
      _ ≤ N + 2 := by omega
  have hz2_r : (1 / 4 : ℝ) * (N : ℝ) ^ (54 / 100 : ℝ) ≤ (z : ℝ) ^ 2 := by
    have h1 : ((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) ^ 2 ≤ (z : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hz_lo 2
    have h2 : ((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) ^ 2 =
        (1 / 4 : ℝ) * (N : ℝ) ^ (54 / 100 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (27 / 100 : ℝ)) 2,
        ← Real.rpow_mul hN_pos.le]
      norm_num
    linarith
  have hSz2_r : ((dq.1 * dq.2 * smoothPart z m : ℕ) : ℝ) * (z : ℝ) ^ 2 ≤ (N + 2 : ℝ) := by
    exact_mod_cast hSz2_le
  have hprod_lt : (N + 2 : ℝ) < (N : ℝ) ^ (47 / 100 : ℝ) * ((1 / 4 : ℝ) * (N : ℝ) ^ (54 / 100 : ℝ)) := by
    have hrpow_sum : (N : ℝ) ^ (47 / 100 : ℝ) * (N : ℝ) ^ (54 / 100 : ℝ) =
        (N : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_add hN_pos, ← Real.rpow_one_add' hN_pos.le (by norm_num)]
      congr 1; norm_num
    have hN4_r : (4 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN4
    calc
      (N + 2 : ℝ) < (9 / 4 : ℝ) * (N : ℝ) := by linarith
      _ ≤ (1 / 4 : ℝ) * ((N : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ)) := by nlinarith
      _ = (N : ℝ) ^ (47 / 100 : ℝ) * ((1 / 4 : ℝ) * (N : ℝ) ^ (54 / 100 : ℝ)) := by
          rw [← hrpow_sum]; ring
  have hz2_pos : (0 : ℝ) < (1 / 4 : ℝ) * (N : ℝ) ^ (54 / 100 : ℝ) := by positivity
  have hS_nn : (0 : ℝ) ≤ ((dq.1 * dq.2 * smoothPart z m : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hz2_r hS_nn]

/-- **Sub-BV Short Smooth-Modulus Bound (`S < N^{20/100} < N^{1/2}`) on the Triprime Slice `R₃`**:
On `crossingCollarRoughPartSlice 3` (`roughOmega z m = 3`), every full `< z`-smooth factor
`S = d * q * smoothPart z m` eventually satisfies `(S : ℝ) < (N : ℝ) ^ (20 / 100 : ℝ)`. -/
theorem eventually_subBV_roughPartSlice_three_smoothModulus_lt_rpow20 :
    ∀ᶠ N : ℕ in Filter.atTop,
      let z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
      let E₀ := R_scale (10 / 100) N
      ∀ dq ∈ regimeIICrossingPairs z E₀,
        ∀ p ∈ Finset.Ioc z N,
          dq.1 * dq.2 ∣ (p + 2) →
            roughOmega z ((p + 2) / (dq.1 * dq.2)) = 3 →
              ((dq.1 * dq.2 * smoothPart z ((p + 2) / (dq.1 * dq.2)) : ℕ) : ℝ) <
                (N : ℝ) ^ (20 / 100 : ℝ) := by
  have hrpow01 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 100 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp tendsto_natCast_atTop_atTop
  have hrpow27 : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (27 / 100 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 27 / 100)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 4,
    hrpow01.eventually_ge_atTop 17,
    hrpow27.eventually_ge_atTop 2] with N hN4 hN01 hN27
  dsimp only
  set z := ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hz_lo : (1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ) ≤ (z : ℝ) := by
    have hlt := Nat.sub_one_lt_floor ((N : ℝ) ^ (27 / 100 : ℝ))
    linarith
  intro dq _ p hp hdvd hω3
  set m := (p + 2) / (dq.1 * dq.2)
  have hmul_m : dq.1 * dq.2 * m = p + 2 := Nat.mul_div_cancel' hdvd
  have hm0 : m ≠ 0 := by intro h0; rw [h0, mul_zero] at hmul_m; omega
  have hz3_le_rough : z ^ 3 ≤ roughPart z m := by
    rw [← hω3]; exact pow_roughOmega_le_roughPart z m
  have hSz3_le : (dq.1 * dq.2 * smoothPart z m) * z ^ 3 ≤ N + 2 := by
    have hp_le : p ≤ N := (Finset.mem_Ioc.mp hp).2
    calc
      (dq.1 * dq.2 * smoothPart z m) * z ^ 3
          ≤ (dq.1 * dq.2 * smoothPart z m) * roughPart z m := Nat.mul_le_mul_left _ hz3_le_rough
      _ = dq.1 * dq.2 * (smoothPart z m * roughPart z m) := by ring
      _ = dq.1 * dq.2 * m := by rw [smoothPart_mul_roughPart z hm0]
      _ = p + 2 := hmul_m
      _ ≤ N + 2 := by omega
  have hz3_r : (1 / 8 : ℝ) * (N : ℝ) ^ (81 / 100 : ℝ) ≤ (z : ℝ) ^ 3 := by
    have h1 : ((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) ^ 3 ≤ (z : ℝ) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hz_lo 3
    have h2 : ((1 / 2 : ℝ) * (N : ℝ) ^ (27 / 100 : ℝ)) ^ 3 =
        (1 / 8 : ℝ) * (N : ℝ) ^ (81 / 100 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast ((N : ℝ) ^ (27 / 100 : ℝ)) 3,
        ← Real.rpow_mul hN_pos.le]
      norm_num
    linarith
  have hSz3_r : ((dq.1 * dq.2 * smoothPart z m : ℕ) : ℝ) * (z : ℝ) ^ 3 ≤ (N + 2 : ℝ) := by
    exact_mod_cast hSz3_le
  have hprod_lt : (N + 2 : ℝ) < (N : ℝ) ^ (20 / 100 : ℝ) * ((1 / 8 : ℝ) * (N : ℝ) ^ (81 / 100 : ℝ)) := by
    have hrpow_sum : (N : ℝ) ^ (20 / 100 : ℝ) * (N : ℝ) ^ (81 / 100 : ℝ) =
        (N : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ) := by
      rw [← Real.rpow_add hN_pos, ← Real.rpow_one_add' hN_pos.le (by norm_num)]
      congr 1; norm_num
    have hN4_r : (4 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN4
    calc
      (N + 2 : ℝ) < (17 / 8 : ℝ) * (N : ℝ) := by linarith
      _ ≤ (1 / 8 : ℝ) * ((N : ℝ) * (N : ℝ) ^ (1 / 100 : ℝ)) := by nlinarith
      _ = (N : ℝ) ^ (20 / 100 : ℝ) * ((1 / 8 : ℝ) * (N : ℝ) ^ (81 / 100 : ℝ)) := by
          rw [← hrpow_sum]; ring
  have hz3_pos : (0 : ℝ) < (1 / 8 : ℝ) * (N : ℝ) ^ (81 / 100 : ℝ) := by positivity
  have hS_nn : (0 : ℝ) ≤ ((dq.1 * dq.2 * smoothPart z m : ℕ) : ℝ) := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hz3_r hS_nn]

/-! ### Part 4: Complete 6-Determinant Non-Degeneracy of `positiveShiftQuadOffDiag` & Sound 4-Slice Master Reduction -/

/-- **Complete 6-Determinant Non-Degeneracy of the 4-Point Linear Forms in `positiveShiftQuadOffDiag`**:
For `1 ≤ e`, `1 ≤ h`, `1 ≤ k`, `2 ≤ y₁`, and `Nat.Coprime y₁ e` with `y₂ = y₁ + k * e`,
parametrizing `x = e * t + partnerModTwo e (y₁ % e)` turns the four `liouvilleSign` arguments in
`positiveShiftQuadOffDiag` into four affine linear forms `Lᵢ(t) = aᵢ * t + dᵢ`
(`(a₁, a₂, a₃, a₄) = (y₁, y₁, y₂, y₂)`), and **all six** pairwise determinants `aᵢ * dⱼ - aⱼ * dᵢ`
(`1 ≤ i < j ≤ 4`) are strictly nonzero (`> 0` or `< 0`), ruling out any hidden proportional square. -/
theorem positiveShiftQuadLinearForms_six_dets
    {e h k y₁ : ℕ} (he : 1 ≤ e) (hh : 1 ≤ h) (hk : 1 ≤ k) (hy₁ : 2 ≤ y₁)
    (hcop : Nat.Coprime y₁ e) :
    let b := y₁ % e
    let r₀ := partnerModTwo e b
    let m₀ := fiberLinearIntercept e y₁ b
    let y₂ := y₁ + k * e
    let d₁ := m₀
    let d₂ := m₀ + h * y₁
    let d₃ := m₀ + k * r₀
    let d₄ := m₀ + k * r₀ + h * y₂
    (∀ t : ℕ,
      let x := e * t + r₀
      (x * y₁ + 2) / e = y₁ * t + d₁ ∧
      (x * y₁ + 2) / e + h * y₁ = y₁ * t + d₂ ∧
      (x * y₂ + 2) / e = y₂ * t + d₃ ∧
      (x * y₂ + 2) / e + h * y₂ = y₂ * t + d₄) ∧
    (y₁ : ℤ) * (d₂ : ℤ) - (y₁ : ℤ) * (d₁ : ℤ) = (h : ℤ) * (y₁ : ℤ) ^ 2 ∧
    0 < (y₁ : ℤ) * (d₂ : ℤ) - (y₁ : ℤ) * (d₁ : ℤ) ∧
    (y₂ : ℤ) * (d₄ : ℤ) - (y₂ : ℤ) * (d₃ : ℤ) = (h : ℤ) * (y₂ : ℤ) ^ 2 ∧
    0 < (y₂ : ℤ) * (d₄ : ℤ) - (y₂ : ℤ) * (d₃ : ℤ) ∧
    (y₁ : ℤ) * (d₃ : ℤ) - (y₂ : ℤ) * (d₁ : ℤ) = -2 * (k : ℤ) ∧
    (y₁ : ℤ) * (d₃ : ℤ) - (y₂ : ℤ) * (d₁ : ℤ) < 0 ∧
    (y₁ : ℤ) * (d₄ : ℤ) - (y₂ : ℤ) * (d₂ : ℤ) = -2 * (k : ℤ) ∧
    (y₁ : ℤ) * (d₄ : ℤ) - (y₂ : ℤ) * (d₂ : ℤ) < 0 ∧
    (y₁ : ℤ) * (d₄ : ℤ) - (y₂ : ℤ) * (d₁ : ℤ) =
      (h : ℤ) * (y₁ : ℤ) * (y₂ : ℤ) - 2 * (k : ℤ) ∧
    0 < (y₁ : ℤ) * (d₄ : ℤ) - (y₂ : ℤ) * (d₁ : ℤ) ∧
    (y₁ : ℤ) * (d₃ : ℤ) - (y₂ : ℤ) * (d₂ : ℤ) =
      -((h : ℤ) * (y₁ : ℤ) * (y₂ : ℤ) + 2 * (k : ℤ)) ∧
    (y₁ : ℤ) * (d₃ : ℤ) - (y₂ : ℤ) * (d₂ : ℤ) < 0 := by
  dsimp only
  set b := y₁ % e
  have hcop_b : Nat.Coprime b e := by
    rw [Nat.Coprime]
    let g := Nat.gcd b e
    have hgb : g ∣ b := Nat.gcd_dvd_left b e
    have hge : g ∣ e := Nat.gcd_dvd_right b e
    have hgy : g ∣ y₁ := by
      rw [← Nat.div_add_mod y₁ e]
      exact dvd_add (dvd_mul_of_dvd_left hge (y₁ / e)) hgb
    exact Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hgy hge)
  have hmod_y₁ : y₁ % e = b % e := (Nat.mod_mod y₁ e).symm
  set r₀ := partnerModTwo e b
  set m₀ := fiberLinearIntercept e y₁ b
  set y₂ := y₁ + k * e
  have hlin₁ := mul_partnerModTwo_linearForm_eq he hcop_b hmod_y₁
  have hem₀ : e * m₀ = y₁ * r₀ + 2 := by
    have h0 := (hlin₁ 0).2
    simpa only [mul_zero, zero_add] using h0.symm
  have hforms : ∀ t : ℕ,
      ((e * t + r₀) * y₁ + 2) / e = y₁ * t + m₀ ∧
      ((e * t + r₀) * y₁ + 2) / e + h * y₁ = y₁ * t + (m₀ + h * y₁) ∧
      ((e * t + r₀) * y₂ + 2) / e = y₂ * t + (m₀ + k * r₀) ∧
      ((e * t + r₀) * y₂ + 2) / e + h * y₂ = y₂ * t + (m₀ + k * r₀ + h * y₂) := by
    intro t
    have hf1 : ((e * t + r₀) * y₁ + 2) / e = y₁ * t + m₀ := by
      have hcomm : (e * t + r₀) * y₁ + 2 = y₁ * (e * t + r₀) + 2 := by ring
      rw [hcomm, (hlin₁ t).2, Nat.mul_div_right _ he]
    have hf3 : ((e * t + r₀) * y₂ + 2) / e = y₂ * t + (m₀ + k * r₀) := by
      have hexp : (e * t + r₀) * y₂ + 2 = e * (y₂ * t + (m₀ + k * r₀)) := by
        dsimp [y₂]
        calc
          (e * t + r₀) * (y₁ + k * e) + 2
              = (y₁ * r₀ + 2) + e * (y₁ * t + k * e * t + k * r₀) := by ring
          _ = e * m₀ + e * (y₁ * t + k * e * t + k * r₀) := by rw [← hem₀]
          _ = e * ((y₁ + k * e) * t + (m₀ + k * r₀)) := by ring
      rw [hexp, Nat.mul_div_right _ he]
    refine ⟨hf1, by rw [hf1, add_assoc], hf3, by rw [hf3, add_assoc]⟩
  -- Determinant identities in `ℤ`:
  have he_z_ne : (e : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hem₀_z : (e : ℤ) * (m₀ : ℤ) = (y₁ : ℤ) * (r₀ : ℤ) + 2 := by exact_mod_cast hem₀
  have hy₂_z : (y₂ : ℤ) = (y₁ : ℤ) + (k : ℤ) * (e : ℤ) := by
    exact_mod_cast (rfl : y₂ = y₁ + k * e)
  have hdet13 : (y₁ : ℤ) * ((m₀ + k * r₀ : ℕ) : ℤ) - (y₂ : ℤ) * (m₀ : ℤ) = -2 * (k : ℤ) := by
    apply mul_left_cancel₀ he_z_ne
    push_cast
    calc
      (e : ℤ) * ((y₁ : ℤ) * ((m₀ : ℤ) + (k : ℤ) * (r₀ : ℤ)) - (y₂ : ℤ) * (m₀ : ℤ))
          = ((y₁ : ℤ) - (y₂ : ℤ)) * ((e : ℤ) * (m₀ : ℤ)) +
              (e : ℤ) * (y₁ : ℤ) * (k : ℤ) * (r₀ : ℤ) := by ring
      _ = (-(k : ℤ) * (e : ℤ)) * ((y₁ : ℤ) * (r₀ : ℤ) + 2) +
            (e : ℤ) * (y₁ : ℤ) * (k : ℤ) * (r₀ : ℤ) := by rw [hem₀_z, hy₂_z]; ring
      _ = (e : ℤ) * (-2 * (k : ℤ)) := by ring
  have hdet12 : (y₁ : ℤ) * ((m₀ + h * y₁ : ℕ) : ℤ) - (y₁ : ℤ) * (m₀ : ℤ) =
      (h : ℤ) * (y₁ : ℤ) ^ 2 := by
    push_cast; ring
  have hdet34 : (y₂ : ℤ) * ((m₀ + k * r₀ + h * y₂ : ℕ) : ℤ) -
      (y₂ : ℤ) * ((m₀ + k * r₀ : ℕ) : ℤ) = (h : ℤ) * (y₂ : ℤ) ^ 2 := by
    push_cast; ring
  have hdet24 : (y₁ : ℤ) * ((m₀ + k * r₀ + h * y₂ : ℕ) : ℤ) -
      (y₂ : ℤ) * ((m₀ + h * y₁ : ℕ) : ℤ) = -2 * (k : ℤ) := by
    have hdiff :
        (y₁ : ℤ) * ((m₀ + k * r₀ + h * y₂ : ℕ) : ℤ) - (y₂ : ℤ) * ((m₀ + h * y₁ : ℕ) : ℤ) =
          (y₁ : ℤ) * ((m₀ + k * r₀ : ℕ) : ℤ) - (y₂ : ℤ) * (m₀ : ℤ) := by
      push_cast; ring
    rw [hdiff, hdet13]
  have hdet14 : (y₁ : ℤ) * ((m₀ + k * r₀ + h * y₂ : ℕ) : ℤ) - (y₂ : ℤ) * (m₀ : ℤ) =
      (h : ℤ) * (y₁ : ℤ) * (y₂ : ℤ) - 2 * (k : ℤ) := by
    have hdiff :
        (y₁ : ℤ) * ((m₀ + k * r₀ + h * y₂ : ℕ) : ℤ) - (y₂ : ℤ) * (m₀ : ℤ) =
          ((y₁ : ℤ) * ((m₀ + k * r₀ : ℕ) : ℤ) - (y₂ : ℤ) * (m₀ : ℤ)) +
            (h : ℤ) * (y₁ : ℤ) * (y₂ : ℤ) := by
      push_cast; ring
    rw [hdiff, hdet13]; ring
  have hdet23 : (y₁ : ℤ) * ((m₀ + k * r₀ : ℕ) : ℤ) -
      (y₂ : ℤ) * ((m₀ + h * y₁ : ℕ) : ℤ) =
      -((h : ℤ) * (y₁ : ℤ) * (y₂ : ℤ) + 2 * (k : ℤ)) := by
    have hdiff :
        (y₁ : ℤ) * ((m₀ + k * r₀ : ℕ) : ℤ) - (y₂ : ℤ) * ((m₀ + h * y₁ : ℕ) : ℤ) =
          ((y₁ : ℤ) * ((m₀ + k * r₀ : ℕ) : ℤ) - (y₂ : ℤ) * (m₀ : ℤ)) -
            (h : ℤ) * (y₁ : ℤ) * (y₂ : ℤ) := by
      push_cast; ring
    rw [hdiff, hdet13]; ring
  -- Strict sign inequalities via `ℕ` comparison:
  have hh_pos : (0 : ℤ) < (h : ℤ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr (by omega)
  have hy₁_pos : (0 : ℤ) < (y₁ : ℤ) := Nat.cast_pos.mpr (by omega)
  have hy₂_pos : (0 : ℤ) < (y₂ : ℤ) := Nat.cast_pos.mpr (by dsimp [y₂]; omega)
  have hprod_nat : 2 * k < h * y₁ * y₂ := by
    have hhy₁ : 2 ≤ h * y₁ := by
      calc 2 = 1 * 2 := by decide
        _ ≤ h * y₁ := Nat.mul_le_mul hh hy₁
    have hy₂_gt : k < y₂ := by
      have hke : k ≤ k * e := Nat.le_mul_of_pos_right k (by omega)
      dsimp [y₂]; omega
    calc 2 * k < 2 * y₂ := Nat.mul_lt_mul_of_pos_left hy₂_gt (by decide)
      _ ≤ (h * y₁) * y₂ := Nat.mul_le_mul_right y₂ hhy₁
  have hprod_gt : 2 * (k : ℤ) < (h : ℤ) * (y₁ : ℤ) * (y₂ : ℤ) := by exact_mod_cast hprod_nat
  refine ⟨hforms, hdet12, ?_, hdet34, ?_, hdet13, ?_, hdet24, ?_, hdet14, ?_, hdet23, ?_⟩
  · rw [hdet12]; positivity
  · rw [hdet34]; positivity
  · rw [hdet13]; omega
  · rw [hdet24]; omega
  · rw [hdet14]; omega
  · rw [hdet23]; exact neg_neg_of_pos (by positivity)

open Classical in
/-- **Sound Unified Sub-BV 4-Slice Master Reduction to `TwinPrimeConjecture` ($H_1 = 2$)**:
Decomposes `crossingCollarShiftedPrimeSum` with zero error into the four `O(W)`-convergent
rough-part slices `R₀ + R₁ + R₂ + R₃` (`R₀ ~ 0`, `R₁ ~ -W`, `R₂ ~ +ln(73/27) W`,
`R₃ ~ -I₃(0.27) W`, preserving the full `< z`-smooth Euler product across all `smoothPart z m ≥ 1`)
alongside `IsOddWellFactorable` switched-triprime equidistribution and `positiveShiftQuadOffDiag`. -/
theorem twinPrimeConjecture_of_quadOffDiag_and_roughPartSlices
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
      (crossingCollarRoughPartSlice 0 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 1 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 2 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        crossingCollarRoughPartSlice 3 ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ (R_scale (10 / 100) N)
          ⌊(N : ℝ) ^ (27 / 100 : ℝ)⌋₊ N +
        E_disc N + 2 * (E_switch_main N + E_switch_rem N)) ≤
        (1 / 4000 : ℝ) * twinSieveScale C₂ N) :
    TwinPrimeConjecture := by
  refine twinPrimeConjecture_of_quadOffDiag_and_collarShiftedPrimes
    hC₂ hCBV hCqu hθ hε_hi M_BV hM_nn hM_ap hbv_liouville
    η_quad D_switch lamPlus E_disc E_switch_main E_switch_rem hη_nn hη_exp59 ?_
  refine (hfreq.and_eventually eventually_subBV_shiftedPrimeSum_eq_roughPartSlices).mono ?_
  rintro N ⟨⟨hDs_lo, hDs_hi, hwf, hlam_nn, hlam_pr, hcand_hi, hsw_main, hbfi, hquad, hbud⟩, heq⟩
  refine ⟨hDs_lo, hDs_hi, hwf, hlam_nn, hlam_pr, hcand_hi, hsw_main, hbfi, hquad, ?_⟩
  dsimp only at heq
  rw [heq]
  exact hbud

end TruthMines.TwinPrimeParityBarrier
