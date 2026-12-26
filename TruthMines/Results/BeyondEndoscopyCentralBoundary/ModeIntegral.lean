/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BeyondEndoscopyCentralBoundary.Statement
public import Mathlib.Analysis.Complex.AbsMax
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Circle-Integral Representations and Local Mode Estimates

Establishes the unit-circle integral representations, power-series convergence, parity properties,
analyticity on the open unit disk, uniform Schwarz/tail bounds, and the Chebyshev divided-difference
identity for `hankelModeSeries`, `localCentralFactor`, and `localSpectralFactor` across all
symmetric-power degrees `k ≥ 1`.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace TruthMines.Results.BeyondEndoscopyCentralBoundary

open Complex Metric Set Filter Topology
open scoped BigOperators Classical

/-- The `i`-th `SL₂` torus weight `2i - k` of `Sym^k(ℂ²)` (`0 ≤ i ≤ k`). -/
def torusWeight (k : ℕ) (i : Fin (k + 1)) : ℤ :=
  2 * (i.val : ℤ) - (k : ℤ)

/-- Finite set of exponent tuples `n : Fin (k + 1) → ℕ` of total degree `∑ i, n i = d`. -/
def degreeTuples (k d : ℕ) : Finset (Fin (k + 1) → ℕ) :=
  (Fintype.piFinset fun _ : Fin (k + 1) => Finset.range (d + 1)).filter
    fun n : Fin (k + 1) → ℕ => (∑ i : Fin (k + 1), n i) = d

lemma mem_degreeTuples_iff {k d : ℕ} {n : Fin (k + 1) → ℕ} :
    n ∈ degreeTuples k d ↔ (∑ i : Fin (k + 1), n i) = d := by
  simp only [degreeTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨fun h => h.2, fun h => ⟨fun i => Nat.lt_succ_of_le ?_, h⟩⟩
  rw [← h]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

lemma symWeightMultiplicity_eq_card_filter (k d : ℕ) (m : ℤ) :
    symWeightMultiplicity k d m =
      ((degreeTuples k d).filter fun n =>
        (∑ i : Fin (k + 1), (n i : ℤ) * torusWeight k i) = m).card := by
  unfold symWeightMultiplicity degreeTuples torusWeight
  rw [Finset.filter_filter]

lemma card_degreeTuples_le (k d : ℕ) :
    (degreeTuples k d).card ≤ (d + 1) ^ (k + 1) := by
  refine (Finset.card_filter_le _ _).trans ?_
  simp [Fintype.card_piFinset]

lemma abs_clebschGordanMultiplicity_le (k d a : ℕ) :
    |(clebschGordanMultiplicity k d a : ℝ)| ≤ ((d + 1 : ℝ) ^ (k + 1)) := by
  have h1 : (symWeightMultiplicity k d (2 * (a : ℤ)) : ℝ) ≤ (d + 1 : ℝ) ^ (k + 1) := by
    rw [symWeightMultiplicity_eq_card_filter]
    exact_mod_cast (Finset.card_filter_le _ _).trans (card_degreeTuples_le k d)
  have h2 : (symWeightMultiplicity k d (2 * (a : ℤ) + 2) : ℝ) ≤ (d + 1 : ℝ) ^ (k + 1) := by
    rw [symWeightMultiplicity_eq_card_filter]
    exact_mod_cast (Finset.card_filter_le _ _).trans (card_degreeTuples_le k d)
  have h10 : (0 : ℝ) ≤ (symWeightMultiplicity k d (2 * (a : ℤ)) : ℝ) := Nat.cast_nonneg _
  have h20 : (0 : ℝ) ≤ (symWeightMultiplicity k d (2 * (a : ℤ) + 2) : ℝ) := Nat.cast_nonneg _
  unfold clebschGordanMultiplicity
  push_cast
  rw [abs_le]
  constructor <;> linarith

/-! ## Boundary values at `d = 0`, `d = 1`, and odd parity -/

lemma symWeightMultiplicity_zero_deg (k : ℕ) (m : ℤ) :
    symWeightMultiplicity k 0 m = if m = 0 then 1 else 0 := by
  rw [symWeightMultiplicity_eq_card_filter]
  have hdeg : degreeTuples k 0 = {fun _ => 0} := by
    ext n
    rw [mem_degreeTuples_iff, Finset.mem_singleton,
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    exact ⟨fun h => funext fun i => h i (Finset.mem_univ i), fun h => by subst h; simp⟩
  rw [hdeg]
  by_cases hm : m = 0
  · subst hm
    rw [Finset.filter_singleton]
    simp
  · have h0 : (0 : ℤ) ≠ m := Ne.symm hm
    simp [Finset.filter_singleton, hm, h0]

lemma clebschGordanMultiplicity_zero_deg (k a : ℕ) :
    clebschGordanMultiplicity k 0 a = if a = 0 then 1 else 0 := by
  unfold clebschGordanMultiplicity
  rw [symWeightMultiplicity_zero_deg, symWeightMultiplicity_zero_deg]
  have h2 : 2 * (a : ℤ) + 2 ≠ 0 := by omega
  simp only [h2, ↓reduceIte]
  by_cases ha : a = 0
  · subst ha; simp
  · have ha2 : 2 * (a : ℤ) ≠ 0 := by omega
    simp [ha, ha2]

lemma clebschGordanMultiplicity_one_deg_zero_mode {k : ℕ} (hk : 1 ≤ k) :
    clebschGordanMultiplicity k 1 0 = 0 := by
  unfold clebschGordanMultiplicity
  simp only [Nat.cast_zero, mul_zero, zero_add]
  suffices h : symWeightMultiplicity k 1 0 = symWeightMultiplicity k 1 2 by
    omega
  rw [symWeightMultiplicity_eq_card_filter, symWeightMultiplicity_eq_card_filter]
  have hdeg : degreeTuples k 1 = Finset.univ.image (fun j : Fin (k + 1) => Pi.single j 1) := by
    ext n
    rw [mem_degreeTuples_iff, Finset.mem_image]
    constructor
    · intro hsum
      obtain ⟨j, _, hjne⟩ : ∃ j ∈ (Finset.univ : Finset (Fin (k + 1))), n j ≠ 0 := by
        by_contra! hall
        have : ∑ i : Fin (k + 1), n i = 0 := Finset.sum_eq_zero hall
        omega
      refine ⟨j, Finset.mem_univ j, funext fun i => ?_⟩
      have hadd : n j + ∑ x ∈ Finset.univ.erase j, n x = 1 :=
        (Finset.add_sum_erase Finset.univ n (Finset.mem_univ j)).trans hsum
      have hnj_pos : 1 ≤ n j := Nat.one_le_iff_ne_zero.mpr hjne
      have hrest : ∑ x ∈ Finset.univ.erase j, n x = 0 := by omega
      have hnj1 : n j = 1 := by omega
      by_cases hij : i = j
      · subst hij
        simp [Pi.single_eq_same, hnj1]
      · have hi0 : n i = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hrest i
            (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
        simp [hi0, Pi.single_eq_of_ne hij]
    · rintro ⟨j, _, rfl⟩
      simp
  have hinj : Function.Injective (fun j : Fin (k + 1) => (Pi.single j 1 : Fin (k + 1) → ℕ)) := by
    intro j₁ j₂ h
    by_contra hne
    have := congrFun h j₁
    simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
  rw [hdeg, Finset.filter_image, Finset.filter_image,
    Finset.card_image_of_injective _ hinj, Finset.card_image_of_injective _ hinj]
  have hwt (j : Fin (k + 1)) :
      (∑ i : Fin (k + 1), ((Pi.single j 1 : Fin (k + 1) → ℕ) i : ℤ) * torusWeight k i) =
        2 * (j.val : ℤ) - (k : ℤ) := by
    rw [Finset.sum_eq_single j]
    · simp [torusWeight]
    · intro i _ hij; simp [Pi.single_eq_of_ne hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  simp_rw [hwt]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hm1 : 1 ≤ m := by omega
    have h0 : (Finset.univ.filter fun j : Fin (m + m + 1) =>
        2 * (j.val : ℤ) - ((m + m : ℕ) : ℤ) = 0) = {⟨m, by omega⟩} := by
      ext ⟨j, hj⟩; simp; omega
    have h2 : (Finset.univ.filter fun j : Fin (m + m + 1) =>
        2 * (j.val : ℤ) - ((m + m : ℕ) : ℤ) = 2) = {⟨m + 1, by omega⟩} := by
      ext ⟨j, hj⟩; simp; omega
    rw [h0, h2, Finset.card_singleton, Finset.card_singleton]
  · have h0 : (Finset.univ.filter fun j : Fin (2 * m + 1 + 1) =>
        2 * (j.val : ℤ) - ((2 * m + 1 : ℕ) : ℤ) = 0) = ∅ := by
      ext ⟨j, hj⟩; simp; omega
    have h2 : (Finset.univ.filter fun j : Fin (2 * m + 1 + 1) =>
        2 * (j.val : ℤ) - ((2 * m + 1 : ℕ) : ℤ) = 2) = ∅ := by
      ext ⟨j, hj⟩; simp; omega
    rw [h0, h2]

lemma symWeightMultiplicity_eq_zero_of_odd_deg {k d : ℕ} (hk : Odd k) (hd : Odd d) {m : ℤ}
    (hm : Even m) :
    symWeightMultiplicity k d m = 0 := by
  rw [symWeightMultiplicity_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro n hn heq
  rw [mem_degreeTuples_iff] at hn
  obtain ⟨k₀, rfl⟩ := hk
  obtain ⟨d₀, rfl⟩ := hd
  obtain ⟨m₀, rfl⟩ := hm
  have hmod : (∑ i : Fin (2 * k₀ + 1 + 1), (n i : ℤ) * torusWeight (2 * k₀ + 1) i) % 2 = 1 := by
    have h1 : (∑ i : Fin (2 * k₀ + 1 + 1), (n i : ℤ) * torusWeight (2 * k₀ + 1) i) =
        2 * (∑ i : Fin (2 * k₀ + 1 + 1), (n i : ℤ) * ((i.val : ℤ) - (k₀ : ℤ))) -
          (∑ i : Fin (2 * k₀ + 1 + 1), (n i : ℤ)) := by
      simp only [torusWeight, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hnsum : (∑ i : Fin (2 * k₀ + 1 + 1), (n i : ℤ)) = 2 * (d₀ : ℤ) + 1 := by
      exact_mod_cast hn
    rw [h1, hnsum]
    omega
  rw [heq] at hmod
  omega

lemma clebschGordanMultiplicity_eq_zero_of_odd_deg {k d : ℕ} (hk : Odd k) (hd : Odd d) (a : ℕ) :
    clebschGordanMultiplicity k d a = 0 := by
  unfold clebschGordanMultiplicity
  rw [symWeightMultiplicity_eq_zero_of_odd_deg hk hd ⟨a, by ring⟩,
    symWeightMultiplicity_eq_zero_of_odd_deg hk hd ⟨a + 1, by ring⟩]
  simp

/-! ## Unit-circle Laurent extraction and mode generating series -/

/-- Homogeneous degree-`d` character polynomial on `ℂˣ`:
`∑_{∑ n_i = d} z^{∑ n_i (2i - k)}`. -/
def homogSlice (k d : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ degreeTuples k d, z ^ (∑ i : Fin (k + 1), (n i : ℤ) * torusWeight k i)

lemma norm_homogSlice_le_of_norm_eq_one (k d : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖homogSlice k d z‖ ≤ ((d + 1 : ℝ) ^ (k + 1)) := by
  unfold homogSlice
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ n ∈ degreeTuples k d,
      ‖z ^ (∑ i : Fin (k + 1), (n i : ℤ) * torusWeight k i)‖ = 1 := by
    intro n _
    rw [norm_zpow, hz, one_zpow]
  rw [Finset.sum_congr rfl fun n hn => h1 n hn, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_degreeTuples_le k d

lemma circleIntegral_zpow_unit (m : ℤ) :
    (∮ z in C((0 : ℂ), 1), z ^ m) = if m = -1 then 2 * Real.pi * Complex.I else 0 := by
  split_ifs with hm
  · subst hm
    simpa [zpow_neg_one] using
      circleIntegral.integral_sub_center_inv (0 : ℂ) (one_ne_zero : (1 : ℝ) ≠ 0)
  · simpa using circleIntegral.integral_sub_zpow_of_ne hm (0 : ℂ) (0 : ℂ) (1 : ℝ)

lemma circleIntegrable_zpow_unit (m : ℤ) :
    CircleIntegrable (fun z : ℂ => z ^ m) 0 1 := by
  refine ContinuousOn.circleIntegrable (by norm_num) ?_
  intro z hz
  have hz0 : z ≠ 0 := by intro h0; subst h0; simp at hz
  exact (continuousAt_zpow₀ z m (Or.inl hz0)).continuousWithinAt

lemma circleIntegral_extract_clebschGordan (k d a : ℕ) :
    (2 * Real.pi * Complex.I)⁻¹ *
        (∮ z in C((0 : ℂ), 1),
          z ^ (-2 * (a : ℤ) - 1) * (1 - z ^ (-2 : ℤ)) * homogSlice k d z) =
      (clebschGordanMultiplicity k d a : ℂ) := by
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  let g : (Fin (k + 1) → ℕ) → ℂ → ℂ := fun n z =>
    z ^ ((∑ i : Fin (k + 1), (n i : ℤ) * torusWeight k i) - 2 * (a : ℤ) - 1) -
      z ^ ((∑ i : Fin (k + 1), (n i : ℤ) * torusWeight k i) - 2 * (a : ℤ) - 3)
  have hcongr : EqOn
      (fun z : ℂ => z ^ (-2 * (a : ℤ) - 1) * (1 - z ^ (-2 : ℤ)) * homogSlice k d z)
      (fun z : ℂ => ∑ n ∈ degreeTuples k d, g n z)
      (sphere (0 : ℂ) 1) := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h0; subst h0; simp at hz
    dsimp only [g]
    unfold homogSlice
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hmul1 : z ^ (-2 * (a : ℤ) - 1) * z ^ (∑ i : Fin (k + 1), (n i : ℤ) * torusWeight k i) =
        z ^ ((∑ i : Fin (k + 1), (n i : ℤ) * torusWeight k i) - 2 * (a : ℤ) - 1) := by
      rw [← zpow_add₀ hz0]; congr 1; ring
    have hmul2 : z ^ (-2 * (a : ℤ) - 1) * z ^ (-2 : ℤ) *
          z ^ (∑ i : Fin (k + 1), (n i : ℤ) * torusWeight k i) =
        z ^ ((∑ i : Fin (k + 1), (n i : ℤ) * torusWeight k i) - 2 * (a : ℤ) - 3) := by
      rw [← zpow_add₀ hz0, ← zpow_add₀ hz0]; congr 1; ring
    linear_combination hmul1 - hmul2
  have hint_g : ∀ n ∈ degreeTuples k d, CircleIntegrable (g n) 0 1 := fun n _ =>
    (circleIntegrable_zpow_unit _).sub (circleIntegrable_zpow_unit _)
  have hsum_int : (∮ z in C((0 : ℂ), 1), ∑ n ∈ degreeTuples k d, g n z) =
      ∑ n ∈ degreeTuples k d, (∮ z in C((0 : ℂ), 1), g n z) :=
    circleIntegral.integral_fun_sum hint_g
  rw [circleIntegral.integral_congr zero_le_one hcongr, hsum_int]
  have hterm (n : Fin (k + 1) → ℕ) :
      (∮ z in C((0 : ℂ), 1), g n z) =
      (2 * Real.pi * Complex.I) *
        ((if (∑ i : Fin (k + 1), (n i : ℤ) * torusWeight k i) = 2 * (a : ℤ) then 1 else 0) -
         (if (∑ i : Fin (k + 1), (n i : ℤ) * torusWeight k i) = 2 * (a : ℤ) + 2 then 1 else 0)) := by
    dsimp only [g]
    rw [circleIntegral.integral_sub (circleIntegrable_zpow_unit _) (circleIntegrable_zpow_unit _),
      circleIntegral_zpow_unit, circleIntegral_zpow_unit]
    have c1 : ((∑ i : Fin (k + 1), (n i : ℤ) * torusWeight k i) - 2 * (a : ℤ) - 1 = -1) ↔
        (∑ i : Fin (k + 1), (n i : ℤ) * torusWeight k i) = 2 * (a : ℤ) := by omega
    have c2 : ((∑ i : Fin (k + 1), (n i : ℤ) * torusWeight k i) - 2 * (a : ℤ) - 3 = -1) ↔
        (∑ i : Fin (k + 1), (n i : ℤ) * torusWeight k i) = 2 * (a : ℤ) + 2 := by omega
    simp only [c1, c2]
    split_ifs <;> ring
  simp_rw [hterm, ← Finset.mul_sum, inv_mul_cancel_left₀ hpi, Finset.sum_sub_distrib]
  unfold clebschGordanMultiplicity
  rw [symWeightMultiplicity_eq_card_filter, symWeightMultiplicity_eq_card_filter]
  push_cast
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Polynomial-times-geometric series summability for `0 ≤ r < 1`. -/
lemma summable_pow_succ_mul_pow (m : ℕ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun d : ℕ => ((d + 1 : ℝ) ^ m) * r ^ d) := by
  have hnr : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hs1 : Summable (fun d : ℕ => (2 : ℝ) ^ m * ((d : ℝ) ^ m * r ^ d)) :=
    (summable_pow_mul_geometric_of_norm_lt_one m hnr).mul_left ((2 : ℝ) ^ m)
  have hs2 : Summable (fun d : ℕ => r ^ d) := summable_geometric_of_lt_one hr0 hr1
  refine (hs1.add hs2).of_nonneg_of_le (fun d => by positivity) fun d => ?_
  rcases eq_or_ne d 0 with rfl | hd0
  · simp
  · have hd1 : (d + 1 : ℝ) ≤ 2 * (d : ℝ) := by
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd0
      linarith
    have hpow : (d + 1 : ℝ) ^ m ≤ (2 : ℝ) ^ m * (d : ℝ) ^ m := by
      calc (d + 1 : ℝ) ^ m ≤ (2 * (d : ℝ)) ^ m := pow_le_pow_left₀ (by positivity) hd1 m
        _ = (2 : ℝ) ^ m * (d : ℝ) ^ m := mul_pow 2 (d : ℝ) m
    have hmul : ((d + 1 : ℝ) ^ m) * r ^ d ≤ (2 : ℝ) ^ m * ((d : ℝ) ^ m * r ^ d) := by
      calc ((d + 1 : ℝ) ^ m) * r ^ d ≤ ((2 : ℝ) ^ m * (d : ℝ) ^ m) * r ^ d :=
            mul_le_mul_of_nonneg_right hpow (pow_nonneg hr0 d)
        _ = (2 : ℝ) ^ m * ((d : ℝ) ^ m * r ^ d) := by ring
    exact hmul.trans (le_add_of_nonneg_right (pow_nonneg hr0 d))

lemma summable_hankelModeSeries (k a : ℕ) {X : ℂ} (hX : ‖X‖ < 1) :
    Summable (fun d : ℕ => (clebschGordanMultiplicity k d a : ℂ) * X ^ d) := by
  refine Summable.of_norm ?_
  refine (summable_pow_succ_mul_pow (k + 1) (norm_nonneg X) hX).of_nonneg_of_le
    (fun _ => norm_nonneg _) fun d => ?_
  rw [norm_mul, norm_pow, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast abs_clebschGordanMultiplicity_le k d a)
    (pow_nonneg (norm_nonneg X) d)

lemma hankelModeSeries_zero_arg (k a : ℕ) :
    hankelModeSeries k a 0 = if a = 0 then 1 else 0 := by
  unfold hankelModeSeries
  rw [tsum_eq_single 0]
  · simp [clebschGordanMultiplicity_zero_deg]
  · intro d hd
    simp [zero_pow hd]

lemma hankelModeSeries_neg_of_odd {k : ℕ} (hk : Odd k) (a : ℕ) (X : ℂ) :
    hankelModeSeries k a (-X) = hankelModeSeries k a X := by
  unfold hankelModeSeries
  congr 1; ext d
  rcases Nat.even_or_odd d with hd | hd
  · rw [hd.neg_pow]
  · rw [clebschGordanMultiplicity_eq_zero_of_odd_deg hk hd a]; simp

/-! ## Product expansion of `∏_{i=0}^k (1 - X z^{2i - k})⁻¹` on the unit circle -/

private lemma finset_zpow_sum {ι : Type*} (s : Finset ι) (f : ι → ℤ) {z : ℂ} (hz : z ≠ 0) :
    ∏ i ∈ s, z ^ f i = z ^ (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons, ih, zpow_add₀ hz]

private lemma finset_prod_nonneg_real {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∏ i ∈ s, f i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons]
    exact mul_nonneg (hf a (Finset.mem_cons.mpr (Or.inl rfl)))
      (ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.prod_cons]
    have hf_s_fn : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi))
    have hfg_s_fn : ∀ i ∈ s, f i ≤ g i := fun i hi => hfg i (Finset.mem_cons.mpr (Or.inr hi))
    have ha_mem : a ∈ Finset.cons a s ha := Finset.mem_cons.mpr (Or.inl rfl)
    exact mul_le_mul (hfg a ha_mem) (ih hf_s_fn hfg_s_fn)
      (finset_prod_nonneg_real s f hf_s_fn)
      ((hf a ha_mem).trans (hfg a ha_mem))

private lemma continuousAt_finsetSum_complex {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) z) :
    ContinuousAt (fun w => ∑ i ∈ s, f i w) z := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuousAt_const
  | cons a s ha ih =>
    simp_rw [Finset.sum_cons]
    exact (hf a (Finset.mem_cons.mpr (Or.inl rfl))).add
      (ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))

private lemma continuousAt_finsetProd_complex {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) z) :
    ContinuousAt (fun w => ∏ i ∈ s, f i w) z := by
  induction s using Finset.cons_induction with
  | empty => simpa using continuousAt_const
  | cons a s ha ih =>
    simp_rw [Finset.prod_cons]
    exact (hf a (Finset.mem_cons.mpr (Or.inl rfl))).mul
      (ih fun i hi => hf i (Finset.mem_cons.mpr (Or.inr hi)))

private lemma partialProd_eq_sum_tuples (m D : ℕ) (w : Fin m → ℂ) :
    ∏ i : Fin m, (∑ c ∈ Finset.range (D + 1), (w i) ^ c) =
      ∑ n ∈ Fintype.piFinset (fun _ : Fin m => Finset.range (D + 1)),
        ∏ i : Fin m, (w i) ^ (n i) := by
  have h1 : ∀ i : Fin m, ∑ c ∈ Finset.range (D + 1), (w i) ^ c =
      ∑ c : Fin (D + 1), (w i) ^ c.val :=
    fun i => (Fin.sum_univ_eq_sum_range (fun c => (w i) ^ c) (D + 1)).symm
  simp_rw [h1]
  rw [Fintype.prod_sum (fun (i : Fin m) (c : Fin (D + 1)) => (w i) ^ c.val)]
  refine Finset.sum_bij (fun (n : Fin m → Fin (D + 1)) _ => fun i => (n i).val) ?_ ?_ ?_ ?_
  · intro n _
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_range.mpr (n i).isLt
  · intro n₁ _ n₂ _ h
    ext i
    exact congrFun h i
  · intro n hn
    rw [Fintype.mem_piFinset] at hn
    refine ⟨fun i => ⟨n i, Finset.mem_range.mp (hn i)⟩, Finset.mem_univ _, rfl⟩
  · intro _ _; rfl

lemma hasSum_homogSlice_unitCircle (k : ℕ) {X z : ℂ} (hX : ‖X‖ < 1) (hz : ‖z‖ = 1) :
    HasSum (fun d : ℕ => X ^ d * homogSlice k d z)
      (∏ i : Fin (k + 1), (1 - X * z ^ torusWeight k i)⁻¹) := by
  have hz0 : z ≠ 0 := by intro h0; subst h0; simp at hz
  let w : Fin (k + 1) → ℂ := fun i => X * z ^ torusWeight k i
  have hw_norm (i : Fin (k + 1)) : ‖w i‖ = ‖X‖ := by
    rw [norm_mul, norm_zpow, hz, one_zpow, mul_one]
  have hsumm : Summable (fun d : ℕ => X ^ d * homogSlice k d z) := by
    refine Summable.of_norm ?_
    refine (summable_pow_succ_mul_pow (k + 1) (norm_nonneg X) hX).of_nonneg_of_le
      (fun _ => norm_nonneg _) fun d => ?_
    rw [norm_mul, norm_pow, mul_comm (‖X‖ ^ d)]
    exact mul_le_mul_of_nonneg_right (norm_homogSlice_le_of_norm_eq_one k d hz)
      (pow_nonneg (norm_nonneg X) d)
  rw [Summable.hasSum_iff_tendsto_nat hsumm, ← tendsto_add_atTop_iff_nat 1]
  have hprod_lim : Tendsto (fun D : ℕ => ∏ i : Fin (k + 1), ∑ c ∈ Finset.range (D + 1), (w i) ^ c)
      atTop (𝓝 (∏ i : Fin (k + 1), (1 - w i)⁻¹)) := by
    refine tendsto_finsetProd Finset.univ fun i _ => ?_
    have hgeom := hasSum_geometric_of_norm_lt_one (show ‖w i‖ < 1 by rw [hw_norm]; exact hX)
    exact hgeom.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hterm_eq (n : Fin (k + 1) → ℕ) :
      ∏ i : Fin (k + 1), (w i) ^ (n i) =
        X ^ (∑ i : Fin (k + 1), n i) * z ^ (∑ i : Fin (k + 1), (n i : ℤ) * torusWeight k i) := by
    simp only [w, mul_pow, Finset.prod_mul_distrib]
    congr 1
    · exact Finset.prod_pow_eq_pow_sum Finset.univ n X
    · have hzp (i : Fin (k + 1)) :
          (z ^ torusWeight k i) ^ (n i) = z ^ ((n i : ℤ) * torusWeight k i) := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm]
      simp_rw [hzp]
      exact finset_zpow_sum Finset.univ (fun i => (n i : ℤ) * torusWeight k i) hz0
  have hdiff_zero : Tendsto
      (fun D : ℕ =>
        (∏ i : Fin (k + 1), ∑ c ∈ Finset.range (D + 1), (w i) ^ c) -
          ∑ d ∈ Finset.range (D + 1), X ^ d * homogSlice k d z)
      atTop (𝓝 0) := by
    let B : ℕ → ℝ := fun d => ((d + 1 : ℝ) ^ (k + 1)) * ‖X‖ ^ d
    have hBsumm : Summable B := summable_pow_succ_mul_pow (k + 1) (norm_nonneg X) hX
    have htail : Tendsto (fun D : ℕ => ∑' d : ℕ, B (d + (D + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun M : ℕ => (∑' d : ℕ, B d) - ∑ d ∈ Finset.range M, B d) atTop (𝓝 0) := by
        have hsub := (tendsto_const_nhds (x := ∑' d : ℕ, B d)).sub hBsumm.hasSum.tendsto_sum_nat
        simpa only [sub_self] using hsub
      refine (h1.comp (tendsto_add_atTop_nat 1)).congr fun D => ?_
      dsimp
      have hsplit := hBsumm.sum_add_tsum_nat_add (D + 1)
      linarith
    refine squeeze_zero_norm' ?_ htail
    refine Eventually.of_forall fun D => ?_
    rw [partialProd_eq_sum_tuples]
    let cube := Fintype.piFinset (fun _ : Fin (k + 1) => Finset.range (D + 1))
    let low := cube.filter (fun n : Fin (k + 1) → ℕ => ∑ i, n i ≤ D)
    let high := cube.filter (fun n : Fin (k + 1) → ℕ => ¬ ∑ i, n i ≤ D)
    have hsplit : ∑ n ∈ cube, ∏ i, (w i) ^ (n i) =
        (∑ n ∈ low, ∏ i, (w i) ^ (n i)) + (∑ n ∈ high, ∏ i, (w i) ^ (n i)) :=
      (Finset.sum_filter_add_sum_filter_not cube (fun n => ∑ i, n i ≤ D) _).symm
    have hlow_eq : ∑ n ∈ low, ∏ i, (w i) ^ (n i) =
        ∑ d ∈ Finset.range (D + 1), X ^ d * homogSlice k d z := by
      have hbij : low = (Finset.range (D + 1)).biUnion (fun d => degreeTuples k d) := by
        ext n
        simp only [low, cube, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
          Finset.mem_biUnion, mem_degreeTuples_iff]
        constructor
        · rintro ⟨_, hle⟩
          exact ⟨∑ i, n i, Nat.lt_succ_of_le hle, rfl⟩
        · rintro ⟨d, hd, rfl⟩
          refine ⟨fun i => (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)).trans_lt hd, Nat.le_of_lt_succ hd⟩
      have hdisj : ((Finset.range (D + 1) : Set ℕ)).PairwiseDisjoint (degreeTuples k) := by
        intro d₁ _ d₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro n hn₁ hn₂
        exact hne ((mem_degreeTuples_iff.mp hn₁).symm.trans (mem_degreeTuples_iff.mp hn₂))
      rw [hbij, Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun d _ => ?_
      unfold homogSlice
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hterm_eq, mem_degreeTuples_iff.mp hn]
    rw [hsplit, hlow_eq, add_sub_cancel_left]
    have hhigh_sub : high ⊆ (Finset.range ((k + 1) * D + 1)).biUnion
        (fun m => degreeTuples k (m + (D + 1))) := by
      intro n hn
      simp only [high, cube, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, not_le] at hn
      rw [Finset.mem_biUnion]
      have hmax : ∑ i : Fin (k + 1), n i ≤ (k + 1) * D := by
        calc ∑ i : Fin (k + 1), n i ≤ ∑ _i : Fin (k + 1), D :=
              Finset.sum_le_sum fun i _ => Nat.le_of_lt_succ (hn.1 i)
          _ = (k + 1) * D := by simp
      refine ⟨(∑ i, n i) - (D + 1), Finset.mem_range.mpr (by omega), ?_⟩
      rw [mem_degreeTuples_iff]
      omega
    have hdisj2 : ((Finset.range ((k + 1) * D + 1) : Set ℕ)).PairwiseDisjoint
        (fun m => degreeTuples k (m + (D + 1))) := by
      intro m₁ _ m₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro n hn₁ hn₂
      have := (mem_degreeTuples_iff.mp hn₁).symm.trans (mem_degreeTuples_iff.mp hn₂)
      omega
    calc ‖∑ n ∈ high, ∏ i, (w i) ^ (n i)‖
        ≤ ∑ n ∈ high, ‖∏ i, (w i) ^ (n i)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ (Finset.range ((k + 1) * D + 1)).biUnion (fun m => degreeTuples k (m + (D + 1))),
            ‖∏ i, (w i) ^ (n i)‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hhigh_sub (fun _ _ _ => norm_nonneg _)
      _ = ∑ m ∈ Finset.range ((k + 1) * D + 1),
            ∑ n ∈ degreeTuples k (m + (D + 1)), ‖∏ i, (w i) ^ (n i)‖ :=
          Finset.sum_biUnion hdisj2
      _ ≤ ∑ m ∈ Finset.range ((k + 1) * D + 1), B (m + (D + 1)) := by
          refine Finset.sum_le_sum fun m _ => ?_
          have hnorm_n : ∀ n ∈ degreeTuples k (m + (D + 1)),
              ‖∏ i, (w i) ^ (n i)‖ = ‖X‖ ^ (m + (D + 1)) := by
            intro n hn
            rw [hterm_eq, norm_mul, norm_pow, norm_zpow, hz, one_zpow, mul_one,
              mem_degreeTuples_iff.mp hn]
          rw [Finset.sum_congr rfl hnorm_n, Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_degreeTuples_le k (m + (D + 1)))
            (pow_nonneg (norm_nonneg X) _)
      _ ≤ ∑' m : ℕ, B (m + (D + 1)) :=
          (hBsumm.comp_injective (add_left_injective (D + 1))).sum_le_tsum _
            (fun m _ => by positivity)
  have hsub := hprod_lim.sub hdiff_zero
  simpa only [sub_zero, sub_sub_cancel] using hsub

/-- Exact unit-circle integral formula for `hankelModeSeries k a X` on `‖X‖ < 1`. -/
theorem hankelModeSeries_eq_circleIntegral (k a : ℕ) {X : ℂ} (hX : ‖X‖ < 1) :
    hankelModeSeries k a X =
      (2 * Real.pi * Complex.I)⁻¹ *
        (∮ z in C((0 : ℂ), 1),
          z ^ (-2 * (a : ℤ) - 1) * (1 - z ^ (-2 : ℤ)) *
            (∏ i : Fin (k + 1), (1 - X * z ^ torusWeight k i)⁻¹)) := by
  unfold hankelModeSeries
  have hs := summable_hankelModeSeries k a hX
  apply tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
  have hpart (D : ℕ) :
      ∑ d ∈ Finset.range D, (clebschGordanMultiplicity k d a : ℂ) * X ^ d =
        (2 * Real.pi * Complex.I)⁻¹ *
          (∮ z in C((0 : ℂ), 1),
            ∑ d ∈ Finset.range D,
              z ^ (-2 * (a : ℤ) - 1) * (1 - z ^ (-2 : ℤ)) * (X ^ d * homogSlice k d z)) := by
    let f : ℕ → ℂ → ℂ := fun d z =>
      z ^ (-2 * (a : ℤ) - 1) * (1 - z ^ (-2 : ℤ)) * (X ^ d * homogSlice k d z)
    have hint (d : ℕ) : CircleIntegrable (f d) 0 1 := by
      refine ContinuousOn.circleIntegrable zero_le_one fun z hz => ?_
      have hz0 : z ≠ 0 := by intro h0; subst h0; simp at hz
      refine (((continuousAt_zpow₀ z _ (Or.inl hz0)).mul
        (continuousAt_const.sub (continuousAt_zpow₀ z _ (Or.inl hz0)))).mul
        (continuousAt_const.mul ?_)).continuousWithinAt
      unfold homogSlice
      exact continuousAt_finsetSum_complex _ fun n _ => continuousAt_zpow₀ z _ (Or.inl hz0)
    change _ = (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C((0 : ℂ), 1), ∑ d ∈ Finset.range D, f d z)
    rw [circleIntegral.integral_fun_sum fun d _ => hint d, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hpull : (∮ z in C((0 : ℂ), 1), f d z) =
        X ^ d * (∮ z in C((0 : ℂ), 1),
          z ^ (-2 * (a : ℤ) - 1) * (1 - z ^ (-2 : ℤ)) * homogSlice k d z) := by
      rw [← circleIntegral.integral_const_mul]
      refine circleIntegral.integral_congr zero_le_one fun z _ => by dsimp [f]; ring
    rw [hpull, ← mul_assoc, mul_comm ((2 * Real.pi * Complex.I)⁻¹) (X ^ d), mul_assoc,
      circleIntegral_extract_clebschGordan, mul_comm]
  simp_rw [hpart]
  refine Tendsto.const_mul _ ?_
  let F : ℂ → ℂ := fun z =>
    z ^ (-2 * (a : ℤ) - 1) * (1 - z ^ (-2 : ℤ)) *
      (∏ i : Fin (k + 1), (1 - X * z ^ torusWeight k i)⁻¹)
  have hF_int : CircleIntegrable F 0 1 := by
    refine ContinuousOn.circleIntegrable zero_le_one fun z hz => ?_
    have hz1 : ‖z‖ = 1 := by simpa using hz
    have hz0 : z ≠ 0 := by intro h0; subst h0; simp at hz1
    refine (((continuousAt_zpow₀ z _ (Or.inl hz0)).mul
      (continuousAt_const.sub (continuousAt_zpow₀ z _ (Or.inl hz0)))).mul ?_).continuousWithinAt
    refine continuousAt_finsetProd_complex _ fun i _ => ContinuousAt.inv₀ ?_ ?_
    · exact continuousAt_const.sub (continuousAt_const.mul (continuousAt_zpow₀ z _ (Or.inl hz0)))
    · intro hzero
      have h1 : X * z ^ torusWeight k i = 1 := by linear_combination -hzero
      have : ‖X * z ^ torusWeight k i‖ = 1 := by rw [h1, norm_one]
      rw [norm_mul, norm_zpow, hz1, one_zpow, mul_one] at this
      linarith
  let B : ℕ → ℝ := fun d => 2 * (((d + 1 : ℝ) ^ (k + 1)) * ‖X‖ ^ d)
  have hBsumm : Summable B :=
    (summable_pow_succ_mul_pow (k + 1) (norm_nonneg X) hX).mul_left 2
  have htail : Tendsto (fun D : ℕ => (2 * Real.pi * 1) * ∑' d : ℕ, B (d + D)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun D : ℕ => ∑' d : ℕ, B (d + D)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun D : ℕ => (∑' d : ℕ, B d) - ∑ d ∈ Finset.range D, B d) atTop (𝓝 0) := by
        have hsub := (tendsto_const_nhds (x := ∑' d : ℕ, B d)).sub hBsumm.hasSum.tendsto_sum_nat
        simpa only [sub_self] using hsub
      refine h1.congr fun D => ?_
      have hsp := hBsumm.sum_add_tsum_nat_add D
      linarith
    simpa using h0.const_mul (2 * Real.pi * 1)
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ htail
  refine Eventually.of_forall fun D => ?_
  have hint_part : CircleIntegrable
      (fun z : ℂ => ∑ d ∈ Finset.range D,
        z ^ (-2 * (a : ℤ) - 1) * (1 - z ^ (-2 : ℤ)) * (X ^ d * homogSlice k d z)) 0 1 := by
    refine ContinuousOn.circleIntegrable zero_le_one fun z hz => ?_
    have hz0 : z ≠ 0 := by intro h0; subst h0; simp at hz
    refine (continuousAt_finsetSum_complex _ fun d _ => ?_).continuousWithinAt
    refine ((continuousAt_zpow₀ z _ (Or.inl hz0)).mul
      (continuousAt_const.sub (continuousAt_zpow₀ z _ (Or.inl hz0)))).mul
      (continuousAt_const.mul ?_)
    unfold homogSlice
    exact continuousAt_finsetSum_complex _ fun n _ => continuousAt_zpow₀ z _ (Or.inl hz0)
  rw [← circleIntegral.integral_sub hint_part hF_int]
  refine circleIntegral.norm_integral_le_of_norm_le_const zero_le_one fun z hz => ?_
  have hz1 : ‖z‖ = 1 := by simpa using hz
  have hsum_z := (hasSum_homogSlice_unitCircle k hX hz1).mul_left
    (z ^ (-2 * (a : ℤ) - 1) * (1 - z ^ (-2 : ℤ)))
  have htsum_eq := hsum_z.tsum_eq.symm
  dsimp [F]
  rw [htsum_eq, ← hsum_z.summable.sum_add_tsum_nat_add D, sub_add_cancel_left, norm_neg]
  have hnorm_fac : ‖z ^ (-2 * (a : ℤ) - 1) * (1 - z ^ (-2 : ℤ))‖ ≤ 2 := by
    rw [norm_mul, norm_zpow, hz1, one_zpow, one_mul]
    calc ‖1 - z ^ (-2 : ℤ)‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ (-2 : ℤ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, norm_zpow, hz1, one_zpow]; norm_num
  have hterm_le (d : ℕ) :
      ‖z ^ (-2 * (a : ℤ) - 1) * (1 - z ^ (-2 : ℤ)) * (X ^ (d + D) * homogSlice k (d + D) z)‖ ≤
        B (d + D) := by
    rw [norm_mul (z ^ (-2 * (a : ℤ) - 1) * (1 - z ^ (-2 : ℤ))),
      norm_mul (X ^ (d + D)), norm_pow]
    calc ‖z ^ (-2 * (a : ℤ) - 1) * (1 - z ^ (-2 : ℤ))‖ *
            (‖X‖ ^ (d + D) * ‖homogSlice k (d + D) z‖)
        ≤ 2 * (‖X‖ ^ (d + D) * (((d + D : ℕ) + 1 : ℝ) ^ (k + 1))) := by
          refine mul_le_mul hnorm_fac ?_ (by positivity) (by norm_num)
          exact mul_le_mul_of_nonneg_left
            (norm_homogSlice_le_of_norm_eq_one k (d + D) hz1) (pow_nonneg (norm_nonneg X) _)
      _ = B (d + D) := by simp only [B]; push_cast; ring
  exact (norm_tsum_le_tsum_norm (hsum_z.summable.norm.comp_injective (add_left_injective D))).trans
    (Summable.tsum_le_tsum hterm_le (hsum_z.summable.norm.comp_injective (add_left_injective D))
      (hBsumm.comp_injective (add_left_injective D)))

/-- Uniform upper bound `‖R_{k, a}(X)‖ ≤ 2 / (1 - ‖X‖)^{k + 1}` across all `a ≥ 0` on `‖X‖ < 1`. -/
theorem norm_hankelModeSeries_le (k a : ℕ) {X : ℂ} (hX : ‖X‖ < 1) :
    ‖hankelModeSeries k a X‖ ≤ 2 / (1 - ‖X‖) ^ (k + 1) := by
  rw [hankelModeSeries_eq_circleIntegral k a hX, norm_mul, norm_inv]
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hnorm_pi : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_nonneg, Complex.norm_I, mul_one]
  rw [hnorm_pi]
  have hint_le :
      ‖∮ z in C((0 : ℂ), 1),
          z ^ (-2 * (a : ℤ) - 1) * (1 - z ^ (-2 : ℤ)) *
            (∏ i : Fin (k + 1), (1 - X * z ^ torusWeight k i)⁻¹)‖ ≤
        2 * Real.pi * 1 * (2 / (1 - ‖X‖) ^ (k + 1)) := by
    refine circleIntegral.norm_integral_le_of_norm_le_const zero_le_one fun z hz => ?_
    have hz1 : ‖z‖ = 1 := by simpa using hz
    rw [norm_mul, norm_mul, norm_zpow, hz1, one_zpow, one_mul, Finset.prod_inv_distrib, norm_inv]
    have hnum : ‖1 - z ^ (-2 : ℤ)‖ ≤ 2 := by
      calc ‖1 - z ^ (-2 : ℤ)‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ (-2 : ℤ)‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, norm_zpow, hz1, one_zpow]; norm_num
    have hden_pos : 0 < (1 - ‖X‖) ^ (k + 1) := pow_pos (sub_pos.mpr hX) _
    have hden : (1 - ‖X‖) ^ (k + 1) ≤ ‖∏ i : Fin (k + 1), (1 - X * z ^ torusWeight k i)‖ := by
      rw [norm_prod]
      have hpr : ∏ _i ∈ (Finset.univ : Finset (Fin (k + 1))), (1 - ‖X‖) ≤
          ∏ i ∈ (Finset.univ : Finset (Fin (k + 1))), ‖1 - X * z ^ torusWeight k i‖ := by
        refine finset_prod_le_prod_real _ _ _ (fun _ _ => sub_nonneg.mpr hX.le) fun i _ => ?_
        have h1 := norm_sub_norm_le (1 : ℂ) (X * z ^ torusWeight k i)
        simpa [norm_mul, norm_zpow, hz1] using h1
      simpa using hpr
    rw [div_eq_mul_inv]
    exact mul_le_mul hnum (inv_anti₀ hden_pos hden) (by positivity) (by norm_num)
  calc (2 * Real.pi)⁻¹ * _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * 1 * (2 / (1 - ‖X‖) ^ (k + 1))) :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = 2 / (1 - ‖X‖) ^ (k + 1) := by field_simp [hpi_pos.ne']

/-! ## Analyticity on the open unit disk, Schwarz tail bounds, and Chebyshev divided difference -/

theorem differentiableOn_hankelModeSeries (k a : ℕ) :
    DifferentiableOn ℂ (hankelModeSeries k a) (ball (0 : ℂ) 1) := by
  intro X₀ hX₀
  rw [mem_ball, dist_zero_right] at hX₀
  set r : ℝ := (1 + ‖X₀‖) / 2
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hX₀_r : X₀ ∈ ball (0 : ℂ) r := by
    rw [mem_ball, dist_zero_right]; dsimp [r]; linarith
  have hdiff_r : DifferentiableOn ℂ (hankelModeSeries k a) (ball (0 : ℂ) r) := by
    have hunif : TendstoUniformlyOn
        (fun D (X : ℂ) => ∑ d ∈ Finset.range D, (clebschGordanMultiplicity k d a : ℂ) * X ^ d)
        (hankelModeSeries k a) atTop (ball (0 : ℂ) r) := by
      refine tendstoUniformlyOn_tsum_nat
        (u := fun d => ((d + 1 : ℝ) ^ (k + 1)) * r ^ d)
        (summable_pow_succ_mul_pow (k + 1) hr0 hr1) fun d X hX => ?_
      rw [mem_ball, dist_zero_right] at hX
      rw [norm_mul, norm_pow, Complex.norm_intCast]
      exact mul_le_mul (by exact_mod_cast abs_clebschGordanMultiplicity_le k d a)
        (pow_le_pow_left₀ (norm_nonneg X) hX.le d) (pow_nonneg (norm_nonneg X) d) (by positivity)
    refine hunif.tendstoLocallyUniformlyOn.differentiableOn (Eventually.of_forall fun D => ?_)
      isOpen_ball
    exact Differentiable.differentiableOn
      (Differentiable.fun_sum fun d _ => (differentiable_id.pow d).const_mul _)
  exact (hdiff_r.differentiableAt (isOpen_ball.mem_nhds hX₀_r)).differentiableWithinAt

theorem analyticAt_hankelModeSeries (k a : ℕ) {X : ℂ} (hX : ‖X‖ < 1) :
    AnalyticAt ℂ (hankelModeSeries k a) X :=
  (differentiableOn_hankelModeSeries k a).analyticAt
    (isOpen_ball.mem_nhds (by simpa [mem_ball, dist_zero_right] using hX))

/-- Uniform linear vanish-at-zero bound for `a ≥ 1` on `‖X‖ ≤ 1 / 2`:
`‖R_{k, a}(X)‖ ≤ 2^{k + 3} ‖X‖`. -/
theorem norm_hankelModeSeries_pos_le (k : ℕ) {a : ℕ} (ha : 1 ≤ a) {X : ℂ} (hX : ‖X‖ ≤ 1 / 2) :
    ‖hankelModeSeries k a X‖ ≤ (2 : ℝ) ^ (k + 3) * ‖X‖ := by
  rcases eq_or_ne X 0 with rfl | hX0
  · simp [hankelModeSeries_zero_arg, show a ≠ 0 by omega]
  let g : ℂ → ℂ := fun w => if w = 0 then deriv (hankelModeSeries k a) 0 else hankelModeSeries k a w / w
  have hdiff_ball : DifferentiableOn ℂ (hankelModeSeries k a) (ball (0 : ℂ) 1) :=
    differentiableOn_hankelModeSeries k a
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) 1) := by
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
    have hd_all : DifferentiableOn ℂ (dslope (hankelModeSeries k a) 0) (ball (0 : ℂ) 1) :=
      (differentiableOn_dslope (isOpen_ball.mem_nhds h0)).mpr hdiff_ball
    refine hd_all.congr fun w _ => ?_
    by_cases hw0 : w = 0
    · subst hw0; simp [g, dslope_same]
    · simp [g, hw0, dslope_of_ne _ hw0, slope_def_field, hankelModeSeries_zero_arg,
        show a ≠ 0 by omega]
  have hmax : ‖g X‖ ≤ 2 ^ (k + 3) := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := closedBall (0 : ℂ) (1 / 2)) isBounded_closedBall
      (hg_diff.mono (isClosed_closedBall.closure_eq.trans_subset
        (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1)))).diffContOnCl ?_
      (by simpa [mem_closedBall, dist_zero_right] using hX)
    rw [frontier_closedBall (0 : ℂ) (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    intro z hz
    have hz_norm : ‖z‖ = 1 / 2 := by simpa [mem_sphere, dist_zero_right] using hz
    have hz0 : z ≠ 0 := by intro h0; subst h0; norm_num at hz_norm
    simp only [g, hz0, ↓reduceIte, norm_div, hz_norm]
    have hbound := norm_hankelModeSeries_le k a (X := z) (by linarith)
    rw [hz_norm, show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, inv_pow, div_inv_eq_mul] at hbound
    calc ‖hankelModeSeries k a z‖ / (1 / 2) = 2 * ‖hankelModeSeries k a z‖ := by ring
      _ ≤ 2 * (2 * 2 ^ (k + 1)) := mul_le_mul_of_nonneg_left hbound (by norm_num)
      _ = 2 ^ (k + 3) := by ring
  have hgx : g X = hankelModeSeries k a X / X := by simp [g, hX0]
  rw [hgx, norm_div, div_le_iff₀ (norm_pos_iff.mpr hX0)] at hmax
  exact hmax

/-- Quadratic vanish-at-zero bound for `R_{k, 0}(X) - 1` (`k ≥ 1`) on `‖X‖ ≤ 1 / 2`:
`‖R_{k, 0}(X) - 1‖ ≤ (2^{k + 4} + 4) ‖X‖²`. -/
theorem norm_hankelModeSeries_zero_sub_one_le {k : ℕ} (hk : 1 ≤ k) {X : ℂ} (hX : ‖X‖ ≤ 1 / 2) :
    ‖hankelModeSeries k 0 X - 1‖ ≤ ((2 : ℝ) ^ (k + 4) + 4) * ‖X‖ ^ 2 := by
  rcases eq_or_ne X 0 with rfl | hX0
  · rw [hankelModeSeries_zero_arg]; simp
  let f₁ : ℂ → ℂ := dslope (fun w => hankelModeSeries k 0 w - 1) 0
  let f₂ : ℂ → ℂ := dslope f₁ 0
  have hf₀_diff : DifferentiableOn ℂ (fun w => hankelModeSeries k 0 w - 1) (ball (0 : ℂ) 1) :=
    (differentiableOn_hankelModeSeries k 0).sub (differentiableOn_const 1)
  have h0_mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := by simp
  have hf₁_diff : DifferentiableOn ℂ f₁ (ball (0 : ℂ) 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hf₀_diff
  have hf₂_diff : DifferentiableOn ℂ f₂ (ball (0 : ℂ) 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds h0_mem)).mpr hf₁_diff
  have hf₁_zero : f₁ 0 = 0 := by
    have hcont : ContinuousAt f₁ 0 :=
      (hf₁_diff.differentiableAt (isOpen_ball.mem_nhds h0_mem)).continuousAt
    have hlim : Tendsto f₁ (𝓝[≠] 0) (𝓝 0) := by
      let B : ℕ → ℝ := fun d => ((d + 3 : ℝ) ^ (k + 1)) * (1 / 2 : ℝ) ^ d
      have hBs : Summable B := by
        have h1 := (summable_nat_add_iff 2).mpr
          (summable_pow_succ_mul_pow (k + 1) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
        convert h1.mul_right ((1 / 2 : ℝ) ^ 2)⁻¹ using 1
        ext d; simp only [B]; push_cast; ring
      refine squeeze_zero_norm' ?_
        ((continuous_norm.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds |>.const_mul (∑' d, B d)
          |>.trans (by simp))
      rw [eventually_nhdsWithin_iff]
      filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw hw0
      rw [mem_ball, dist_zero_right] at hw
      have hw1 : ‖w‖ < 1 := by linarith
      have hsw := summable_hankelModeSeries k 0 hw1
      have hspw := hsw.sum_add_tsum_nat_add 2
      have hfw : f₁ w = w * ∑' d : ℕ, (clebschGordanMultiplicity k (d + 2) 0 : ℂ) * w ^ d := by
        have hz00 : hankelModeSeries k 0 0 = 1 := by simp [hankelModeSeries_zero_arg]
        simp only [f₁, dslope_of_ne _ hw0, slope_def_field, hz00, sub_self, sub_zero]
        unfold hankelModeSeries
        have hcz0 : clebschGordanMultiplicity k 0 0 = 1 := by simp [clebschGordanMultiplicity_zero_deg]
        rw [← hspw, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, mul_one,
          hcz0, Int.cast_one, pow_one,
          clebschGordanMultiplicity_one_deg_zero_mode hk, Int.cast_zero, zero_mul, add_zero,
          add_sub_cancel_left]
        have h2 : (∑' d : ℕ, (clebschGordanMultiplicity k (d + 2) 0 : ℂ) * w ^ (d + 2)) =
            (w * ∑' d : ℕ, (clebschGordanMultiplicity k (d + 2) 0 : ℂ) * w ^ d) * w := by
          calc (∑' d : ℕ, (clebschGordanMultiplicity k (d + 2) 0 : ℂ) * w ^ (d + 2))
              = ∑' d : ℕ, (w ^ 2) * ((clebschGordanMultiplicity k (d + 2) 0 : ℂ) * w ^ d) := by
                congr 1; ext d; rw [pow_add]; ring
            _ = (w ^ 2) * ∑' d : ℕ, (clebschGordanMultiplicity k (d + 2) 0 : ℂ) * w ^ d :=
                tsum_mul_left
            _ = (w * ∑' d : ℕ, (clebschGordanMultiplicity k (d + 2) 0 : ℂ) * w ^ d) * w := by
                ring
        rw [h2, mul_div_cancel_right₀ _ hw0]
      rw [hfw, norm_mul, mul_comm _ ‖w‖]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg w)
      have htail_s : Summable (fun d : ℕ => ‖(clebschGordanMultiplicity k (d + 2) 0 : ℂ) * w ^ d‖) := by
        refine hBs.of_nonneg_of_le (fun _ => norm_nonneg _) fun d => ?_
        rw [norm_mul, norm_pow, Complex.norm_intCast]
        exact mul_le_mul
          ((abs_clebschGordanMultiplicity_le k (d + 2) 0).trans_eq (by push_cast; ring))
          (pow_le_pow_left₀ (norm_nonneg w) hw.le d) (pow_nonneg (norm_nonneg w) d) (by positivity)
      refine (norm_tsum_le_tsum_norm htail_s).trans (Summable.tsum_le_tsum (fun d => ?_) htail_s hBs)
      rw [norm_mul, norm_pow, Complex.norm_intCast]
      exact mul_le_mul
        ((abs_clebschGordanMultiplicity_le k (d + 2) 0).trans_eq (by push_cast; ring))
        (pow_le_pow_left₀ (norm_nonneg w) hw.le d) (pow_nonneg (norm_nonneg w) d) (by positivity)
    exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlim
  have hf₂_eq {z : ℂ} (hz0 : z ≠ 0) : f₂ z = (hankelModeSeries k 0 z - 1) / z ^ 2 := by
    have hz00 : hankelModeSeries k 0 0 = 1 := by simp [hankelModeSeries_zero_arg]
    have hf₁z : f₁ z = (hankelModeSeries k 0 z - 1) / z := by
      simp [f₁, dslope_of_ne _ hz0, slope_def_field, hz00]
    simp [f₂, dslope_of_ne _ hz0, slope_def_field, hf₁_zero, hf₁z, div_div, sq]
  have hmax : ‖f₂ X‖ ≤ 2 ^ (k + 4) + 4 := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (U := closedBall (0 : ℂ) (1 / 2)) isBounded_closedBall
      (hf₂_diff.mono (isClosed_closedBall.closure_eq.trans_subset
        (closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 1)))).diffContOnCl ?_
      (by simpa [mem_closedBall, dist_zero_right] using hX)
    rw [frontier_closedBall (0 : ℂ) (by norm_num : (1 / 2 : ℝ) ≠ 0)]
    intro z hz
    have hz_norm : ‖z‖ = 1 / 2 := by simpa [mem_sphere, dist_zero_right] using hz
    have hz0 : z ≠ 0 := by intro h0; subst h0; norm_num at hz_norm
    rw [hf₂_eq hz0, norm_div, norm_pow, hz_norm]
    have hb := norm_hankelModeSeries_le k 0 (X := z) (by linarith)
    rw [hz_norm, show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, inv_pow, div_inv_eq_mul] at hb
    have hnum : ‖hankelModeSeries k 0 z - 1‖ ≤ 2 * 2 ^ (k + 1) + 1 :=
      (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
    calc ‖hankelModeSeries k 0 z - 1‖ / (1 / 2) ^ 2 = 4 * ‖hankelModeSeries k 0 z - 1‖ := by ring
      _ ≤ 4 * (2 * 2 ^ (k + 1) + 1) := mul_le_mul_of_nonneg_left hnum (by norm_num)
      _ = 2 ^ (k + 4) + 4 := by ring
  rw [hf₂_eq hX0, norm_div, norm_pow, div_le_iff₀ (pow_pos (norm_pos_iff.mpr hX0) 2)] at hmax
  exact hmax

/-! ## Chebyshev trace bounds, divided difference, and `localCentralFactor` / `localSpectralFactor` -/

lemma norm_chebyshevTrace_le (m : ℕ) (α : ℂˣ) :
    ‖chebyshevTrace m α‖ ≤ (m + 1 : ℝ) * (max ‖(α : ℂ)‖ ‖((α⁻¹ : ℂˣ) : ℂ)‖) ^ m := by
  unfold chebyshevTrace
  set M : ℝ := max ‖(α : ℂ)‖ ‖((α⁻¹ : ℂˣ) : ℂ)‖
  have hM1 : 1 ≤ M := by
    have hprod : ‖(α : ℂ)‖ * ‖((α⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
      rw [← norm_mul, Units.mul_inv, norm_one]
    by_contra! hlt
    have h0 : 0 ≤ ‖(α : ℂ)‖ := norm_nonneg _
    have h1 : ‖(α : ℂ)‖ < 1 := (le_max_left _ _).trans_lt hlt
    have h2 : ‖((α⁻¹ : ℂˣ) : ℂ)‖ < 1 := (le_max_right _ _).trans_lt hlt
    nlinarith
  refine (norm_sum_le _ _).trans ?_
  calc ∑ i ∈ Finset.range (m + 1), ‖(α : ℂ) ^ ((m : ℤ) - 2 * (i : ℤ))‖
      ≤ ∑ _i ∈ Finset.range (m + 1), M ^ m := by
        refine Finset.sum_le_sum fun i hi => ?_
        rw [Finset.mem_range] at hi
        set e : ℤ := (m : ℤ) - 2 * (i : ℤ)
        have he_abs : e.natAbs ≤ m := by omega
        rcases le_or_gt 0 e with he0 | heneg
        · have he_eq : e = (e.natAbs : ℤ) := (Int.natAbs_of_nonneg he0).symm
          rw [he_eq, zpow_natCast, norm_pow]
          calc ‖(α : ℂ)‖ ^ e.natAbs ≤ M ^ e.natAbs :=
                pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _
            _ ≤ M ^ m := pow_le_pow_right₀ hM1 he_abs
        · have he_eq : e = -(e.natAbs : ℤ) := by omega
          rw [he_eq, zpow_neg, zpow_natCast, ← inv_pow, norm_pow]
          have hinv : ‖(α : ℂ)⁻¹‖ = ‖((α⁻¹ : ℂˣ) : ℂ)‖ := by simp
          rw [hinv]
          calc ‖((α⁻¹ : ℂˣ) : ℂ)‖ ^ e.natAbs ≤ M ^ e.natAbs :=
                pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) _
            _ ≤ M ^ m := pow_le_pow_right₀ hM1 he_abs
    _ = (m + 1 : ℝ) * M ^ m := by simp

lemma chebyshevTrace_zero (α : ℂˣ) : chebyshevTrace 0 α = 1 := by
  simp [chebyshevTrace]

lemma chebyshevTrace_mul_sub (a : ℕ) (α : ℂˣ) :
    ((α : ℂ) - ((α⁻¹ : ℂˣ) : ℂ)) * chebyshevTrace (2 * a) α =
      (α : ℂ) * ((α : ℂ) ^ 2) ^ a - ((α⁻¹ : ℂˣ) : ℂ) * (((α⁻¹ : ℂˣ) : ℂ) ^ 2) ^ a := by
  unfold chebyshevTrace
  have hα0 : (α : ℂ) ≠ 0 := α.ne_zero
  have hinv : ((α⁻¹ : ℂˣ) : ℂ) = (α : ℂ)⁻¹ := Units.val_inv_eq_inv_val α
  rw [hinv, sub_mul, Finset.mul_sum, Finset.mul_sum]
  have h1 : ∑ i ∈ Finset.range (2 * a + 1), (α : ℂ) * (α : ℂ) ^ (((2 * a : ℕ) : ℤ) - 2 * (i : ℤ)) =
      ∑ i ∈ Finset.range (2 * a + 1), (α : ℂ) ^ ((2 * (a : ℤ) + 1) - 2 * (i : ℤ)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hz : (α : ℂ) ^ (1 : ℤ) * (α : ℂ) ^ (((2 * a : ℕ) : ℤ) - 2 * (i : ℤ)) =
        (α : ℂ) ^ ((1 : ℤ) + (((2 * a : ℕ) : ℤ) - 2 * (i : ℤ))) :=
      (zpow_add₀ hα0 1 _).symm
    rw [zpow_one] at hz
    rw [hz]; congr 1; push_cast; ring
  have h2 : ∑ i ∈ Finset.range (2 * a + 1), (α : ℂ)⁻¹ * (α : ℂ) ^ (((2 * a : ℕ) : ℤ) - 2 * (i : ℤ)) =
      ∑ i ∈ Finset.range (2 * a + 1), (α : ℂ) ^ ((2 * (a : ℤ) + 1) - 2 * ((i + 1 : ℕ) : ℤ)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← zpow_neg_one, ← zpow_add₀ hα0]
    congr 1; push_cast; ring
  rw [h1, h2, ← Finset.sum_sub_distrib,
    Finset.sum_range_sub' (fun i : ℕ => (α : ℂ) ^ ((2 * (a : ℤ) + 1) - 2 * (i : ℤ))) (2 * a + 1)]
  simp only [Nat.cast_zero, mul_zero, sub_zero, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hp1 : (α : ℂ) ^ (2 * (a : ℤ) + 1) = (α : ℂ) * ((α : ℂ) ^ 2) ^ a := by
    have he1 : 2 * (a : ℤ) + 1 = ((2 * a + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [he1, zpow_natCast, pow_succ', pow_mul]
  have hp2 : (α : ℂ) ^ (2 * (a : ℤ) + 1 - 2 * (2 * (a : ℤ) + 1)) = (α : ℂ)⁻¹ * (((α : ℂ)⁻¹) ^ 2) ^ a := by
    have he2 : 2 * (a : ℤ) + 1 - 2 * (2 * (a : ℤ) + 1) = -((2 * a + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [he2, zpow_neg, zpow_natCast, ← inv_pow, pow_succ', pow_mul]
  rw [hp1, hp2]

lemma summable_localCentralFactor (k : ℕ) {X t : ℂ} (hX : ‖X‖ < 1) (ht : ‖t‖ < 1) :
    Summable (fun a : ℕ => hankelModeSeries k a X * t ^ a) := by
  refine Summable.of_norm ?_
  have hgeom : Summable (fun a : ℕ => (2 / (1 - ‖X‖) ^ (k + 1)) * ‖t‖ ^ a) :=
    (summable_geometric_of_lt_one (norm_nonneg t) ht).mul_left _
  refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) fun a => ?_
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (norm_hankelModeSeries_le k a hX) (pow_nonneg (norm_nonneg t) a)

lemma summable_localSpectralFactor (k : ℕ) {X t : ℂ} {α : ℂˣ} (hX : ‖X‖ < 1)
    (ht : ‖t‖ * (max ‖(α : ℂ)‖ ‖((α⁻¹ : ℂˣ) : ℂ)‖) ^ 2 < 1) :
    Summable (fun a : ℕ => hankelModeSeries k a X * t ^ a * chebyshevTrace (2 * a) α) := by
  set h : ℝ := ‖t‖ * (max ‖(α : ℂ)‖ ‖((α⁻¹ : ℂˣ) : ℂ)‖) ^ 2
  have hh0 : 0 ≤ h := by positivity
  refine Summable.of_norm ?_
  have hdom : Summable (fun a : ℕ =>
      (4 / (1 - ‖X‖) ^ (k + 1)) * (((a + 1 : ℝ) ^ 1) * h ^ a)) :=
    (summable_pow_succ_mul_pow 1 hh0 ht).mul_left _
  refine hdom.of_nonneg_of_le (fun _ => norm_nonneg _) fun a => ?_
  rw [norm_mul, norm_mul, norm_pow]
  have hR := norm_hankelModeSeries_le k a hX
  have hU := norm_chebyshevTrace_le (2 * a) α
  have h2a : ((2 * a : ℕ) + 1 : ℝ) ≤ 2 * (a + 1 : ℝ) := by push_cast; linarith
  have hpow : ‖t‖ ^ a * (max ‖(α : ℂ)‖ ‖((α⁻¹ : ℂˣ) : ℂ)‖) ^ (2 * a) = h ^ a := by
    dsimp [h]; rw [mul_pow, ← pow_mul]
  calc ‖hankelModeSeries k a X‖ * ‖t‖ ^ a * ‖chebyshevTrace (2 * a) α‖
      ≤ (2 / (1 - ‖X‖) ^ (k + 1)) * ‖t‖ ^ a *
          ((2 * (a + 1 : ℝ)) * (max ‖(α : ℂ)‖ ‖((α⁻¹ : ℂˣ) : ℂ)‖) ^ (2 * a)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right hR (pow_nonneg (norm_nonneg t) a))
          (hU.trans (mul_le_mul_of_nonneg_right h2a (by positivity))) (norm_nonneg _) (by positivity)
    _ = (4 / (1 - ‖X‖) ^ (k + 1)) * ((a + 1 : ℝ) ^ 1) *
          (‖t‖ ^ a * (max ‖(α : ℂ)‖ ‖((α⁻¹ : ℂˣ) : ℂ)‖) ^ (2 * a)) := by ring
    _ = (4 / (1 - ‖X‖) ^ (k + 1)) * (((a + 1 : ℝ) ^ 1) * h ^ a) := by rw [hpow]; ring

/-- Divided-difference identity expressing `localSpectralFactor` in terms of `localCentralFactor`
at `t * α²` and `t * α⁻²` whenever `‖X‖ < 1` and `‖t‖ * max(‖α‖, ‖α⁻¹‖)² < 1`. -/
theorem localSpectralFactor_mul_sub (k : ℕ) {X t : ℂ} {α : ℂˣ} (hX : ‖X‖ < 1)
    (ht : ‖t‖ * (max ‖(α : ℂ)‖ ‖((α⁻¹ : ℂˣ) : ℂ)‖) ^ 2 < 1) :
    ((α : ℂ) - ((α⁻¹ : ℂˣ) : ℂ)) * localSpectralFactor k X t α =
      (α : ℂ) * localCentralFactor k X (t * (α : ℂ) ^ 2) -
        ((α⁻¹ : ℂˣ) : ℂ) * localCentralFactor k X (t * ((α⁻¹ : ℂˣ) : ℂ) ^ 2) := by
  have ht1 : ‖t * (α : ℂ) ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) 2) (norm_nonneg t)).trans_lt ht
  have ht2 : ‖t * ((α⁻¹ : ℂˣ) : ℂ) ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (le_max_right _ _) 2) (norm_nonneg t)).trans_lt ht
  unfold localSpectralFactor localCentralFactor
  have hs_spec := summable_localSpectralFactor k hX ht
  have hs_c1 := (summable_localCentralFactor k hX ht1).mul_left (α : ℂ)
  have hs_c2 := (summable_localCentralFactor k hX ht2).mul_left ((α⁻¹ : ℂˣ) : ℂ)
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← hs_c1.tsum_sub hs_c2]
  congr 1; ext a
  have hch := chebyshevTrace_mul_sub a α
  rw [mul_pow, mul_pow]
  linear_combination hankelModeSeries k a X * t ^ a * hch

/-- Unit-circle integral representation of `localCentralFactor k X t` for `‖X‖ < 1` and `‖t‖ < 1`. -/
theorem localCentralFactor_eq_circleIntegral (k : ℕ) {X t : ℂ} (hX : ‖X‖ < 1) (ht : ‖t‖ < 1) :
    localCentralFactor k X t =
      (2 * Real.pi * Complex.I)⁻¹ *
        (∮ z in C((0 : ℂ), 1),
          z⁻¹ * (1 - z ^ (-2 : ℤ)) * (1 - t * z ^ (-2 : ℤ))⁻¹ *
            (∏ i : Fin (k + 1), (1 - X * z ^ torusWeight k i)⁻¹)) := by
  unfold localCentralFactor
  have hs := summable_localCentralFactor k hX ht
  apply tendsto_nhds_unique hs.hasSum.tendsto_sum_nat
  have hpart (A : ℕ) :
      ∑ a ∈ Finset.range A, hankelModeSeries k a X * t ^ a =
        (2 * Real.pi * Complex.I)⁻¹ *
          (∮ z in C((0 : ℂ), 1),
            ∑ a ∈ Finset.range A,
              (t * z ^ (-2 : ℤ)) ^ a *
                (z⁻¹ * (1 - z ^ (-2 : ℤ)) *
                  (∏ i : Fin (k + 1), (1 - X * z ^ torusWeight k i)⁻¹))) := by
    let g : ℕ → ℂ → ℂ := fun a z =>
      (t * z ^ (-2 : ℤ)) ^ a *
        (z⁻¹ * (1 - z ^ (-2 : ℤ)) * (∏ i : Fin (k + 1), (1 - X * z ^ torusWeight k i)⁻¹))
    have hint (a : ℕ) : CircleIntegrable (g a) 0 1 := by
      refine ContinuousOn.circleIntegrable zero_le_one fun z hz => ?_
      have hz1 : ‖z‖ = 1 := by simpa using hz
      have hz0 : z ≠ 0 := by intro h0; subst h0; simp at hz1
      refine (((continuousAt_const.mul (continuousAt_zpow₀ z _ (Or.inl hz0))).pow a).mul
        (((continuousAt_inv₀ hz0).mul
          (continuousAt_const.sub (continuousAt_zpow₀ z _ (Or.inl hz0)))).mul ?_)).continuousWithinAt
      refine continuousAt_finsetProd_complex _ fun i _ => ContinuousAt.inv₀
        (continuousAt_const.sub (continuousAt_const.mul (continuousAt_zpow₀ z _ (Or.inl hz0)))) ?_
      intro hzero
      have h1 : X * z ^ torusWeight k i = 1 := by linear_combination -hzero
      have : ‖X * z ^ torusWeight k i‖ = 1 := by rw [h1, norm_one]
      rw [norm_mul, norm_zpow, hz1, one_zpow, mul_one] at this
      linarith
    change _ = (2 * Real.pi * Complex.I)⁻¹ * (∮ z in C((0 : ℂ), 1), ∑ a ∈ Finset.range A, g a z)
    rw [circleIntegral.integral_fun_sum fun a _ => hint a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hankelModeSeries_eq_circleIntegral k a hX]
    have hmul_ta :
        ((2 * Real.pi * Complex.I)⁻¹ *
          (∮ z in C((0 : ℂ), 1),
            z ^ (-2 * (a : ℤ) - 1) * (1 - z ^ (-2 : ℤ)) *
              (∏ i : Fin (k + 1), (1 - X * z ^ torusWeight k i)⁻¹))) * t ^ a =
        (2 * Real.pi * Complex.I)⁻¹ *
          (t ^ a * (∮ z in C((0 : ℂ), 1),
            z ^ (-2 * (a : ℤ) - 1) * (1 - z ^ (-2 : ℤ)) *
              (∏ i : Fin (k + 1), (1 - X * z ^ torusWeight k i)⁻¹))) := by ring
    rw [hmul_ta, ← circleIntegral.integral_const_mul]
    congr 1
    refine circleIntegral.integral_congr zero_le_one fun z hz => ?_
    have hz0 : z ≠ 0 := by intro h0; subst h0; simp at hz
    dsimp [g]
    rw [mul_pow, ← zpow_natCast (z ^ (-2 : ℤ)) a, ← zpow_mul]
    have hpow : z ^ (-2 * (a : ℤ) - 1) = z ^ ((-2 : ℤ) * (a : ℤ)) * z⁻¹ := by
      rw [← zpow_neg_one, ← zpow_add₀ hz0]
      rfl
    rw [hpow]; ring
  simp_rw [hpart]
  refine Tendsto.const_mul _ ?_
  let G : ℂ → ℂ := fun z =>
    z⁻¹ * (1 - z ^ (-2 : ℤ)) * (1 - t * z ^ (-2 : ℤ))⁻¹ *
      (∏ i : Fin (k + 1), (1 - X * z ^ torusWeight k i)⁻¹)
  have hG_int : CircleIntegrable G 0 1 := by
    refine ContinuousOn.circleIntegrable zero_le_one fun z hz => ?_
    have hz1 : ‖z‖ = 1 := by simpa using hz
    have hz0 : z ≠ 0 := by intro h0; subst h0; simp at hz1
    refine ((((continuousAt_inv₀ hz0).mul
      (continuousAt_const.sub (continuousAt_zpow₀ z _ (Or.inl hz0)))).mul ?_).mul ?_).continuousWithinAt
    · refine ContinuousAt.inv₀
        (continuousAt_const.sub (continuousAt_const.mul (continuousAt_zpow₀ z _ (Or.inl hz0)))) ?_
      intro hzero
      have h1 : t * z ^ (-2 : ℤ) = 1 := by linear_combination -hzero
      have : ‖t * z ^ (-2 : ℤ)‖ = 1 := by rw [h1, norm_one]
      rw [norm_mul, norm_zpow, hz1, one_zpow, mul_one] at this
      linarith
    · refine continuousAt_finsetProd_complex _ fun i _ => ContinuousAt.inv₀
        (continuousAt_const.sub (continuousAt_const.mul (continuousAt_zpow₀ z _ (Or.inl hz0)))) ?_
      intro hzero
      have h1 : X * z ^ torusWeight k i = 1 := by linear_combination -hzero
      have : ‖X * z ^ torusWeight k i‖ = 1 := by rw [h1, norm_one]
      rw [norm_mul, norm_zpow, hz1, one_zpow, mul_one] at this
      linarith
  set C₀ : ℝ := 2 / ((1 - ‖t‖) * (1 - ‖X‖) ^ (k + 1))
  have htail : Tendsto (fun A : ℕ => (2 * Real.pi * 1) * (C₀ * ‖t‖ ^ A)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg t) ht).const_mul C₀).const_mul
      (2 * Real.pi * 1)
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' ?_ htail
  refine Eventually.of_forall fun A => ?_
  have hint_part : CircleIntegrable
      (fun z : ℂ => ∑ a ∈ Finset.range A,
        (t * z ^ (-2 : ℤ)) ^ a *
          (z⁻¹ * (1 - z ^ (-2 : ℤ)) * (∏ i : Fin (k + 1), (1 - X * z ^ torusWeight k i)⁻¹))) 0 1 := by
    refine ContinuousOn.circleIntegrable zero_le_one fun z hz => ?_
    have hz1 : ‖z‖ = 1 := by simpa using hz
    have hz0 : z ≠ 0 := by intro h0; subst h0; simp at hz1
    refine (continuousAt_finsetSum_complex _ fun a _ => ?_).continuousWithinAt
    refine ((continuousAt_const.mul (continuousAt_zpow₀ z _ (Or.inl hz0))).pow a).mul
      (((continuousAt_inv₀ hz0).mul
        (continuousAt_const.sub (continuousAt_zpow₀ z _ (Or.inl hz0)))).mul ?_)
    refine continuousAt_finsetProd_complex _ fun i _ => ContinuousAt.inv₀
      (continuousAt_const.sub (continuousAt_const.mul (continuousAt_zpow₀ z _ (Or.inl hz0)))) ?_
    intro hzero
    have h1 : X * z ^ torusWeight k i = 1 := by linear_combination -hzero
    have : ‖X * z ^ torusWeight k i‖ = 1 := by rw [h1, norm_one]
    rw [norm_mul, norm_zpow, hz1, one_zpow, mul_one] at this
    linarith
  rw [← circleIntegral.integral_sub hint_part hG_int]
  refine circleIntegral.norm_integral_le_of_norm_le_const zero_le_one fun z hz => ?_
  have hz1 : ‖z‖ = 1 := by simpa using hz
  dsimp [G]
  rw [← Finset.sum_mul]
  have htz_ne : 1 - t * z ^ (-2 : ℤ) ≠ 0 := by
    intro h0
    have h1 : t * z ^ (-2 : ℤ) = 1 := by linear_combination -h0
    have : ‖t * z ^ (-2 : ℤ)‖ = 1 := by rw [h1, norm_one]
    rw [norm_mul, norm_zpow, hz1, one_zpow, mul_one] at this
    linarith
  have hgeom_sum : (∑ a ∈ Finset.range A, (t * z ^ (-2 : ℤ)) ^ a) - (1 - t * z ^ (-2 : ℤ))⁻¹ =
      -(t * z ^ (-2 : ℤ)) ^ A * (1 - t * z ^ (-2 : ℤ))⁻¹ := by
    set u : ℂ := t * z ^ (-2 : ℤ)
    have hne1 : u ≠ 1 := by intro h0; apply htz_ne; linear_combination -h0
    have hinv : (u - 1)⁻¹ = -(1 - u)⁻¹ := by rw [← neg_sub, inv_neg]
    rw [geom_sum_eq hne1, div_eq_mul_inv, hinv]
    ring
  have hrew : (∑ a ∈ Finset.range A, (t * z ^ (-2 : ℤ)) ^ a) *
        (z⁻¹ * (1 - z ^ (-2 : ℤ)) * ∏ i : Fin (k + 1), (1 - X * z ^ torusWeight k i)⁻¹) -
      z⁻¹ * (1 - z ^ (-2 : ℤ)) * (1 - t * z ^ (-2 : ℤ))⁻¹ *
        ∏ i : Fin (k + 1), (1 - X * z ^ torusWeight k i)⁻¹ =
      ((∑ a ∈ Finset.range A, (t * z ^ (-2 : ℤ)) ^ a) - (1 - t * z ^ (-2 : ℤ))⁻¹) *
        (z⁻¹ * (1 - z ^ (-2 : ℤ)) * ∏ i : Fin (k + 1), (1 - X * z ^ torusWeight k i)⁻¹) := by ring
  rw [hrew, hgeom_sum, norm_mul, norm_mul, norm_neg, norm_pow, norm_mul, norm_zpow, hz1,
    one_zpow, mul_one, norm_inv, norm_mul, norm_mul, norm_inv, hz1, inv_one, one_mul,
    Finset.prod_inv_distrib, norm_inv]
  have hnum : ‖1 - z ^ (-2 : ℤ)‖ ≤ 2 := by
    calc ‖1 - z ^ (-2 : ℤ)‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ (-2 : ℤ)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_one, norm_zpow, hz1, one_zpow]; norm_num
  have ht_den : 1 - ‖t‖ ≤ ‖1 - t * z ^ (-2 : ℤ)‖ := by
    have h1 := norm_sub_norm_le (1 : ℂ) (t * z ^ (-2 : ℤ))
    simpa [norm_mul, norm_zpow, hz1] using h1
  have hX_den : (1 - ‖X‖) ^ (k + 1) ≤ ‖∏ i : Fin (k + 1), (1 - X * z ^ torusWeight k i)‖ := by
    rw [norm_prod]
    have hpr : ∏ _i ∈ (Finset.univ : Finset (Fin (k + 1))), (1 - ‖X‖) ≤
        ∏ i ∈ (Finset.univ : Finset (Fin (k + 1))), ‖1 - X * z ^ torusWeight k i‖ := by
      refine finset_prod_le_prod_real _ _ _ (fun _ _ => sub_nonneg.mpr hX.le) fun i _ => ?_
      have h1 := norm_sub_norm_le (1 : ℂ) (X * z ^ torusWeight k i)
      simpa [norm_mul, norm_zpow, hz1] using h1
    simpa using hpr
  have ht_pos : 0 < 1 - ‖t‖ := sub_pos.mpr ht
  have hX_pos : 0 < (1 - ‖X‖) ^ (k + 1) := pow_pos (sub_pos.mpr hX) _
  calc ‖t‖ ^ A * ‖1 - t * z ^ (-2 : ℤ)‖⁻¹ *
          (‖1 - z ^ (-2 : ℤ)‖ * ‖∏ i : Fin (k + 1), (1 - X * z ^ torusWeight k i)‖⁻¹)
      ≤ ‖t‖ ^ A * (1 - ‖t‖)⁻¹ * (2 * ((1 - ‖X‖) ^ (k + 1))⁻¹) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left (inv_anti₀ ht_pos ht_den) (pow_nonneg (norm_nonneg t) A))
          (mul_le_mul hnum (inv_anti₀ hX_pos hX_den) (by positivity) (by norm_num))
          (by positivity) (by positivity)
    _ = C₀ * ‖t‖ ^ A := by dsimp [C₀]; field_simp [ht_pos.ne', hX_pos.ne']

end TruthMines.Results.BeyondEndoscopyCentralBoundary
