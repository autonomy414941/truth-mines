import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Topology.Order.IntermediateValue

/-!
# First Positive Zeros of `J₀` and `J₁` and the Ashbaugh–Benguria Constant Bound

This module connects directly to Mathlib's `Complex.besselJ` (`Mathlib.Analysis.SpecialFunctions.Bessel`),
defines the first positive zeros `besselFirstZeroZero` ($j_{0,1}$) and `besselFirstZeroOne` ($j_{1,1}$)
of `Complex.besselJ 0` and `Complex.besselJ 1` on `(0, ∞)`, and proves from alternating power-series
remainder bounds (`main.tex`, Lemma 5.3):

* `24048 / 10000 < besselFirstZeroZero` (and `besselFirstZeroZero < 3`),
* `2 < besselFirstZeroOne` and `besselFirstZeroOne < 38318 / 10000`,
* `ashbaughBenguriaConstant < 367067281 / 144576576` and `(367067281 : ℝ) / 144576576 < 2539 / 1000`,
  where `ashbaughBenguriaConstant := (besselFirstZeroOne / besselFirstZeroZero) ^ 2`.
-/

set_option autoImplicit false

open scoped BigOperators Topology
open Filter

namespace TruthMines.DirichletEigenvalueRatioBounds

noncomputable section

/-- Real part of Mathlib's Bessel function of the first kind `Complex.besselJ n` on `ℝ`. -/
def realBesselJ (n : ℕ) (x : ℝ) : ℝ :=
  (Complex.besselJ (n : ℂ) (x : ℂ)).re

/-- Absolute value factor `y ^ k / (k! * (k + m)!)` of the `k`-th term in `J_m(z) / (z / 2) ^ m`
at `y = (z / 2) ^ 2`. -/
def besselAbsTerm (m : ℕ) (y : ℝ) (k : ℕ) : ℝ :=
  y ^ k / ((k.factorial : ℝ) * ((k + m).factorial : ℝ))

/-- Signed `k`-th term `(-y) ^ k / (k! * (k + m)!)` in `J_m(z) / (z / 2) ^ m`. -/
def besselSeriesTerm (m : ℕ) (y : ℝ) (k : ℕ) : ℝ :=
  (-y) ^ k / ((k.factorial : ℝ) * ((k + m).factorial : ℝ))

/-- Reduced real Bessel power series `∑' k, (-y) ^ k / (k! * (k + m)!)`. -/
def besselReducedSeries (m : ℕ) (y : ℝ) : ℝ :=
  ∑' k : ℕ, besselSeriesTerm m y k

lemma besselSeriesTerm_eq_sign_mul_abs (m : ℕ) (y : ℝ) (k : ℕ) :
    besselSeriesTerm m y k = (-1 : ℝ) ^ k * besselAbsTerm m y k := by
  unfold besselSeriesTerm besselAbsTerm
  rw [neg_eq_neg_one_mul y, mul_pow, mul_div_assoc]

lemma besselAbsTerm_nonneg (m : ℕ) {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    0 ≤ besselAbsTerm m y k := by
  unfold besselAbsTerm
  positivity

lemma besselAbsTerm_succ (m : ℕ) (y : ℝ) (k : ℕ) :
    besselAbsTerm m y (k + 1) =
      besselAbsTerm m y k * (y / (((k + 1 : ℕ) : ℝ) * ((k + 1 + m : ℕ) : ℝ))) := by
  unfold besselAbsTerm
  have h1 : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  have h2 : ((k + 1 + m).factorial : ℝ) = ((k + 1 + m : ℕ) : ℝ) * ((k + m).factorial : ℝ) := by
    have hk : k + 1 + m = (k + m) + 1 := by omega
    rw [hk]
    exact_mod_cast Nat.factorial_succ (k + m)
  rw [pow_succ, h1, h2]
  have hfk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfm : ((k + m).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + m))
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkm1 : ((k + 1 + m : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

lemma besselAbsTerm_succ_le (m : ℕ) {y : ℝ} (hy0 : 0 ≤ y) {k : ℕ}
    (hy : y ≤ ((k + 1 : ℕ) : ℝ) * ((k + 1 + m : ℕ) : ℝ)) :
    besselAbsTerm m y (k + 1) ≤ besselAbsTerm m y k := by
  rw [besselAbsTerm_succ]
  have hden : 0 < ((k + 1 : ℕ) : ℝ) * ((k + 1 + m : ℕ) : ℝ) := by positivity
  have hdiv : y / (((k + 1 : ℕ) : ℝ) * ((k + 1 + m : ℕ) : ℝ)) ≤ 1 :=
    (div_le_one hden).mpr hy
  exact mul_le_of_le_one_right (besselAbsTerm_nonneg m hy0 k) hdiv

/-! ### Exact bridge to Mathlib's `Complex.besselJ` -/

lemma regularizedHGFunCoeff_nat_add_one (m k : ℕ) :
    Complex.regularizedHGFunCoeff 0 {((m : ℂ) + 1)} k =
      1 / ((k.factorial : ℂ) * ((k + m).factorial : ℂ)) := by
  unfold Complex.regularizedHGFunCoeff
  simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton, Multiset.prod_singleton]
  have harg : (m : ℂ) + 1 + (k : ℂ) = ((k + m : ℕ) : ℂ) + 1 := by push_cast; ring
  rw [harg, Complex.Gamma_nat_eq_factorial (k + m)]

lemma coe_besselSeriesTerm_eq_hgSeries (m : ℕ) (y : ℝ) (k : ℕ) :
    (besselSeriesTerm m y k : ℂ) =
      Complex.regularizedHGFunSeries 0 {((m : ℂ) + 1)} k (fun _ => -(y : ℂ)) := by
  rw [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars]
  simp [besselSeriesTerm, regularizedHGFunCoeff_nat_add_one, div_eq_mul_inv, mul_comm, mul_assoc]

lemma summable_besselSeriesTerm (m : ℕ) (y : ℝ) :
    Summable (besselSeriesTerm m y) := by
  have hsumC : Summable (fun k : ℕ =>
      Complex.regularizedHGFunSeries 0 {((m : ℂ) + 1)} k (fun _ => -(y : ℂ))) := by
    refine (Complex.regularizedHGFunSeries 0 {((m : ℂ) + 1)}).summable ?_
    simp
  have hsumCoe : Summable (fun k : ℕ => (besselSeriesTerm m y k : ℂ)) := by
    simpa only [coe_besselSeriesTerm_eq_hgSeries] using hsumC
  exact Complex.summable_ofReal.mp hsumCoe

lemma regularizedHGFun_neg_real_eq (m : ℕ) (y : ℝ) :
    Complex.regularizedHGFun 0 {((m : ℂ) + 1)} (-(y : ℂ)) = (besselReducedSeries m y : ℂ) := by
  rw [Complex.regularizedHGFun, FormalMultilinearSeries.sum, besselReducedSeries, Complex.ofReal_tsum]
  congr 1
  ext k
  exact (coe_besselSeriesTerm_eq_hgSeries m y k).symm

theorem besselJ_zero_ofReal (x : ℝ) :
    Complex.besselJ 0 (x : ℂ) = (besselReducedSeries 0 ((x / 2) ^ 2) : ℂ) := by
  rw [Complex.besselJ, Complex.cpow_zero, one_mul]
  have hx : -(((x : ℂ) / 2) ^ 2) = -((((x / 2) ^ 2 : ℝ) : ℂ)) := by push_cast; ring
  have h0 : (0 : ℂ) + 1 = ((0 : ℕ) : ℂ) + 1 := by norm_num
  rw [hx, h0, regularizedHGFun_neg_real_eq 0 ((x / 2) ^ 2)]

theorem besselJ_one_ofReal (x : ℝ) :
    Complex.besselJ 1 (x : ℂ) = (((x / 2) * besselReducedSeries 1 ((x / 2) ^ 2) : ℝ) : ℂ) := by
  rw [Complex.besselJ, Complex.cpow_one]
  have hx : -(((x : ℂ) / 2) ^ 2) = -((((x / 2) ^ 2 : ℝ) : ℂ)) := by push_cast; ring
  rw [hx]
  have h1 : (1 : ℂ) + 1 = ((1 : ℕ) : ℂ) + 1 := by norm_num
  rw [h1, regularizedHGFun_neg_real_eq 1 ((x / 2) ^ 2)]
  push_cast
  ring

theorem realBesselJ_zero_eq (x : ℝ) :
    realBesselJ 0 x = besselReducedSeries 0 ((x / 2) ^ 2) := by
  unfold realBesselJ
  simp [besselJ_zero_ofReal]

theorem realBesselJ_one_eq (x : ℝ) :
    realBesselJ 1 x = (x / 2) * besselReducedSeries 1 ((x / 2) ^ 2) := by
  unfold realBesselJ
  simp [besselJ_one_ofReal]

theorem besselJ_zero_eq_zero_iff (x : ℝ) :
    Complex.besselJ 0 (x : ℂ) = 0 ↔ realBesselJ 0 x = 0 := by
  rw [besselJ_zero_ofReal, realBesselJ_zero_eq, Complex.ofReal_eq_zero]

theorem besselJ_one_eq_zero_iff (x : ℝ) :
    Complex.besselJ 1 (x : ℂ) = 0 ↔ realBesselJ 1 x = 0 := by
  rw [besselJ_one_ofReal, realBesselJ_one_eq, Complex.ofReal_eq_zero]

theorem continuous_realBesselJ (n : ℕ) : Continuous (realBesselJ n) := by
  have hcast : (n : ℂ) = ((n : ℤ) : ℂ) := by simp
  have han : Continuous (Complex.besselJ (n : ℂ)) := by
    rw [hcast]
    exact (Complex.analyticOnNhd_besselJ_int (n : ℤ)).continuous
  exact Complex.continuous_re.comp (han.comp Complex.continuous_ofReal)

/-! ### Alternating partial-sum upper and lower bounds -/

private lemma sum_range_two_mul {g : ℕ → ℝ} (M : ℕ) :
    ∑ i ∈ Finset.range (2 * M), g i = ∑ j ∈ Finset.range M, (g (2 * j) + g (2 * j + 1)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h2 : 2 * (M + 1) = 2 * M + 1 + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma tsum_nonneg_of_even_pair_nonneg {g : ℕ → ℝ} (hg : Summable g)
    (hpair : ∀ j : ℕ, 0 ≤ g (2 * j) + g (2 * j + 1)) :
    0 ≤ ∑' i : ℕ, g i := by
  have hlim : Tendsto (fun n : ℕ => ∑ i ∈ Finset.range n, g i) atTop (𝓝 (∑' i : ℕ, g i)) :=
    hg.hasSum.tendsto_sum_nat
  have hmul : Tendsto (fun M : ℕ => 2 * M) atTop atTop :=
    tendsto_atTop_atTop_of_monotone (fun a b hab => by omega) (fun b => ⟨b, by omega⟩)
  have hsub : Tendsto (fun M : ℕ => ∑ i ∈ Finset.range (2 * M), g i) atTop (𝓝 (∑' i : ℕ, g i)) :=
    hlim.comp hmul
  refine ge_of_tendsto' hsub (fun M => ?_)
  rw [sum_range_two_mul]
  exact Finset.sum_nonneg (fun j _ => hpair j)

private lemma tsum_nonpos_of_even_pair_nonpos {g : ℕ → ℝ} (hg : Summable g)
    (hpair : ∀ j : ℕ, g (2 * j) + g (2 * j + 1) ≤ 0) :
    ∑' i : ℕ, g i ≤ 0 := by
  have hneg : 0 ≤ ∑' i : ℕ, (-g i) := by
    refine tsum_nonneg_of_even_pair_nonneg hg.neg (fun j => ?_)
    linarith [hpair j]
  rw [tsum_neg] at hneg
  linarith

/-- Partial sum over `Finset.range (2 * M)` (ending at odd index `2 * M - 1`) is a lower bound
on `besselReducedSeries m y` whenever `0 ≤ y ≤ (2 * M + 1) * (2 * M + 1 + m)`. -/
theorem besselReducedSeries_ge_even_partial (m M : ℕ) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ ((2 * M + 1 : ℕ) : ℝ) * ((2 * M + 1 + m : ℕ) : ℝ)) :
    ∑ k ∈ Finset.range (2 * M), besselSeriesTerm m y k ≤ besselReducedSeries m y := by
  have hsum := summable_besselSeriesTerm m y
  rw [besselReducedSeries, ← hsum.sum_add_tsum_nat_add (2 * M)]
  suffices htail : 0 ≤ ∑' i : ℕ, besselSeriesTerm m y (i + 2 * M) by linarith
  refine tsum_nonneg_of_even_pair_nonneg (hsum.comp_injective (add_left_injective (2 * M))) (fun j => ?_)
  have hev : (-1 : ℝ) ^ (2 * j + 2 * M) = 1 := by
    have : Even (2 * j + 2 * M) := ⟨j + M, by omega⟩
    exact this.neg_one_pow
  have hod : (-1 : ℝ) ^ (2 * j + 1 + 2 * M) = -1 := by
    have : Odd (2 * j + 1 + 2 * M) := ⟨j + M, by omega⟩
    exact this.neg_one_pow
  rw [besselSeriesTerm_eq_sign_mul_abs, besselSeriesTerm_eq_sign_mul_abs, hev, hod, one_mul,
    neg_one_mul]
  have hidx : 2 * j + 1 + 2 * M = (2 * j + 2 * M) + 1 := by omega
  rw [hidx]
  have hbound : y ≤ ((2 * j + 2 * M + 1 : ℕ) : ℝ) * ((2 * j + 2 * M + 1 + m : ℕ) : ℝ) := by
    have h1 : ((2 * M + 1 : ℕ) : ℝ) ≤ ((2 * j + 2 * M + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have h2 : ((2 * M + 1 + m : ℕ) : ℝ) ≤ ((2 * j + 2 * M + 1 + m : ℕ) : ℝ) := by
      exact_mod_cast (by omega)
    exact hy.trans (mul_le_mul h1 h2 (by positivity) (by positivity))
  linarith [besselAbsTerm_succ_le m hy0 hbound]

/-- Partial sum over `Finset.range (2 * M + 1)` (ending at even index `2 * M`) is an upper bound
on `besselReducedSeries m y` whenever `0 ≤ y ≤ (2 * M + 2) * (2 * M + 2 + m)`. -/
theorem besselReducedSeries_le_odd_partial (m M : ℕ) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y ≤ ((2 * M + 2 : ℕ) : ℝ) * ((2 * M + 2 + m : ℕ) : ℝ)) :
    besselReducedSeries m y ≤ ∑ k ∈ Finset.range (2 * M + 1), besselSeriesTerm m y k := by
  have hsum := summable_besselSeriesTerm m y
  rw [besselReducedSeries, ← hsum.sum_add_tsum_nat_add (2 * M + 1)]
  suffices htail : ∑' i : ℕ, besselSeriesTerm m y (i + (2 * M + 1)) ≤ 0 by linarith
  refine tsum_nonpos_of_even_pair_nonpos
    (hsum.comp_injective (add_left_injective (2 * M + 1))) (fun j => ?_)
  have hod : (-1 : ℝ) ^ (2 * j + (2 * M + 1)) = -1 := by
    have : Odd (2 * j + (2 * M + 1)) := ⟨j + M, by omega⟩
    exact this.neg_one_pow
  have hev : (-1 : ℝ) ^ (2 * j + 1 + (2 * M + 1)) = 1 := by
    have : Even (2 * j + 1 + (2 * M + 1)) := ⟨j + M + 1, by omega⟩
    exact this.neg_one_pow
  rw [besselSeriesTerm_eq_sign_mul_abs, besselSeriesTerm_eq_sign_mul_abs, hod, hev, neg_one_mul,
    one_mul]
  have hidx : 2 * j + 1 + (2 * M + 1) = (2 * j + (2 * M + 1)) + 1 := by omega
  rw [hidx]
  have hbound :
      y ≤ ((2 * j + (2 * M + 1) + 1 : ℕ) : ℝ) * ((2 * j + (2 * M + 1) + 1 + m : ℕ) : ℝ) := by
    have h1 : ((2 * M + 2 : ℕ) : ℝ) ≤ ((2 * j + (2 * M + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega)
    have h2 : ((2 * M + 2 + m : ℕ) : ℝ) ≤ ((2 * j + (2 * M + 1) + 1 + m : ℕ) : ℝ) := by
      exact_mod_cast (by omega)
    exact hy.trans (mul_le_mul h1 h2 (by positivity) (by positivity))
  linarith [besselAbsTerm_succ_le m hy0 hbound]

/-! ### Quantitative positivity and sign-change bounds for `J₀` and `J₁` -/

private lemma pow_mul_sub_mono :
    ∀ (k : ℕ) {a b C : ℝ}, 0 ≤ a → a ≤ b → b ≤ 2 → 4 ≤ C →
      a ^ (k + 1) * (C - a) ≤ b ^ (k + 1) * (C - b)
  | 0, a, b, C, _, hab, hb, hC => by
    simp only [Nat.zero_add, pow_one]
    nlinarith
  | k + 1, a, b, C, ha, hab, hb, hC => by
    have ih := pow_mul_sub_mono k ha hab hb hC
    have hdecomp :
        b ^ (k + 2) * (C - b) - a ^ (k + 2) * (C - a) =
          b * (b ^ (k + 1) * (C - b) - a ^ (k + 1) * (C - a)) + (b - a) * (a ^ (k + 1) * (C - a)) := by
      ring
    have ha_pos : 0 ≤ a ^ (k + 1) * (C - a) := mul_nonneg (pow_nonneg ha _) (by linarith)
    have hb_pos : 0 ≤ b := le_trans ha hab
    nlinarith

/-- Degree-11 partial sum `∑_{k=0}^{11} (-y)^k / (k!)^2` bounding `J₀` from below on `[0, 2.4048]`. -/
def besselZeroPartialTwelve (y : ℝ) : ℝ :=
  ∑ k ∈ Finset.range 12, besselSeriesTerm 0 y k

lemma besselZeroPartialTwelve_antitone {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    besselZeroPartialTwelve b ≤ besselZeroPartialTwelve a := by
  have expand (y : ℝ) :
      besselZeroPartialTwelve y =
        (1 - y / 2) ^ 2
        - (1 / 576 : ℝ) * (y ^ 3 * (16 - y))
        - (1 / 518400 : ℝ) * (y ^ 5 * (36 - y))
        - (1 / 1625702400 : ℝ) * (y ^ 7 * (64 - y))
        - (1 / 13168189440000 : ℝ) * (y ^ 9 * (100 - y))
        - (1 / 1593350922240000 : ℝ) * y ^ 11 := by
    unfold besselZeroPartialTwelve besselSeriesTerm
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
    ring
  rw [expand b, expand a]
  have h0 : (1 - b / 2) ^ 2 ≤ (1 - a / 2) ^ 2 := by nlinarith
  have h3 : a ^ 3 * (16 - a) ≤ b ^ 3 * (16 - b) := pow_mul_sub_mono 2 ha hab hb (by norm_num)
  have h5 : a ^ 5 * (36 - a) ≤ b ^ 5 * (36 - b) := pow_mul_sub_mono 4 ha hab hb (by norm_num)
  have h7 : a ^ 7 * (64 - a) ≤ b ^ 7 * (64 - b) := pow_mul_sub_mono 6 ha hab hb (by norm_num)
  have h9 : a ^ 9 * (100 - a) ≤ b ^ 9 * (100 - b) := pow_mul_sub_mono 8 ha hab hb (by norm_num)
  have h11 : a ^ 11 ≤ b ^ 11 := pow_le_pow_left₀ ha hab 11
  linarith

lemma besselZeroPartialTwelve_pos_at_cutoff :
    0 < besselZeroPartialTwelve (((24048 / 10000 : ℝ) / 2) ^ 2) := by
  unfold besselZeroPartialTwelve besselSeriesTerm
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  norm_num

/-- `J₀(x) > 0` for every `x ∈ [0, 24048 / 10000]`. -/
theorem realBesselJ_zero_pos_on_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 24048 / 10000) :
    0 < realBesselJ 0 x := by
  rw [realBesselJ_zero_eq]
  set y : ℝ := (x / 2) ^ 2
  set y₀ : ℝ := ((24048 / 10000 : ℝ) / 2) ^ 2
  have hy0 : 0 ≤ y := sq_nonneg _
  have hy_le : y ≤ y₀ := by
    have h1 : 0 ≤ x / 2 := by linarith
    have h2 : x / 2 ≤ (24048 / 10000 : ℝ) / 2 := by linarith
    exact pow_le_pow_left₀ h1 h2 2
  have hy0_le_two : y₀ ≤ 2 := by norm_num [y₀]
  have hy_bound : y ≤ ((2 * 6 + 1 : ℕ) : ℝ) * ((2 * 6 + 1 + 0 : ℕ) : ℝ) := by
    have : y ≤ 2 := hy_le.trans hy0_le_two
    linarith [show (2 : ℝ) ≤ ((13 : ℕ) : ℝ) * ((13 : ℕ) : ℝ) by norm_num]
  have hpart : besselZeroPartialTwelve y ≤ besselReducedSeries 0 y :=
    besselReducedSeries_ge_even_partial 0 6 hy0 hy_bound
  have hmono : besselZeroPartialTwelve y₀ ≤ besselZeroPartialTwelve y :=
    besselZeroPartialTwelve_antitone hy0 hy_le hy0_le_two
  exact lt_of_lt_of_le besselZeroPartialTwelve_pos_at_cutoff (hmono.trans hpart)

/-- `J₀(3) < 0`, witnessing a zero of `J₀` in `(24048 / 10000, 3)`. -/
theorem realBesselJ_zero_three_neg : realBesselJ 0 3 < 0 := by
  rw [realBesselJ_zero_eq]
  have hy0 : 0 ≤ ((3 : ℝ) / 2) ^ 2 := sq_nonneg _
  have hy : ((3 : ℝ) / 2) ^ 2 ≤ ((2 * 2 + 2 : ℕ) : ℝ) * ((2 * 2 + 2 + 0 : ℕ) : ℝ) := by norm_num
  have hup := besselReducedSeries_le_odd_partial 0 2 hy0 hy
  have hval : ∑ k ∈ Finset.range (2 * 2 + 1), besselSeriesTerm 0 (((3 : ℝ) / 2) ^ 2) k < 0 := by
    unfold besselSeriesTerm
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
  exact lt_of_le_of_lt hup hval

/-- `J₁(x) > 0` for every `x ∈ (0, 2]`. -/
theorem realBesselJ_one_pos_on_Ioc {x : ℝ} (hx0 : 0 < x) (hx2 : x ≤ 2) :
    0 < realBesselJ 1 x := by
  rw [realBesselJ_one_eq]
  set y : ℝ := (x / 2) ^ 2
  have hy0 : 0 ≤ y := sq_nonneg _
  have hy1 : y ≤ 1 := by
    dsimp only [y]
    nlinarith
  have hy_bound : y ≤ ((2 * 1 + 1 : ℕ) : ℝ) * ((2 * 1 + 1 + 1 : ℕ) : ℝ) := by
    linarith [show (1 : ℝ) ≤ ((3 : ℕ) : ℝ) * ((4 : ℕ) : ℝ) by norm_num]
  have hlow := besselReducedSeries_ge_even_partial 1 1 hy0 hy_bound
  have hsum : ∑ k ∈ Finset.range (2 * 1), besselSeriesTerm 1 y k = 1 - y / 2 := by
    unfold besselSeriesTerm
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num
    ring
  have hred_pos : 0 < besselReducedSeries 1 y := by linarith
  exact mul_pos (by linarith) hred_pos

/-- `J₁(38318 / 10000) < 0` via the 13-term (`k = 0..12`) alternating upper bound. -/
theorem realBesselJ_one_cutoff_neg : realBesselJ 1 (38318 / 10000) < 0 := by
  rw [realBesselJ_one_eq]
  set y₁ : ℝ := ((38318 / 10000 : ℝ) / 2) ^ 2
  have hy0 : 0 ≤ y₁ := sq_nonneg _
  have hy_bound : y₁ ≤ ((2 * 6 + 2 : ℕ) : ℝ) * ((2 * 6 + 2 + 1 : ℕ) : ℝ) := by
    norm_num [y₁]
  have hup := besselReducedSeries_le_odd_partial 1 6 hy0 hy_bound
  have hval : ∑ k ∈ Finset.range (2 * 6 + 1), besselSeriesTerm 1 y₁ k < 0 := by
    unfold besselSeriesTerm
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num [y₁]
  have hred_neg : besselReducedSeries 1 y₁ < 0 := lt_of_le_of_lt hup hval
  exact mul_neg_of_pos_of_neg (by norm_num) hred_neg

/-! ### First positive zeros `j₀,₁` and `j₁,₁` of `Complex.besselJ 0` and `Complex.besselJ 1` -/

/-- Set of positive real zeros of `Complex.besselJ n`. -/
def positiveBesselZeros (n : ℕ) : Set ℝ :=
  {x : ℝ | 0 < x ∧ Complex.besselJ (n : ℂ) (x : ℂ) = 0}

/-- First positive zero $j_{0,1}$ of Mathlib's `Complex.besselJ 0`. -/
def besselFirstZeroZero : ℝ :=
  sInf (positiveBesselZeros 0)

/-- First positive zero $j_{1,1}$ of Mathlib's `Complex.besselJ 1`. -/
def besselFirstZeroOne : ℝ :=
  sInf (positiveBesselZeros 1)

/-- The Ashbaugh–Benguria constant $K = (j_{1,1} / j_{0,1})^2$. -/
def ashbaughBenguriaConstant : ℝ :=
  (besselFirstZeroOne / besselFirstZeroZero) ^ 2

theorem exists_zero_besselJ_zero_in_Ioo :
    ∃ z : ℝ, 24048 / 10000 < z ∧ z < 3 ∧ Complex.besselJ 0 (z : ℂ) = 0 := by
  have ha : 0 < realBesselJ 0 (24048 / 10000) :=
    realBesselJ_zero_pos_on_Icc (by norm_num) le_rfl
  have hb : realBesselJ 0 3 < 0 := realBesselJ_zero_three_neg
  have hmem : (0 : ℝ) ∈ Set.Icc (realBesselJ 0 3) (realBesselJ 0 (24048 / 10000)) :=
    ⟨hb.le, ha.le⟩
  obtain ⟨z, hzIcc, hz0⟩ :=
    intermediate_value_Icc' (by norm_num : (24048 / 10000 : ℝ) ≤ 3)
      (continuous_realBesselJ 0).continuousOn hmem
  have hzne_lo : z ≠ 24048 / 10000 := by
    intro h
    rw [h] at hz0
    linarith
  have hzne_hi : z ≠ 3 := by
    intro h
    rw [h] at hz0
    linarith
  exact ⟨z, lt_of_le_of_ne hzIcc.1 hzne_lo.symm, lt_of_le_of_ne hzIcc.2 hzne_hi,
    (besselJ_zero_eq_zero_iff z).mpr hz0⟩

theorem exists_zero_besselJ_one_in_Ioo :
    ∃ z : ℝ, 2 < z ∧ z < 38318 / 10000 ∧ Complex.besselJ 1 (z : ℂ) = 0 := by
  have ha : 0 < realBesselJ 1 2 := realBesselJ_one_pos_on_Ioc (by norm_num) le_rfl
  have hb : realBesselJ 1 (38318 / 10000) < 0 := realBesselJ_one_cutoff_neg
  have hmem : (0 : ℝ) ∈ Set.Icc (realBesselJ 1 (38318 / 10000)) (realBesselJ 1 2) :=
    ⟨hb.le, ha.le⟩
  obtain ⟨z, hzIcc, hz0⟩ :=
    intermediate_value_Icc' (by norm_num : (2 : ℝ) ≤ 38318 / 10000)
      (continuous_realBesselJ 1).continuousOn hmem
  have hzne_lo : z ≠ 2 := by
    intro h
    rw [h] at hz0
    linarith
  have hzne_hi : z ≠ 38318 / 10000 := by
    intro h
    rw [h] at hz0
    linarith
  exact ⟨z, lt_of_le_of_ne hzIcc.1 hzne_lo.symm, lt_of_le_of_ne hzIcc.2 hzne_hi,
    (besselJ_one_eq_zero_iff z).mpr hz0⟩

theorem positiveBesselZeros_zero_eq_closed :
    positiveBesselZeros 0 = {x : ℝ | 24048 / 10000 ≤ x ∧ realBesselJ 0 x = 0} := by
  ext x
  simp only [positiveBesselZeros, Set.mem_ofPred_eq]
  have hiff : Complex.besselJ ((0 : ℕ) : ℂ) (x : ℂ) = 0 ↔ realBesselJ 0 x = 0 := by
    simpa using besselJ_zero_eq_zero_iff x
  rw [hiff]
  constructor
  · rintro ⟨hx0, hzx⟩
    refine ⟨?_, hzx⟩
    by_contra hlt
    push Not at hlt
    have hpos := realBesselJ_zero_pos_on_Icc hx0.le hlt.le
    linarith
  · rintro ⟨hxge, hzx⟩
    exact ⟨by linarith, hzx⟩

theorem positiveBesselZeros_one_eq_closed :
    positiveBesselZeros 1 = {x : ℝ | 2 ≤ x ∧ realBesselJ 1 x = 0} := by
  ext x
  simp only [positiveBesselZeros, Set.mem_ofPred_eq]
  have hiff : Complex.besselJ ((1 : ℕ) : ℂ) (x : ℂ) = 0 ↔ realBesselJ 1 x = 0 := by
    simpa using besselJ_one_eq_zero_iff x
  rw [hiff]
  constructor
  · rintro ⟨hx0, hzx⟩
    refine ⟨?_, hzx⟩
    by_contra hlt
    push Not at hlt
    have hpos := realBesselJ_one_pos_on_Ioc hx0 hlt.le
    linarith
  · rintro ⟨hxge, hzx⟩
    exact ⟨by linarith, hzx⟩

theorem besselFirstZeroZero_mem_and_bounds :
    0 < besselFirstZeroZero ∧
    Complex.besselJ 0 (besselFirstZeroZero : ℂ) = 0 ∧
    24048 / 10000 < besselFirstZeroZero ∧
    besselFirstZeroZero < 3 ∧
    (∀ x : ℝ, 0 < x → Complex.besselJ 0 (x : ℂ) = 0 → besselFirstZeroZero ≤ x) := by
  obtain ⟨z, hzlo, hzhi, hzz⟩ := exists_zero_besselJ_zero_in_Ioo
  have hne : (positiveBesselZeros 0).Nonempty := ⟨z, by linarith, by simpa using hzz⟩
  have hbdd : BddBelow (positiveBesselZeros 0) := by
    refine ⟨24048 / 10000, fun x hx => ?_⟩
    rw [positiveBesselZeros_zero_eq_closed] at hx
    exact hx.1
  have hclosed : IsClosed (positiveBesselZeros 0) := by
    rw [positiveBesselZeros_zero_eq_closed]
    exact isClosed_Ici.inter (isClosed_eq (continuous_realBesselJ 0) continuous_const)
  have hmem : besselFirstZeroZero ∈ positiveBesselZeros 0 := hclosed.csInf_mem hne hbdd
  have hge : 24048 / 10000 ≤ besselFirstZeroZero := by
    have hm := hmem
    rw [positiveBesselZeros_zero_eq_closed] at hm
    exact hm.1
  have hne_cut : besselFirstZeroZero ≠ 24048 / 10000 := by
    intro heq
    have hm := hmem
    rw [positiveBesselZeros_zero_eq_closed, heq] at hm
    linarith [realBesselJ_zero_pos_on_Icc (by norm_num : (0 : ℝ) ≤ 24048 / 10000) le_rfl, hm.2]
  have hle_z : besselFirstZeroZero ≤ z :=
    csInf_le hbdd ⟨by linarith, by simpa using hzz⟩
  refine ⟨hmem.1, by simpa using hmem.2, lt_of_le_of_ne hge hne_cut.symm, lt_of_le_of_lt hle_z hzhi,
    fun x hx hzx => csInf_le hbdd ⟨hx, by simpa using hzx⟩⟩

theorem besselFirstZeroOne_mem_and_bounds :
    0 < besselFirstZeroOne ∧
    Complex.besselJ 1 (besselFirstZeroOne : ℂ) = 0 ∧
    2 < besselFirstZeroOne ∧
    besselFirstZeroOne < 38318 / 10000 ∧
    (∀ x : ℝ, 0 < x → Complex.besselJ 1 (x : ℂ) = 0 → besselFirstZeroOne ≤ x) := by
  obtain ⟨z, hzlo, hzhi, hzz⟩ := exists_zero_besselJ_one_in_Ioo
  have hne : (positiveBesselZeros 1).Nonempty := ⟨z, by linarith, by simpa using hzz⟩
  have hbdd : BddBelow (positiveBesselZeros 1) := by
    refine ⟨2, fun x hx => ?_⟩
    rw [positiveBesselZeros_one_eq_closed] at hx
    exact hx.1
  have hclosed : IsClosed (positiveBesselZeros 1) := by
    rw [positiveBesselZeros_one_eq_closed]
    exact isClosed_Ici.inter (isClosed_eq (continuous_realBesselJ 1) continuous_const)
  have hmem : besselFirstZeroOne ∈ positiveBesselZeros 1 := hclosed.csInf_mem hne hbdd
  have hge : 2 ≤ besselFirstZeroOne := by
    have hm := hmem
    rw [positiveBesselZeros_one_eq_closed] at hm
    exact hm.1
  have hne_cut : besselFirstZeroOne ≠ 2 := by
    intro heq
    have hm := hmem
    rw [positiveBesselZeros_one_eq_closed, heq] at hm
    linarith [realBesselJ_one_pos_on_Ioc (by norm_num : (0 : ℝ) < 2) le_rfl, hm.2]
  have hle_z : besselFirstZeroOne ≤ z :=
    csInf_le hbdd ⟨by linarith, by simpa using hzz⟩
  refine ⟨hmem.1, by simpa using hmem.2, lt_of_le_of_ne hge hne_cut.symm, lt_of_le_of_lt hle_z hzhi,
    fun x hx hzx => csInf_le hbdd ⟨hx, by simpa using hzx⟩⟩

/-- Lemma 5.3 (`lem:bessel`): $(j_{1,1} / j_{0,1})^2 < 367067281 / 144576576 < 2539 / 1000$. -/
theorem ashbaughBenguriaConstant_lt_rational :
    ashbaughBenguriaConstant < 367067281 / 144576576 ∧
    (367067281 : ℝ) / 144576576 < 2539 / 1000 := by
  obtain ⟨hj0_pos, _, hj0_lo, _, _⟩ := besselFirstZeroZero_mem_and_bounds
  obtain ⟨hj1_pos, _, _, hj1_hi, _⟩ := besselFirstZeroOne_mem_and_bounds
  constructor
  · unfold ashbaughBenguriaConstant
    have hdiv : besselFirstZeroOne / besselFirstZeroZero < (38318 / 10000 : ℝ) / (24048 / 10000) := by
      have h1 : besselFirstZeroOne / besselFirstZeroZero < (38318 / 10000 : ℝ) / besselFirstZeroZero :=
        div_lt_div_of_pos_right hj1_hi hj0_pos
      have h2 : (38318 / 10000 : ℝ) / besselFirstZeroZero < (38318 / 10000 : ℝ) / (24048 / 10000) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hj0_lo
      exact h1.trans h2
    have hratio_pos : 0 ≤ besselFirstZeroOne / besselFirstZeroZero :=
      div_nonneg hj1_pos.le hj0_pos.le
    have hsq :
        (besselFirstZeroOne / besselFirstZeroZero) ^ 2 <
          ((38318 / 10000 : ℝ) / (24048 / 10000)) ^ 2 :=
      pow_lt_pow_left₀ hdiv hratio_pos (by decide)
    have hval : ((38318 / 10000 : ℝ) / (24048 / 10000)) ^ 2 = 367067281 / 144576576 := by norm_num
    rwa [hval] at hsq
  · norm_num

end

end TruthMines.DirichletEigenvalueRatioBounds
