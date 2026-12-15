import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.Order.IntermediateValue

/-!
# Half-Integer Bessel Zeros $j_{1/2, 1} = \pi$ and $j_{3/2, 1}$ and the 3D Ashbaugh–Benguria Constant

This module connects directly to Mathlib's `Complex.besselJ` at the half-integer orders
$\nu = 1 / 2$ and $\nu = 3 / 2$, defines their first positive real zeros `firstZeroBesselJ1Over2`
($j_{1/2, 1}$) and `firstZeroBesselJ3Over2` ($j_{3/2, 1}$), proves the exact spherical-Bessel
identities

* `Complex.besselJ (1 / 2 : ℂ) (x : ℂ) = 0 ↔ Real.sin x = 0` for `x > 0`
  (whence `firstZeroBesselJ1Over2 = Real.pi`),
* `Complex.besselJ (3 / 2 : ℂ) (x : ℂ) = 0 ↔ Real.sin x - x * Real.cos x = 0` for `x > 0`,

and establishes rational enclosures via alternating partial-sum bounds:

* `31415 / 10000 < Real.pi` and `Real.pi < 31416 / 10000`,
* `44934 / 10000 < firstZeroBesselJ3Over2` and `firstZeroBesselJ3Over2 < 44935 / 10000`,
* `20456 / 10000 < ashbaughBenguriaConstant3D`,
  `ashbaughBenguriaConstant3D < 2046 / 1000`, and `(2046 : ℝ) / 1000 < 41 / 20`,
  where `ashbaughBenguriaConstant3D := (firstZeroBesselJ3Over2 / firstZeroBesselJ1Over2) ^ 2`.
-/

set_option autoImplicit false

open scoped BigOperators Topology
open Filter

namespace TruthMines.ThreeDimDirichletEigenvalueRatios

noncomputable section

/-- Unsigned `k`-th term `4^(k + m + 1) * (k + m + 1)! * y^k / (k! * (2(k + m + 1))!)`
of the reduced half-integer Bessel power series at `y = (x / 2)^2`. -/
def besselHalfAbsTerm (m : ℕ) (y : ℝ) (k : ℕ) : ℝ :=
  (4 : ℝ) ^ (k + m + 1) * (((k + m + 1).factorial : ℕ) : ℝ) * y ^ k /
    (((k.factorial : ℕ) : ℝ) * (((2 * (k + m + 1)).factorial : ℕ) : ℝ))

/-- Signed `k`-th term `(-1)^k * besselHalfAbsTerm m y k`. -/
def besselHalfSeriesTerm (m : ℕ) (y : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * besselHalfAbsTerm m y k

/-- Reduced real half-integer Bessel power series `∑' k, besselHalfSeriesTerm m y k`. -/
def besselHalfReducedSeries (m : ℕ) (y : ℝ) : ℝ :=
  ∑' k : ℕ, besselHalfSeriesTerm m y k

lemma besselHalfAbsTerm_nonneg (m : ℕ) {y : ℝ} (hy : 0 ≤ y) (k : ℕ) :
    0 ≤ besselHalfAbsTerm m y k := by
  unfold besselHalfAbsTerm
  positivity

lemma besselHalfAbsTerm_succ (m : ℕ) (y : ℝ) (k : ℕ) :
    besselHalfAbsTerm m y (k + 1) =
      besselHalfAbsTerm m y k *
        (2 * y / (((k + 1 : ℕ) : ℝ) * ((2 * (k + m + 1) + 1 : ℕ) : ℝ))) := by
  unfold besselHalfAbsTerm
  have hk_idx : k + 1 + m + 1 = (k + m + 1) + 1 := by omega
  have h2_idx : 2 * ((k + m + 1) + 1) = (2 * (k + m + 1) + 1) + 1 := by omega
  rw [hk_idx, h2_idx, pow_succ (4 : ℝ) (k + m + 1), pow_succ y k]
  have hf1 : (((k + 1).factorial : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * ((k.factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  have hf2 :
      ((((k + m + 1) + 1).factorial : ℕ) : ℝ) =
        (((k + m + 1) + 1 : ℕ) : ℝ) * (((k + m + 1).factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_succ (k + m + 1)
  have hf3 :
      ((((2 * (k + m + 1) + 1) + 1).factorial : ℕ) : ℝ) =
        (((2 * (k + m + 1) + 1) + 1 : ℕ) : ℝ) *
          (((2 * (k + m + 1) + 1 : ℕ) : ℝ) * (((2 * (k + m + 1)).factorial : ℕ) : ℝ)) := by
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  rw [hf1, hf2, hf3]
  have hfk : ((k.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2k : (((2 * (k + m + 1)).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hodd : ((2 * (k + m + 1) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heven : (((2 * (k + m + 1) + 1) + 1 : ℕ) : ℝ) = 2 * (((k + m + 1) + 1 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [heven]
  have hkm2 : (((k + m + 1) + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp
  ring

lemma besselHalfAbsTerm_succ_le (m : ℕ) {y : ℝ} (hy0 : 0 ≤ y) {k : ℕ}
    (hy : 2 * y ≤ ((k + 1 : ℕ) : ℝ) * ((2 * (k + m + 1) + 1 : ℕ) : ℝ)) :
    besselHalfAbsTerm m y (k + 1) ≤ besselHalfAbsTerm m y k := by
  rw [besselHalfAbsTerm_succ]
  have hden : 0 < ((k + 1 : ℕ) : ℝ) * ((2 * (k + m + 1) + 1 : ℕ) : ℝ) := by positivity
  exact mul_le_of_le_one_right (besselHalfAbsTerm_nonneg m hy0 k) ((div_le_one hden).mpr hy)

/-! ### Exact half-integer Gamma and `Complex.besselJ` series bridge -/

theorem gamma_nat_add_half :
    ∀ n : ℕ,
      Complex.Gamma ((n : ℂ) + 1 / 2) =
        ((((2 * n).factorial : ℕ) : ℂ) / ((4 : ℂ) ^ n * ((n.factorial : ℕ) : ℂ))) *
          Complex.Gamma (1 / 2)
  | 0 => by simp
  | n + 1 => by
    have hne : (n : ℂ) + 1 / 2 ≠ 0 := by
      intro h
      have hre := congrArg Complex.re h
      simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have harg : ((n + 1 : ℕ) : ℂ) + 1 / 2 = ((n : ℂ) + 1 / 2) + 1 := by push_cast; ring
    rw [harg, Complex.Gamma_add_one _ hne, gamma_nat_add_half n]
    have h2 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [h2, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ n, pow_succ (4 : ℂ) n]
    have hfn : ((n.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h4 : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    push_cast
    field_simp
    ring

lemma regularizedHGFunCoeff_half_int (m k : ℕ) :
    Complex.regularizedHGFunCoeff 0 {((m : ℂ) + 1 / 2) + 1} k =
      (Complex.Gamma (1 / 2))⁻¹ *
        ((4 : ℂ) ^ (k + m + 1) * (((k + m + 1).factorial : ℕ) : ℂ) /
          (((k.factorial : ℕ) : ℂ) * (((2 * (k + m + 1)).factorial : ℕ) : ℂ))) := by
  unfold Complex.regularizedHGFunCoeff
  simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton, Multiset.prod_singleton]
  have harg : (m : ℂ) + 1 / 2 + 1 + (k : ℂ) = ((k + m + 1 : ℕ) : ℂ) + 1 / 2 := by
    push_cast; ring
  rw [harg, gamma_nat_add_half (k + m + 1)]
  have hg : Complex.Gamma (1 / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hfk : ((k.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hfm : (((k + m + 1).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (((2 * (k + m + 1)).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4 : (4 : ℂ) ^ (k + m + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp

lemma hgSeries_half_int_eq (m : ℕ) (y : ℝ) (k : ℕ) :
    Complex.regularizedHGFunSeries 0 {((m : ℂ) + 1 / 2) + 1} k (fun _ => -(y : ℂ)) =
      (Complex.Gamma (1 / 2))⁻¹ * (besselHalfSeriesTerm m y k : ℂ) := by
  have hval :
      Complex.regularizedHGFunSeries 0 {((m : ℂ) + 1 / 2) + 1} k (fun _ => -(y : ℂ)) =
        (-(y : ℂ)) ^ k * Complex.regularizedHGFunCoeff 0 {((m : ℂ) + 1 / 2) + 1} k := by
    simp [Complex.regularizedHGFunSeries, FormalMultilinearSeries.ofScalars]
    ring
  rw [hval, regularizedHGFunCoeff_half_int, besselHalfSeriesTerm, besselHalfAbsTerm]
  have hneg : (-(y : ℂ)) ^ k = (-1 : ℂ) ^ k * (y : ℂ) ^ k := by
    rw [neg_eq_neg_one_mul (y : ℂ), mul_pow]
  rw [hneg]
  push_cast
  ring

lemma summable_besselHalfSeriesTerm (m : ℕ) (y : ℝ) :
    Summable (besselHalfSeriesTerm m y) := by
  have hg : Complex.Gamma (1 / 2) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by norm_num)
  have hsumC : Summable (fun k : ℕ =>
      Complex.regularizedHGFunSeries 0 {((m : ℂ) + 1 / 2) + 1} k (fun _ => -(y : ℂ))) := by
    refine (Complex.regularizedHGFunSeries 0 {((m : ℂ) + 1 / 2) + 1}).summable ?_
    simp
  have hsumMul := hsumC.const_smul (Complex.Gamma (1 / 2))
  have hfun : (fun k : ℕ => (besselHalfSeriesTerm m y k : ℂ)) =
      fun k : ℕ => Complex.Gamma (1 / 2) •
        Complex.regularizedHGFunSeries 0 {((m : ℂ) + 1 / 2) + 1} k (fun _ => -(y : ℂ)) := by
    ext k
    rw [hgSeries_half_int_eq, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hg, one_mul]
  rw [← hfun] at hsumMul
  exact Complex.summable_ofReal.mp hsumMul

lemma regularizedHGFun_half_int_neg_real (m : ℕ) (y : ℝ) :
    Complex.regularizedHGFun 0 {((m : ℂ) + 1 / 2) + 1} (-(y : ℂ)) =
      (Complex.Gamma (1 / 2))⁻¹ * (besselHalfReducedSeries m y : ℂ) := by
  rw [Complex.regularizedHGFun, FormalMultilinearSeries.sum, besselHalfReducedSeries,
    Complex.ofReal_tsum, ← tsum_mul_left]
  congr 1
  ext k
  exact hgSeries_half_int_eq m y k

theorem besselJ_half_int_eq_zero_iff (m : ℕ) {x : ℝ} (hx : 0 < x) :
    Complex.besselJ ((m : ℂ) + 1 / 2) (x : ℂ) = 0 ↔
      besselHalfReducedSeries m ((x / 2) ^ 2) = 0 := by
  rw [Complex.besselJ]
  have hx2 : -(((x : ℂ) / 2) ^ 2) = -((((x / 2) ^ 2 : ℝ) : ℂ)) := by push_cast; ring
  rw [hx2, regularizedHGFun_half_int_neg_real]
  have hbase : (x : ℂ) / 2 ≠ 0 := by
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
    exact div_ne_zero hxc (by norm_num)
  have hpow : ((x : ℂ) / 2) ^ ((m : ℂ) + 1 / 2) ≠ 0 := by
    rw [ne_eq, Complex.cpow_eq_zero_iff]
    exact fun h => hbase h.1
  have hg : (Complex.Gamma (1 / 2))⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.Gamma_ne_zero_of_re_pos (by norm_num))
  rw [mul_eq_zero, or_iff_right hpow, mul_eq_zero, or_iff_right hg, Complex.ofReal_eq_zero]

/-! ### Exact closed-form spherical Bessel identities ($\nu = 1/2$ and $\nu = 3/2$) -/

lemma mul_besselHalfSeriesTerm_zero (x : ℝ) (k : ℕ) :
    x * besselHalfSeriesTerm 0 ((x / 2) ^ 2) k =
      2 * ((-1 : ℝ) ^ k * x ^ (2 * k + 1) / (((2 * k + 1).factorial : ℕ) : ℝ)) := by
  unfold besselHalfSeriesTerm besselHalfAbsTerm
  have h2 : 2 * (k + 0 + 1) = (2 * k + 1) + 1 := by omega
  have h1 : k + 0 + 1 = k + 1 := by omega
  rw [h2, h1, Nat.factorial_succ (2 * k + 1), Nat.factorial_succ k]
  have hy : ((x / 2) ^ 2) ^ k = x ^ (2 * k) / (4 : ℝ) ^ k := by
    rw [div_pow x 2 2, div_pow, ← pow_mul]
    norm_num
  rw [hy, pow_succ (4 : ℝ) k, pow_succ x (2 * k)]
  have hfk : ((k.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hf2 : (((2 * k + 1).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have h4 : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  push_cast
  have heven : (2 : ℝ) * (k : ℝ) + 1 + 1 = 2 * ((k : ℝ) + 1) := by ring
  rw [heven]
  field_simp
  ring

theorem mul_besselHalfReducedSeries_zero (x : ℝ) :
    x * besselHalfReducedSeries 0 ((x / 2) ^ 2) = 2 * Real.sin x := by
  have hhas :
      HasSum (fun k : ℕ => x * besselHalfSeriesTerm 0 ((x / 2) ^ 2) k)
        (x * besselHalfReducedSeries 0 ((x / 2) ^ 2)) :=
    (summable_besselHalfSeriesTerm 0 ((x / 2) ^ 2)).hasSum.mul_left x
  have hsin :
      HasSum (fun k : ℕ => 2 * ((-1 : ℝ) ^ k * x ^ (2 * k + 1) / (((2 * k + 1).factorial : ℕ) : ℝ)))
        (2 * Real.sin x) :=
    (Real.hasSum_sin x).mul_left 2
  have hfun :
      (fun k : ℕ => x * besselHalfSeriesTerm 0 ((x / 2) ^ 2) k) =
        fun k : ℕ => 2 * ((-1 : ℝ) ^ k * x ^ (2 * k + 1) / (((2 * k + 1).factorial : ℕ) : ℝ)) :=
    funext (mul_besselHalfSeriesTerm_zero x)
  rw [hfun] at hhas
  exact hhas.unique hsin

theorem besselJ_one_half_eq_zero_iff {x : ℝ} (hx : 0 < x) :
    Complex.besselJ (1 / 2 : ℂ) (x : ℂ) = 0 ↔ Real.sin x = 0 := by
  have harg : (1 / 2 : ℂ) = ((0 : ℕ) : ℂ) + 1 / 2 := by simp
  rw [harg, besselJ_half_int_eq_zero_iff 0 hx]
  have hmul := mul_besselHalfReducedSeries_zero x
  constructor
  · intro h0
    rw [h0, mul_zero] at hmul
    linarith
  · intro hsin
    rw [hsin, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hx.ne'

lemma cube_mul_besselHalfSeriesTerm_one (x : ℝ) (k : ℕ) :
    x ^ 3 * besselHalfSeriesTerm 1 ((x / 2) ^ 2) k =
      4 * ((-1 : ℝ) ^ (k + 1) * x ^ (2 * (k + 1) + 1) /
            (((2 * (k + 1) + 1).factorial : ℕ) : ℝ) -
          x * ((-1 : ℝ) ^ (k + 1) * x ^ (2 * (k + 1)) /
            (((2 * (k + 1)).factorial : ℕ) : ℝ))) := by
  unfold besselHalfSeriesTerm besselHalfAbsTerm
  have h1 : k + 1 + 1 = k + 2 := by omega
  have h2 : 2 * (k + 1 + 1) = (2 * k + 3) + 1 := by omega
  have h3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
  have h4idx : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [h1, h2, h3, h4idx]
  have hfk2 : (((k + 2).factorial : ℕ) : ℝ) =
      ((k + 2 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) * ((k.factorial : ℕ) : ℝ)) := by
    have : k + 2 = (k + 1) + 1 := by omega
    rw [this, Nat.factorial_succ, Nat.factorial_succ]
    push_cast; ring
  have hf2k4 : ((((2 * k + 3) + 1).factorial : ℕ) : ℝ) =
      (((2 * k + 3) + 1 : ℕ) : ℝ) *
        (((2 * k + 3 : ℕ) : ℝ) * (((2 * k + 2).factorial : ℕ) : ℝ)) := by
    have : 2 * k + 3 = (2 * k + 2) + 1 := by omega
    rw [Nat.factorial_succ, this, Nat.factorial_succ]
    push_cast; ring
  have hf2k3 : (((2 * k + 3).factorial : ℕ) : ℝ) =
      ((2 * k + 3 : ℕ) : ℝ) * (((2 * k + 2).factorial : ℕ) : ℝ) := by
    have : 2 * k + 3 = (2 * k + 2) + 1 := by omega
    rw [this, Nat.factorial_succ]
    push_cast; ring
  rw [hfk2, hf2k4, hf2k3]
  have hy : ((x / 2) ^ 2) ^ k = x ^ (2 * k) / (4 : ℝ) ^ k := by
    rw [div_pow x 2 2, div_pow, ← pow_mul]; norm_num
  have hpow4 : (4 : ℝ) ^ (k + 2) = 16 * (4 : ℝ) ^ k := by
    have : k + 2 = k + 1 + 1 := by omega
    rw [this, pow_succ, pow_succ]; ring
  have hpowx3 : x ^ (2 * k + 3) = x ^ 3 * x ^ (2 * k) := by
    rw [pow_add, mul_comm]
  have hpowx2 : x ^ (2 * k + 2) = x ^ 2 * x ^ (2 * k) := by
    rw [pow_add, mul_comm]
  have heven : (((2 * k + 3) + 1 : ℕ) : ℝ) = 2 * ((k + 2 : ℕ) : ℝ) := by push_cast; ring
  rw [hy, hpow4, hpowx3, hpowx2, heven]
  have hfk : ((k.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hfk_2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hf22 : (((2 * k + 2).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h23 : ((2 * k + 3 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h4k : (4 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  have hsign : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by rw [pow_succ]; ring
  rw [hsign]
  push_cast
  field_simp
  ring

theorem cube_mul_besselHalfReducedSeries_one (x : ℝ) :
    x ^ 3 * besselHalfReducedSeries 1 ((x / 2) ^ 2) =
      4 * (Real.sin x - x * Real.cos x) := by
  let f : ℕ → ℝ := fun n =>
    (-1 : ℝ) ^ n * x ^ (2 * n + 1) / (((2 * n + 1).factorial : ℕ) : ℝ) -
      x * ((-1 : ℝ) ^ n * x ^ (2 * n) / (((2 * n).factorial : ℕ) : ℝ))
  have hf : HasSum f (Real.sin x - x * Real.cos x) :=
    (Real.hasSum_sin x).sub ((Real.hasSum_cos x).mul_left x)
  have hf0 : f 0 = 0 := by simp [f]
  have hf_shift : HasSum (fun k : ℕ => f (k + 1)) (Real.sin x - x * Real.cos x) := by
    rw [← sub_zero (Real.sin x - x * Real.cos x), ← hf0]
    simpa [Finset.sum_range_one] using (hasSum_nat_add_iff' (f := f) 1).mpr hf
  have h4 : HasSum (fun k : ℕ => 4 * f (k + 1)) (4 * (Real.sin x - x * Real.cos x)) :=
    hf_shift.mul_left 4
  have hhas :
      HasSum (fun k : ℕ => x ^ 3 * besselHalfSeriesTerm 1 ((x / 2) ^ 2) k)
        (x ^ 3 * besselHalfReducedSeries 1 ((x / 2) ^ 2)) :=
    (summable_besselHalfSeriesTerm 1 ((x / 2) ^ 2)).hasSum.mul_left (x ^ 3)
  have hfun :
      (fun k : ℕ => x ^ 3 * besselHalfSeriesTerm 1 ((x / 2) ^ 2) k) =
        fun k : ℕ => 4 * f (k + 1) :=
    funext (cube_mul_besselHalfSeriesTerm_one x)
  rw [hfun] at hhas
  exact hhas.unique h4

theorem besselJ_three_halves_eq_zero_iff {x : ℝ} (hx : 0 < x) :
    Complex.besselJ (3 / 2 : ℂ) (x : ℂ) = 0 ↔ Real.sin x - x * Real.cos x = 0 := by
  have harg : (3 / 2 : ℂ) = ((1 : ℕ) : ℂ) + 1 / 2 := by norm_num
  rw [harg, besselJ_half_int_eq_zero_iff 1 hx]
  have hmul := cube_mul_besselHalfReducedSeries_one x
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx.ne'
  constructor
  · intro h0
    rw [h0, mul_zero] at hmul
    linarith
  · intro hsc
    rw [hsc, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hx3

/-! ### Alternating partial-sum inequalities -/

private lemma sum_range_2_mul {g : ℕ → ℝ} (M : ℕ) :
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
  rw [sum_range_2_mul]
  exact Finset.sum_nonneg (fun j _ => hpair j)

private lemma tsum_nonpos_of_even_pair_nonpos {g : ℕ → ℝ} (hg : Summable g)
    (hpair : ∀ j : ℕ, g (2 * j) + g (2 * j + 1) ≤ 0) :
    ∑' i : ℕ, g i ≤ 0 := by
  have hneg : 0 ≤ ∑' i : ℕ, (-g i) :=
    tsum_nonneg_of_even_pair_nonneg hg.neg (fun j => by linarith [hpair j])
  rw [tsum_neg] at hneg
  linarith

theorem besselHalfReducedSeries_ge_even_partial (m M : ℕ) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : 2 * y ≤ ((2 * M + 1 : ℕ) : ℝ) * ((2 * (2 * M + m + 1) + 1 : ℕ) : ℝ)) :
    ∑ k ∈ Finset.range (2 * M), besselHalfSeriesTerm m y k ≤ besselHalfReducedSeries m y := by
  have hsum := summable_besselHalfSeriesTerm m y
  rw [besselHalfReducedSeries, ← hsum.sum_add_tsum_nat_add (2 * M)]
  suffices htail : 0 ≤ ∑' i : ℕ, besselHalfSeriesTerm m y (i + 2 * M) by linarith
  refine tsum_nonneg_of_even_pair_nonneg
    (hsum.comp_injective (add_left_injective (2 * M))) (fun j => ?_)
  have hev : (-1 : ℝ) ^ (2 * j + 2 * M) = 1 := by
    have h : Even (2 * j + 2 * M) := ⟨j + M, by omega⟩
    exact h.neg_one_pow
  have hod : (-1 : ℝ) ^ (2 * j + 1 + 2 * M) = -1 := by
    have h : Odd (2 * j + 1 + 2 * M) := ⟨j + M, by omega⟩
    exact h.neg_one_pow
  rw [besselHalfSeriesTerm, besselHalfSeriesTerm, hev, hod, one_mul, neg_one_mul]
  have hidx : 2 * j + 1 + 2 * M = (2 * j + 2 * M) + 1 := by omega
  rw [hidx]
  have hbound :
      2 * y ≤ ((2 * j + 2 * M + 1 : ℕ) : ℝ) *
        ((2 * (2 * j + 2 * M + m + 1) + 1 : ℕ) : ℝ) := by
    have h1 : ((2 * M + 1 : ℕ) : ℝ) ≤ ((2 * j + 2 * M + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega)
    have h2 :
        ((2 * (2 * M + m + 1) + 1 : ℕ) : ℝ) ≤
          ((2 * (2 * j + 2 * M + m + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega)
    exact hy.trans (mul_le_mul h1 h2 (by positivity) (by positivity))
  linarith [besselHalfAbsTerm_succ_le m hy0 hbound]

theorem besselHalfReducedSeries_le_odd_partial (m M : ℕ) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : 2 * y ≤ ((2 * M + 2 : ℕ) : ℝ) * ((2 * (2 * M + 1 + m + 1) + 1 : ℕ) : ℝ)) :
    besselHalfReducedSeries m y ≤ ∑ k ∈ Finset.range (2 * M + 1), besselHalfSeriesTerm m y k := by
  have hsum := summable_besselHalfSeriesTerm m y
  rw [besselHalfReducedSeries, ← hsum.sum_add_tsum_nat_add (2 * M + 1)]
  suffices htail : ∑' i : ℕ, besselHalfSeriesTerm m y (i + (2 * M + 1)) ≤ 0 by linarith
  refine tsum_nonpos_of_even_pair_nonpos
    (hsum.comp_injective (add_left_injective (2 * M + 1))) (fun j => ?_)
  have hod : (-1 : ℝ) ^ (2 * j + (2 * M + 1)) = -1 := by
    have h : Odd (2 * j + (2 * M + 1)) := ⟨j + M, by omega⟩
    exact h.neg_one_pow
  have hev : (-1 : ℝ) ^ (2 * j + 1 + (2 * M + 1)) = 1 := by
    have h : Even (2 * j + 1 + (2 * M + 1)) := ⟨j + M + 1, by omega⟩
    exact h.neg_one_pow
  rw [besselHalfSeriesTerm, besselHalfSeriesTerm, hod, hev, neg_one_mul, one_mul]
  have hidx : 2 * j + 1 + (2 * M + 1) = (2 * j + (2 * M + 1)) + 1 := by omega
  rw [hidx]
  have hbound :
      2 * y ≤ ((2 * j + (2 * M + 1) + 1 : ℕ) : ℝ) *
        ((2 * (2 * j + (2 * M + 1) + m + 1) + 1 : ℕ) : ℝ) := by
    have h1 : ((2 * M + 2 : ℕ) : ℝ) ≤ ((2 * j + (2 * M + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega)
    have h2 :
        ((2 * (2 * M + 1 + m + 1) + 1 : ℕ) : ℝ) ≤
          ((2 * (2 * j + (2 * M + 1) + m + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega)
    exact hy.trans (mul_le_mul h1 h2 (by positivity) (by positivity))
  linarith [besselHalfAbsTerm_succ_le m hy0 hbound]

/-! ### Quantitative rational enclosures for $\pi = j_{1/2, 1}$ and $j_{3/2, 1}$ -/

theorem pi_gt_31415_div_10000_and_lt_31416_div_10000 :
    31415 / 10000 < Real.pi ∧ Real.pi < 31416 / 10000 := by
  have hsin_pos : 0 < Real.sin (31415 / 10000) := by
    set x : ℝ := 31415 / 10000
    have hlow := besselHalfReducedSeries_ge_even_partial 0 4 (sq_nonneg (x / 2))
      (by norm_num [x])
    have hval : 0 < ∑ k ∈ Finset.range (2 * 4), besselHalfSeriesTerm 0 ((x / 2) ^ 2) k := by
      unfold besselHalfSeriesTerm besselHalfAbsTerm
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num [x]
    have hmul := mul_besselHalfReducedSeries_zero x
    have hxpos : (0 : ℝ) < x := by norm_num [x]
    have hpos : 0 < x * besselHalfReducedSeries 0 ((x / 2) ^ 2) :=
      mul_pos hxpos (lt_of_lt_of_le hval hlow)
    rw [hmul] at hpos
    linarith
  have hsin_neg : Real.sin (31416 / 10000) < 0 := by
    set x : ℝ := 31416 / 10000
    have hup := besselHalfReducedSeries_le_odd_partial 0 4 (sq_nonneg (x / 2))
      (by norm_num [x])
    have hval : ∑ k ∈ Finset.range (2 * 4 + 1), besselHalfSeriesTerm 0 ((x / 2) ^ 2) k < 0 := by
      unfold besselHalfSeriesTerm besselHalfAbsTerm
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
      norm_num [x]
    have hmul := mul_besselHalfReducedSeries_zero x
    have hxpos : (0 : ℝ) < x := by norm_num [x]
    have hneg : x * besselHalfReducedSeries 0 ((x / 2) ^ 2) < 0 :=
      mul_neg_of_pos_of_neg hxpos (lt_of_le_of_lt hup hval)
    rw [hmul] at hneg
    linarith
  constructor
  · by_contra hle
    push Not at hle
    have hle2pi : (31415 / 10000 : ℝ) - Real.pi ≤ Real.pi := by
      linarith [Real.two_le_pi]
    have hnonneg : 0 ≤ Real.sin ((31415 / 10000 : ℝ) - Real.pi) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hle) hle2pi
    rw [Real.sin_sub_pi] at hnonneg
    linarith
  · by_contra hge
    push Not at hge
    have hnonneg : 0 ≤ Real.sin (31416 / 10000) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by norm_num) hge
    linarith

/-- The spherical Bessel profile `g(x) = sin x - x cos x` for $\nu = 3/2$. -/
def sphericalBessel3Over2Profile (x : ℝ) : ℝ :=
  Real.sin x - x * Real.cos x

lemma continuous_sphericalBessel3Over2Profile :
    Continuous sphericalBessel3Over2Profile :=
  Real.continuous_sin.sub (continuous_id.mul Real.continuous_cos)

lemma hasDerivAt_sphericalBessel3Over2Profile (x : ℝ) :
    HasDerivAt sphericalBessel3Over2Profile (x * Real.sin x) x := by
  have h := (Real.hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (Real.hasDerivAt_cos x))
  have hd : Real.cos x - (1 * Real.cos x + id x * -Real.sin x) = x * Real.sin x := by
    dsimp; ring
  rw [hd] at h
  exact h

lemma sphericalBessel3Over2Profile_pos_on_Ioc_pi {x : ℝ} (hx0 : 0 < x) (hxpi : x ≤ Real.pi) :
    0 < sphericalBessel3Over2Profile x := by
  have hmono : StrictMonoOn sphericalBessel3Over2Profile (Set.Icc 0 Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi)
      continuous_sphericalBessel3Over2Profile.continuousOn (fun z hz => ?_)
    rw [interior_Icc] at hz
    rw [(hasDerivAt_sphericalBessel3Over2Profile z).deriv]
    exact mul_pos hz.1 (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)
  have h0 : sphericalBessel3Over2Profile 0 = 0 := by simp [sphericalBessel3Over2Profile]
  rw [← h0]
  exact hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx0.le, hxpi⟩ hx0

lemma sphericalBessel3Over2Profile_strictAntiOn :
    StrictAntiOn sphericalBessel3Over2Profile (Set.Icc Real.pi (3 * Real.pi / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc Real.pi (3 * Real.pi / 2))
    continuous_sphericalBessel3Over2Profile.continuousOn (fun z hz => ?_)
  rw [interior_Icc] at hz
  rw [(hasDerivAt_sphericalBessel3Over2Profile z).deriv]
  have hz_pos : 0 < z := Real.pi_pos.trans hz.1
  have hsin_neg : Real.sin z < 0 := by
    have hsub_pos : 0 < z - Real.pi := sub_pos.mpr hz.1
    have hsub_lt : z - Real.pi < Real.pi := by linarith [hz.2, Real.pi_pos]
    have hpos := Real.sin_pos_of_pos_of_lt_pi hsub_pos hsub_lt
    rw [Real.sin_sub_pi] at hpos
    linarith
  exact mul_neg_of_pos_of_neg hz_pos hsin_neg

theorem sphericalBessel3Over2Profile_44934_pos :
    0 < sphericalBessel3Over2Profile (44934 / 10000) := by
  set x : ℝ := 44934 / 10000
  have hlow := besselHalfReducedSeries_ge_even_partial 1 5 (sq_nonneg (x / 2))
    (by norm_num [x])
  have hval : 0 < ∑ k ∈ Finset.range (2 * 5), besselHalfSeriesTerm 1 ((x / 2) ^ 2) k := by
    unfold besselHalfSeriesTerm besselHalfAbsTerm
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num [x]
  have hmul := cube_mul_besselHalfReducedSeries_one x
  have hx3 : (0 : ℝ) < x ^ 3 := by norm_num [x]
  have hpos : 0 < x ^ 3 * besselHalfReducedSeries 1 ((x / 2) ^ 2) :=
    mul_pos hx3 (lt_of_lt_of_le hval hlow)
  rw [hmul] at hpos
  unfold sphericalBessel3Over2Profile
  linarith

theorem sphericalBessel3Over2Profile_44935_neg :
    sphericalBessel3Over2Profile (44935 / 10000) < 0 := by
  set x : ℝ := 44935 / 10000
  have hup := besselHalfReducedSeries_le_odd_partial 1 5 (sq_nonneg (x / 2))
    (by norm_num [x])
  have hval : ∑ k ∈ Finset.range (2 * 5 + 1), besselHalfSeriesTerm 1 ((x / 2) ^ 2) k < 0 := by
    unfold besselHalfSeriesTerm besselHalfAbsTerm
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
    norm_num [x]
  have hmul := cube_mul_besselHalfReducedSeries_one x
  have hx3 : (0 : ℝ) < x ^ 3 := by norm_num [x]
  have hneg : x ^ 3 * besselHalfReducedSeries 1 ((x / 2) ^ 2) < 0 :=
    mul_neg_of_pos_of_neg hx3 (lt_of_le_of_lt hup hval)
  rw [hmul] at hneg
  unfold sphericalBessel3Over2Profile
  linarith

theorem sphericalBessel3Over2Profile_pos_on_Ioc_cutoff {x : ℝ}
    (hx0 : 0 < x) (hxhi : x ≤ 44934 / 10000) :
    0 < sphericalBessel3Over2Profile x := by
  rcases le_or_gt x Real.pi with hpi | hpi
  · exact sphericalBessel3Over2Profile_pos_on_Ioc_pi hx0 hpi
  · obtain ⟨hpi_lo, _⟩ := pi_gt_31415_div_10000_and_lt_31416_div_10000
    have hcut_lt : (44934 / 10000 : ℝ) ≤ 3 * Real.pi / 2 := by linarith
    rcases eq_or_lt_of_le hxhi with rfl | hlt
    · exact sphericalBessel3Over2Profile_44934_pos
    · exact lt_trans sphericalBessel3Over2Profile_44934_pos
        (sphericalBessel3Over2Profile_strictAntiOn
          ⟨hpi.le, hlt.le.trans hcut_lt⟩ ⟨by linarith, hcut_lt⟩ hlt)

/-! ### First positive zeros $j_{1/2, 1}$, $j_{3/2, 1}$ and `ashbaughBenguriaConstant3D` -/

/-- Set of positive real zeros of Mathlib's `Complex.besselJ ν`. -/
def positiveBesselZerosComplex (ν : ℂ) : Set ℝ :=
  {x : ℝ | 0 < x ∧ Complex.besselJ ν (x : ℂ) = 0}

/-- First positive zero $j_{1/2, 1}$ of Mathlib's `Complex.besselJ (1 / 2)`. -/
def firstZeroBesselJ1Over2 : ℝ :=
  sInf (positiveBesselZerosComplex (1 / 2))

/-- First positive zero $j_{3/2, 1}$ of Mathlib's `Complex.besselJ (3 / 2)`. -/
def firstZeroBesselJ3Over2 : ℝ :=
  sInf (positiveBesselZerosComplex (3 / 2))

/-- The three-dimensional Ashbaugh–Benguria constant $K_3 = (j_{3/2, 1} / j_{1/2, 1})^2$. -/
def ashbaughBenguriaConstant3D : ℝ :=
  (firstZeroBesselJ3Over2 / firstZeroBesselJ1Over2) ^ 2

theorem firstZeroBesselJ1Over2_eq_pi :
    firstZeroBesselJ1Over2 = Real.pi := by
  unfold firstZeroBesselJ1Over2
  apply le_antisymm
  · refine csInf_le ⟨0, fun x hx => hx.1.le⟩ ⟨Real.pi_pos, ?_⟩
    rw [besselJ_one_half_eq_zero_iff Real.pi_pos]
    exact Real.sin_pi
  · refine le_csInf ⟨Real.pi, Real.pi_pos, (besselJ_one_half_eq_zero_iff Real.pi_pos).mpr Real.sin_pi⟩
      (fun x hx => ?_)
    by_contra hlt
    push Not at hlt
    have h0 := (besselJ_one_half_eq_zero_iff hx.1).mp hx.2
    linarith [Real.sin_pos_of_pos_of_lt_pi hx.1 hlt]

theorem exists_zero_besselJ_three_halves_in_Ioo :
    ∃ z : ℝ, 44934 / 10000 < z ∧ z < 44935 / 10000 ∧
      Complex.besselJ (3 / 2 : ℂ) (z : ℂ) = 0 := by
  have ha := sphericalBessel3Over2Profile_44934_pos
  have hb := sphericalBessel3Over2Profile_44935_neg
  obtain ⟨z, hzIcc, hz0⟩ :=
    intermediate_value_Icc' (by norm_num : (44934 / 10000 : ℝ) ≤ 44935 / 10000)
      continuous_sphericalBessel3Over2Profile.continuousOn ⟨hb.le, ha.le⟩
  have hne_lo : z ≠ 44934 / 10000 := fun h => by rw [h] at hz0; linarith
  have hne_hi : z ≠ 44935 / 10000 := fun h => by rw [h] at hz0; linarith
  have hz_pos : 0 < z := by linarith [hzIcc.1]
  exact ⟨z, lt_of_le_of_ne hzIcc.1 hne_lo.symm, lt_of_le_of_ne hzIcc.2 hne_hi,
    (besselJ_three_halves_eq_zero_iff hz_pos).mpr hz0⟩

theorem positiveBesselZerosComplex_three_halves_eq_closed :
    positiveBesselZerosComplex (3 / 2) =
      {x : ℝ | 44934 / 10000 ≤ x ∧ sphericalBessel3Over2Profile x = 0} := by
  ext x
  simp only [positiveBesselZerosComplex, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx0, hzx⟩
    have hsc : sphericalBessel3Over2Profile x = 0 :=
      (besselJ_three_halves_eq_zero_iff hx0).mp hzx
    refine ⟨?_, hsc⟩
    by_contra hlt
    push Not at hlt
    linarith [sphericalBessel3Over2Profile_pos_on_Ioc_cutoff hx0 hlt.le]
  · rintro ⟨hxge, hsc⟩
    have hx0 : 0 < x := by linarith
    exact ⟨hx0, (besselJ_three_halves_eq_zero_iff hx0).mpr hsc⟩

theorem firstZeroBesselJ3Over2_mem_and_bounds :
    0 < firstZeroBesselJ3Over2 ∧
    Complex.besselJ (3 / 2 : ℂ) (firstZeroBesselJ3Over2 : ℂ) = 0 ∧
    Real.sin firstZeroBesselJ3Over2 -
      firstZeroBesselJ3Over2 * Real.cos firstZeroBesselJ3Over2 = 0 ∧
    44934 / 10000 < firstZeroBesselJ3Over2 ∧
    firstZeroBesselJ3Over2 < 44935 / 10000 ∧
    (∀ x : ℝ, 0 < x → Complex.besselJ (3 / 2 : ℂ) (x : ℂ) = 0 →
      firstZeroBesselJ3Over2 ≤ x) := by
  obtain ⟨z, hzlo, hzhi, hzz⟩ := exists_zero_besselJ_three_halves_in_Ioo
  have hne : (positiveBesselZerosComplex (3 / 2)).Nonempty := ⟨z, by linarith, hzz⟩
  have hbdd : BddBelow (positiveBesselZerosComplex (3 / 2)) := by
    refine ⟨44934 / 10000, fun x hx => ?_⟩
    rw [positiveBesselZerosComplex_three_halves_eq_closed] at hx
    exact hx.1
  have hclosed : IsClosed (positiveBesselZerosComplex (3 / 2)) := by
    rw [positiveBesselZerosComplex_three_halves_eq_closed]
    exact isClosed_Ici.inter (isClosed_eq continuous_sphericalBessel3Over2Profile continuous_const)
  have hmem : firstZeroBesselJ3Over2 ∈ positiveBesselZerosComplex (3 / 2) :=
    hclosed.csInf_mem hne hbdd
  have hge : 44934 / 10000 ≤ firstZeroBesselJ3Over2 := by
    have hm := hmem
    rw [positiveBesselZerosComplex_three_halves_eq_closed] at hm
    exact hm.1
  have hne_lo : firstZeroBesselJ3Over2 ≠ 44934 / 10000 := by
    intro heq
    have hm := hmem
    rw [positiveBesselZerosComplex_three_halves_eq_closed, heq] at hm
    linarith [sphericalBessel3Over2Profile_44934_pos, hm.2]
  have hle_z : firstZeroBesselJ3Over2 ≤ z := csInf_le hbdd ⟨by linarith, hzz⟩
  refine ⟨hmem.1, hmem.2, (besselJ_three_halves_eq_zero_iff hmem.1).mp hmem.2,
    lt_of_le_of_ne hge hne_lo.symm, lt_of_le_of_lt hle_z hzhi,
    fun x hx hzx => csInf_le hbdd ⟨hx, hzx⟩⟩

/-- Rational enclosure of the 3D Ashbaugh–Benguria constant
$K_3 = (j_{3/2, 1} / j_{1/2, 1})^2 = (j_{3/2, 1} / \pi)^2$:
`20456 / 10000 < ashbaughBenguriaConstant3D < 2046 / 1000 < 41 / 20`. -/
theorem ashbaughBenguriaConstant3D_bounds :
    ashbaughBenguriaConstant3D = (firstZeroBesselJ3Over2 / Real.pi) ^ 2 ∧
    20456 / 10000 < ashbaughBenguriaConstant3D ∧
    ashbaughBenguriaConstant3D < 2046 / 1000 ∧
    (2046 : ℝ) / 1000 < 41 / 20 := by
  have hpi_eq := firstZeroBesselJ1Over2_eq_pi
  obtain ⟨hpi_lo, hpi_hi⟩ := pi_gt_31415_div_10000_and_lt_31416_div_10000
  obtain ⟨hj3_pos, _, _, hj3_lo, hj3_hi, _⟩ := firstZeroBesselJ3Over2_mem_and_bounds
  have heq : ashbaughBenguriaConstant3D = (firstZeroBesselJ3Over2 / Real.pi) ^ 2 := by
    unfold ashbaughBenguriaConstant3D
    rw [hpi_eq]
  refine ⟨heq, ?_, ?_, by norm_num⟩
  · rw [heq]
    have hdiv_lo : (44934 / 10000 : ℝ) / (31416 / 10000) < firstZeroBesselJ3Over2 / Real.pi := by
      have h1 : (44934 / 10000 : ℝ) / (31416 / 10000) < (44934 / 10000 : ℝ) / Real.pi :=
        div_lt_div_of_pos_left (by norm_num) Real.pi_pos hpi_hi
      have h2 : (44934 / 10000 : ℝ) / Real.pi < firstZeroBesselJ3Over2 / Real.pi :=
        div_lt_div_of_pos_right hj3_lo Real.pi_pos
      exact h1.trans h2
    have hsq := pow_lt_pow_left₀ hdiv_lo (by norm_num) (by decide : 2 ≠ 0)
    exact lt_trans (by norm_num) hsq
  · rw [heq]
    have hdiv_hi : firstZeroBesselJ3Over2 / Real.pi < (44935 / 10000 : ℝ) / (31415 / 10000) := by
      have h1 : firstZeroBesselJ3Over2 / Real.pi < (44935 / 10000 : ℝ) / Real.pi :=
        div_lt_div_of_pos_right hj3_hi Real.pi_pos
      have h2 : (44935 / 10000 : ℝ) / Real.pi < (44935 / 10000 : ℝ) / (31415 / 10000) :=
        div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi_lo
      exact h1.trans h2
    have hsq := pow_lt_pow_left₀ hdiv_hi (div_nonneg hj3_pos.le Real.pi_pos.le) (by decide : 2 ≠ 0)
    exact lt_trans hsq (by norm_num)

end

end TruthMines.ThreeDimDirichletEigenvalueRatios
