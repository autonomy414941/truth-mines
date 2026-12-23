module

public import TruthMines.Core.Geometry.TorusSpectralDual

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Periodic Sobolev Frequency Weights and Lattice Summability

This module defines the unit-torus frequency vector `torusFreq k = freqVec (-1) k = 2π • k ∈ ℝ^d`
(specializing `TruthMines.Core.TorusSpectralDual.freqVec` to period `1`), the Bessel-potential
Sobolev weight `sobolevWeight s k = (1 + ‖torusFreq k‖ ^ 2) ^ (s / 2)` for arbitrary real order
`s : ℝ`, and establishes the algebraic, comparison, decay, and lattice summability estimates needed
throughout the periodic Sobolev package:

* `sobolevWeight_pos`, `sobolevWeight_neg_mode`, `sobolevWeight_add`, `sobolevWeight_mono`,
  `sobolevWeight_sq`, and `sobolevWeight_zero`.
* `sobolevWeight_subadd_mul`: subadditivity bound
  `sobolevWeight s k ≤ max 1 (2 ^ (s - 1)) * (sobolevWeight s m + sobolevWeight s (k - m))`
  for `0 ≤ s`.
* `four_pi_sq_le_norm_torusFreq_sq` and `freq_tail_weight_le`: uniform lower bounds on nonzero
  frequencies and frequencies outside `[-R, R]^d`.
* `tendsto_sobolevWeight_neg_cofinite`: decay `sobolevWeight (-r) k → 0` along `Filter.cofinite`
  for every `0 < r`.
* `summable_one_add_norm_torusFreq_sq_rpow_neg` and `summable_sobolevWeight_neg_sq`:
  `∑' k : Fin d → ℤ, (1 + ‖torusFreq k‖ ^ 2) ^ (-s) < ∞` whenever `(d : ℝ) < 2 * s`.
-/

@[expose] public section

namespace TruthMines.Core.Analysis.FluidKinetic

noncomputable section

open Filter Topology
open TruthMines.Core.EuclideanPeriodization TruthMines.Core.TorusSpectralDual

/-- Spatial frequency vector `2π • k ∈ ℝ^d` associated to a Fourier mode `k : Fin d → ℤ` on the
unit torus `UnitAddTorus (Fin d)`, obtained by specializing `TorusSpectralDual.freqVec` to period
`(-1) + 2 = 1`. -/
def torusFreq {d : ℕ} (k : Fin d → ℤ) : Space d :=
  freqVec (-1) k

@[simp]
theorem torusFreq_apply {d : ℕ} (k : Fin d → ℤ) (i : Fin d) :
    torusFreq k i = 2 * Real.pi * (k i : ℝ) := by
  simp only [torusFreq, freqVec, PiLp.toLp_apply]
  norm_num

@[simp]
theorem torusFreq_zero {d : ℕ} : torusFreq (d := d) 0 = 0 :=
  freqVec_zero (-1)

theorem torusFreq_neg {d : ℕ} (k : Fin d → ℤ) : torusFreq (-k) = -torusFreq k := by
  ext i
  simp [torusFreq_apply]

theorem torusFreq_add {d : ℕ} (k m : Fin d → ℤ) : torusFreq (k + m) = torusFreq k + torusFreq m := by
  ext i
  simp [torusFreq_apply]
  ring

theorem torusFreq_sub {d : ℕ} (k m : Fin d → ℤ) : torusFreq (k - m) = torusFreq k - torusFreq m := by
  ext i
  simp [torusFreq_apply]
  ring

theorem torusFreq_ne_zero {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) : torusFreq k ≠ 0 := by
  intro hzero
  apply hk
  ext i
  have hi : 2 * Real.pi * (k i : ℝ) = 0 := by
    simpa [torusFreq_apply] using congr_arg (fun v : Space d => v i) hzero
  have hki : (k i : ℝ) = 0 :=
    (mul_eq_zero.mp hi).resolve_left (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  exact_mod_cast hki

theorem norm_torusFreq_sq {d : ℕ} (k : Fin d → ℤ) :
    ‖torusFreq k‖ ^ 2 = ∑ i : Fin d, (2 * Real.pi * (k i : ℝ)) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [torusFreq_apply, Real.norm_eq_abs, sq_abs]

theorem norm_torusFreq_sq_pos {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    0 < ‖torusFreq k‖ ^ 2 :=
  sq_pos_of_pos (norm_pos_iff.mpr (torusFreq_ne_zero hk))

theorem norm_torusFreq_neg {d : ℕ} (k : Fin d → ℤ) : ‖torusFreq (-k)‖ = ‖torusFreq k‖ := by
  rw [torusFreq_neg, norm_neg]

theorem four_pi_sq_mul_sq_le_norm_torusFreq_sq {d : ℕ} (k : Fin d → ℤ) (i : Fin d) :
    (2 * Real.pi * (k i : ℝ)) ^ 2 ≤ ‖torusFreq k‖ ^ 2 := by
  rw [norm_torusFreq_sq]
  exact Finset.single_le_sum (fun j _ => sq_nonneg (2 * Real.pi * (k j : ℝ))) (Finset.mem_univ i)

theorem four_pi_sq_le_norm_torusFreq_sq {d : ℕ} {k : Fin d → ℤ} (hk : k ≠ 0) :
    (2 * Real.pi) ^ 2 ≤ ‖torusFreq k‖ ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hk
  have h1 : (1 : ℝ) ≤ |(k i : ℝ)| := by
    have h1z : (1 : ℤ) ≤ |k i| := Int.one_le_abs hi
    exact_mod_cast h1z
  calc (2 * Real.pi) ^ 2
      = (2 * Real.pi * 1) ^ 2 := by ring
    _ ≤ (2 * Real.pi * |(k i : ℝ)|) ^ 2 := by
        gcongr
    _ = (2 * Real.pi * (k i : ℝ)) ^ 2 := by
        rw [mul_pow, sq_abs, ← mul_pow]
    _ ≤ ‖torusFreq k‖ ^ 2 := four_pi_sq_mul_sq_le_norm_torusFreq_sq k i

/-- The Bessel-potential Sobolev weight `⟨2π k⟩^s = (1 + ‖2π k‖²) ^ (s / 2)` for `s : ℝ`. -/
def sobolevWeight {d : ℕ} (s : ℝ) (k : Fin d → ℤ) : ℝ :=
  (1 + ‖torusFreq k‖ ^ 2) ^ (s / 2)

theorem one_add_norm_torusFreq_sq_pos {d : ℕ} (k : Fin d → ℤ) :
    0 < 1 + ‖torusFreq k‖ ^ 2 := by
  positivity

theorem one_le_one_add_norm_torusFreq_sq {d : ℕ} (k : Fin d → ℤ) :
    1 ≤ 1 + ‖torusFreq k‖ ^ 2 := by
  linarith [sq_nonneg ‖torusFreq k‖]

theorem sobolevWeight_pos {d : ℕ} (s : ℝ) (k : Fin d → ℤ) :
    0 < sobolevWeight s k :=
  Real.rpow_pos_of_pos (one_add_norm_torusFreq_sq_pos k) (s / 2)

theorem sobolevWeight_nonneg {d : ℕ} (s : ℝ) (k : Fin d → ℤ) :
    0 ≤ sobolevWeight s k :=
  (sobolevWeight_pos s k).le

@[simp]
theorem sobolevWeight_zero {d : ℕ} (k : Fin d → ℤ) :
    sobolevWeight 0 k = 1 := by
  simp [sobolevWeight]

@[simp]
theorem sobolevWeight_zero_mode {d : ℕ} (s : ℝ) :
    sobolevWeight (d := d) s 0 = 1 := by
  simp [sobolevWeight]

theorem sobolevWeight_neg_mode {d : ℕ} (s : ℝ) (k : Fin d → ℤ) :
    sobolevWeight s (-k) = sobolevWeight s k := by
  simp [sobolevWeight, norm_torusFreq_neg]

theorem sobolevWeight_add {d : ℕ} (s t : ℝ) (k : Fin d → ℤ) :
    sobolevWeight (s + t) k = sobolevWeight s k * sobolevWeight t k := by
  unfold sobolevWeight
  rw [add_div, Real.rpow_add (one_add_norm_torusFreq_sq_pos k)]

theorem sobolevWeight_sub {d : ℕ} (s t : ℝ) (k : Fin d → ℤ) :
    sobolevWeight (s - t) k = sobolevWeight s k / sobolevWeight t k := by
  unfold sobolevWeight
  rw [sub_div, Real.rpow_sub (one_add_norm_torusFreq_sq_pos k)]

theorem sobolevWeight_neg_order {d : ℕ} (s : ℝ) (k : Fin d → ℤ) :
    sobolevWeight (-s) k = (sobolevWeight s k)⁻¹ := by
  unfold sobolevWeight
  rw [neg_div, Real.rpow_neg (one_add_norm_torusFreq_sq_pos k).le]

theorem sobolevWeight_mul_neg {d : ℕ} (s : ℝ) (k : Fin d → ℤ) :
    sobolevWeight s k * sobolevWeight (-s) k = 1 := by
  rw [sobolevWeight_neg_order, mul_inv_cancel₀ (sobolevWeight_pos s k).ne']

theorem sobolevWeight_sq {d : ℕ} (s : ℝ) (k : Fin d → ℤ) :
    sobolevWeight s k ^ 2 = (1 + ‖torusFreq k‖ ^ 2) ^ s := by
  unfold sobolevWeight
  rw [← Real.rpow_natCast, ← Real.rpow_mul (one_add_norm_torusFreq_sq_pos k).le]
  congr 1
  push_cast
  ring

theorem sobolevWeight_two {d : ℕ} (k : Fin d → ℤ) :
    sobolevWeight 2 k = 1 + ‖torusFreq k‖ ^ 2 := by
  unfold sobolevWeight
  norm_num

theorem sobolevWeight_one {d : ℕ} (k : Fin d → ℤ) :
    sobolevWeight 1 k = √(1 + ‖torusFreq k‖ ^ 2) := by
  unfold sobolevWeight
  rw [Real.sqrt_eq_rpow]

theorem sobolevWeight_mono {d : ℕ} {s t : ℝ} (hst : t ≤ s) (k : Fin d → ℤ) :
    sobolevWeight t k ≤ sobolevWeight s k :=
  Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm_torusFreq_sq k) (by linarith)

theorem one_le_sobolevWeight {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (k : Fin d → ℤ) :
    1 ≤ sobolevWeight s k := by
  simpa only [sobolevWeight_zero] using sobolevWeight_mono hs k

theorem norm_torusFreq_le_sobolevWeight_one {d : ℕ} (k : Fin d → ℤ) :
    ‖torusFreq k‖ ≤ sobolevWeight 1 k := by
  rw [sobolevWeight_one]
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem norm_torusFreq_pow_le_sobolevWeight {d : ℕ} (j : ℕ) (k : Fin d → ℤ) :
    ‖torusFreq k‖ ^ j ≤ sobolevWeight (j : ℝ) k := by
  calc ‖torusFreq k‖ ^ j
      ≤ sobolevWeight 1 k ^ j :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_torusFreq_le_sobolevWeight_one k) j
    _ = ((1 + ‖torusFreq k‖ ^ 2) ^ ((1 : ℝ) / 2)) ^ (j : ℝ) := by
        rw [sobolevWeight, Real.rpow_natCast]
    _ = sobolevWeight (j : ℝ) k := by
        unfold sobolevWeight
        rw [← Real.rpow_mul (one_add_norm_torusFreq_sq_pos k).le]
        congr 1
        ring

theorem abs_torusFreq_apply_le_sobolevWeight_one {d : ℕ} (k : Fin d → ℤ) (i : Fin d) :
    |torusFreq k i| ≤ sobolevWeight 1 k := by
  calc |torusFreq k i|
      = ‖torusFreq k i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖torusFreq k‖ := PiLp.norm_apply_le (torusFreq k) i
    _ ≤ sobolevWeight 1 k := norm_torusFreq_le_sobolevWeight_one k

/-- Triangle inequality for the Bessel bracket:
`⟨2π (m + n)⟩ ≤ ⟨2π m⟩ + ⟨2π n⟩`. -/
theorem sobolevWeight_one_add_le {d : ℕ} (m n : Fin d → ℤ) :
    sobolevWeight 1 (m + n) ≤ sobolevWeight 1 m + sobolevWeight 1 n := by
  rw [sobolevWeight_one, sobolevWeight_one, sobolevWeight_one]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have htri : ‖torusFreq (m + n)‖ ≤ ‖torusFreq m‖ + ‖torusFreq n‖ := by
    rw [torusFreq_add]
    exact norm_add_le _ _
  have hsq : ‖torusFreq (m + n)‖ ^ 2 ≤ (‖torusFreq m‖ + ‖torusFreq n‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hm : ‖torusFreq m‖ ≤ √(1 + ‖torusFreq m‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hn : ‖torusFreq n‖ ≤ √(1 + ‖torusFreq n‖ ^ 2) :=
    Real.le_sqrt_of_sq_le (by linarith)
  have hprod : ‖torusFreq m‖ * ‖torusFreq n‖ ≤
      √(1 + ‖torusFreq m‖ ^ 2) * √(1 + ‖torusFreq n‖ ^ 2) :=
    mul_le_mul hm hn (norm_nonneg _) (Real.sqrt_nonneg _)
  have hsm : √(1 + ‖torusFreq m‖ ^ 2) ^ 2 = 1 + ‖torusFreq m‖ ^ 2 :=
    Real.sq_sqrt (one_add_norm_torusFreq_sq_pos m).le
  have hsn : √(1 + ‖torusFreq n‖ ^ 2) ^ 2 = 1 + ‖torusFreq n‖ ^ 2 :=
    Real.sq_sqrt (one_add_norm_torusFreq_sq_pos n).le
  nlinarith

/-- Elementary power subadditivity constant `max 1 (2 ^ (s - 1))` for `(a + b)^s ≤ C (a^s + b^s)`. -/
def sobolevSubaddConst (s : ℝ) : ℝ :=
  max 1 ((2 : ℝ) ^ (s - 1))

theorem one_le_sobolevSubaddConst (s : ℝ) : 1 ≤ sobolevSubaddConst s :=
  le_max_left _ _

theorem sobolevSubaddConst_pos (s : ℝ) : 0 < sobolevSubaddConst s :=
  lt_of_lt_of_le zero_lt_one (one_le_sobolevSubaddConst s)

private theorem add_rpow_le_const {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : 0 ≤ s) :
    (a + b) ^ s ≤ sobolevSubaddConst s * (a ^ s + b ^ s) := by
  by_cases h1 : s ≤ 1
  · calc (a + b) ^ s
        ≤ a ^ s + b ^ s := Real.rpow_add_le_add_rpow ha hb hs h1
      _ = 1 * (a ^ s + b ^ s) := (one_mul _).symm
      _ ≤ sobolevSubaddConst s * (a ^ s + b ^ s) :=
          mul_le_mul_of_nonneg_right (one_le_sobolevSubaddConst s) (by positivity)
  · have h1' : 1 ≤ s := le_of_not_ge h1
    have hconv : ((a + b) / 2) ^ s ≤ (a ^ s + b ^ s) / 2 := by
      have h := convexOn_rpow h1'
      have hmem := h.2 (Set.mem_Ici.mpr ha) (Set.mem_Ici.mpr hb)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa only [smul_eq_mul,
        show (1 / 2 : ℝ) * a + 1 / 2 * b = (a + b) / 2 by ring,
        show (1 / 2 : ℝ) * a ^ s + 1 / 2 * b ^ s = (a ^ s + b ^ s) / 2 by ring] using hmem
    have h2pow : (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (s - 1) := by
      conv_lhs => rw [show s = 1 + (s - 1) by ring]
      rw [Real.rpow_add two_pos, Real.rpow_one]
    have hmain : (a + b) ^ s ≤ (2 : ℝ) ^ (s - 1) * (a ^ s + b ^ s) := by
      rw [Real.div_rpow (by linarith) zero_le_two] at hconv
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ s := Real.rpow_pos_of_pos two_pos s
      have hmul := mul_le_mul_of_nonneg_left hconv h2pos.le
      rw [mul_div_cancel₀ _ h2pos.ne', h2pow] at hmul
      linarith
    exact hmain.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

/-- Subadditivity of `sobolevWeight` for nonnegative Sobolev index `0 ≤ s`:
`⟨2π k⟩^s ≤ sobolevSubaddConst s * (⟨2π m⟩^s + ⟨2π (k - m)⟩^s)`. -/
theorem sobolevWeight_le_subadd {d : ℕ} {s : ℝ} (hs : 0 ≤ s) (k m : Fin d → ℤ) :
    sobolevWeight s k ≤
      sobolevSubaddConst s * (sobolevWeight s m + sobolevWeight s (k - m)) := by
  have heq : ∀ j : Fin d → ℤ, sobolevWeight s j = sobolevWeight 1 j ^ s := by
    intro j
    unfold sobolevWeight
    rw [← Real.rpow_mul (one_add_norm_torusFreq_sq_pos j).le]
    congr 1
    ring
  rw [heq k, heq m, heq (k - m)]
  have htri : sobolevWeight 1 k ≤ sobolevWeight 1 m + sobolevWeight 1 (k - m) := by
    have := sobolevWeight_one_add_le m (k - m)
    simpa only [add_sub_cancel] using this
  calc sobolevWeight 1 k ^ s
      ≤ (sobolevWeight 1 m + sobolevWeight 1 (k - m)) ^ s :=
        Real.rpow_le_rpow (sobolevWeight_nonneg 1 k) htri hs
    _ ≤ sobolevSubaddConst s * (sobolevWeight 1 m ^ s + sobolevWeight 1 (k - m) ^ s) :=
        add_rpow_le_const (sobolevWeight_nonneg 1 m) (sobolevWeight_nonneg 1 (k - m)) hs

/-- The finite frequency cube `[-R, R]^d ⊆ ℤ^d`. -/
def freqCube (d R : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d => Finset.Icc (-(R : ℤ)) (R : ℤ)

theorem mem_freqCube_iff {d R : ℕ} {k : Fin d → ℤ} :
    k ∈ freqCube d R ↔ ∀ i : Fin d, |k i| ≤ (R : ℤ) := by
  simp only [freqCube, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

theorem norm_torusFreq_sq_ge_of_not_mem_freqCube {d R : ℕ} {k : Fin d → ℤ}
    (hk : k ∉ freqCube d R) :
    (2 * Real.pi * ((R + 1 : ℕ) : ℝ)) ^ 2 ≤ ‖torusFreq k‖ ^ 2 := by
  rw [mem_freqCube_iff] at hk
  push Not at hk
  obtain ⟨i, hi⟩ := hk
  have hi' : ((R + 1 : ℕ) : ℝ) ≤ |(k i : ℝ)| := by
    have hiz : ((R + 1 : ℕ) : ℤ) ≤ |k i| := by omega
    exact_mod_cast hiz
  calc (2 * Real.pi * ((R + 1 : ℕ) : ℝ)) ^ 2
      ≤ (2 * Real.pi * |(k i : ℝ)|) ^ 2 := by gcongr
    _ = (2 * Real.pi * (k i : ℝ)) ^ 2 := by rw [mul_pow, sq_abs, ← mul_pow]
    _ ≤ ‖torusFreq k‖ ^ 2 := four_pi_sq_mul_sq_le_norm_torusFreq_sq k i

/-- Explicit tail decay factor for frequency truncation at cutoff `R` between orders `s` and `t`. -/
def freqTailBound (r : ℝ) (R : ℕ) : ℝ :=
  (1 + (2 * Real.pi * ((R + 1 : ℕ) : ℝ)) ^ 2) ^ (-r / 2)

theorem freqTailBound_nonneg (r : ℝ) (R : ℕ) : 0 ≤ freqTailBound r R := by
  unfold freqTailBound
  positivity

theorem sobolevWeight_tail_le {d R : ℕ} {s t : ℝ} (hst : t ≤ s) {k : Fin d → ℤ}
    (hk : k ∉ freqCube d R) :
    sobolevWeight (t - s) k ≤ freqTailBound (s - t) R := by
  unfold sobolevWeight freqTailBound
  rw [show t - s = -(s - t) by ring]
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (by linarith [norm_torusFreq_sq_ge_of_not_mem_freqCube hk])
    (by linarith)

theorem tendsto_freqTailBound_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (freqTailBound r) atTop (nhds 0) := by
  have hbase : Tendsto (fun R : ℕ => 1 + (2 * Real.pi * ((R + 1 : ℕ) : ℝ)) ^ 2) atTop atTop := by
    have hlin : Tendsto (fun R : ℕ => 2 * Real.pi * ((R + 1 : ℕ) : ℝ)) atTop atTop :=
      Tendsto.const_mul_atTop (by positivity)
        (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    exact tendsto_atTop_add_const_left _ 1 ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hlin)
  have hcomp := (tendsto_rpow_neg_atTop (by linarith : 0 < r / 2)).comp hbase
  refine hcomp.congr fun R => ?_
  simp only [Function.comp_apply, freqTailBound, neg_div]

/-- For every `r > 0`, `sobolevWeight (-r) k → 0` along the cofinite filter on `Fin d → ℤ`. -/
theorem tendsto_sobolevWeight_neg_cofinite {d : ℕ} {r : ℝ} (hr : 0 < r) :
    Tendsto (fun k : Fin d → ℤ => sobolevWeight (-r) k) cofinite (nhds 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htail := (tendsto_freqTailBound_zero hr).eventually (gt_mem_nhds hε)
  obtain ⟨R, hR⟩ := htail.exists
  refine (freqCube d R).finite_toSet.subset ?_
  intro k hk
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt] at hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sobolevWeight_nonneg (-r) k)] at hk
  by_contra hnot
  have hle : sobolevWeight (-r) k ≤ freqTailBound r R := by
    simpa only [zero_sub, sub_zero] using sobolevWeight_tail_le (s := r) (t := 0) hr.le hnot
  linarith

/-! ## Lattice Summability of Negative Sobolev Weights -/

private theorem summable_one_dim_weight {p : ℝ} (hp : 1 < p) :
    Summable (fun n : ℤ => (1 + (2 * Real.pi * (n : ℝ)) ^ 2) ^ (-p / 2)) := by
  have hp_base : Summable (fun n : ℕ => ((n : ℝ) ^ p)⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hp
  have hp_shift : Summable (fun n : ℕ => (2 * Real.pi) ^ (-p) * (((n + 1 : ℕ) : ℝ) ^ p)⁻¹) :=
    ((summable_nat_add_iff 1).mpr hp_base).mul_left ((2 * Real.pi) ^ (-p))
  have hnat_shift : Summable (fun n : ℕ => (1 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2) ^ (-p / 2)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hp_shift
    have hn_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    have hmul_pos : (0 : ℝ) < 2 * Real.pi * ((n + 1 : ℕ) : ℝ) := mul_pos h2pi_pos hn_pos
    calc (1 + (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2) ^ (-p / 2)
        ≤ ((2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ 2) ^ (-p / 2) :=
          Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hmul_pos) (by linarith) (by linarith)
      _ = (2 * Real.pi * ((n + 1 : ℕ) : ℝ)) ^ (-p) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hmul_pos.le,
            show ((2 : ℕ) : ℝ) * (-p / 2) = -p by push_cast; ring]
      _ = (2 * Real.pi) ^ (-p) * (((n + 1 : ℕ) : ℝ) ^ p)⁻¹ := by
          rw [Real.mul_rpow h2pi_pos.le hn_pos.le, Real.rpow_neg hn_pos.le]
  have hnat : Summable (fun n : ℕ => (1 + (2 * Real.pi * (n : ℝ)) ^ 2) ^ (-p / 2)) :=
    (summable_nat_add_iff 1).mp (hnat_shift.congr fun n => by push_cast; rfl)
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hnat, hnat.congr fun n => by simp⟩

private theorem summable_prod_one_dim_weight (d : ℕ) {p : ℝ} (hp : 1 < p) :
    Summable (fun k : Fin d → ℤ => ∏ i : Fin d, (1 + (2 * Real.pi * (k i : ℝ)) ^ 2) ^ (-p / 2)) := by
  let w : ℤ → ℝ := fun n => (1 + (2 * Real.pi * (n : ℝ)) ^ 2) ^ (-p / 2)
  have hw_nn : ∀ n, 0 ≤ w n := fun n => by dsimp only [w]; positivity
  have hw_sum : Summable w := summable_one_dim_weight hp
  refine summable_of_sum_le (c := (∑' n : ℤ, w n) ^ d)
    (fun k => Finset.prod_nonneg fun i _ => hw_nn (k i)) fun S => ?_
  let T : Finset ℤ := S.biUnion fun k => Finset.univ.image k
  have hsub : S ⊆ Fintype.piFinset fun _ : Fin d => T := by
    intro k hk
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_biUnion.mpr ⟨k, hk, Finset.mem_image_of_mem k (Finset.mem_univ i)⟩
  calc ∑ k ∈ S, ∏ i : Fin d, w (k i)
      ≤ ∑ k ∈ Fintype.piFinset (fun _ : Fin d => T), ∏ i : Fin d, w (k i) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
          Finset.prod_nonneg fun i _ => hw_nn (k i)
    _ = ∑ x : Fin d → T, ∏ i : Fin d, w (x i).1 := by
        symm
        refine Finset.sum_bij (fun (x : Fin d → T) _ i => (x i).1)
          (fun x _ => Fintype.mem_piFinset.mpr fun i => (x i).2)
          (fun x _ y _ hxy => funext fun i => Subtype.ext (congr_fun hxy i))
          (fun k hk => ⟨fun i => ⟨k i, Fintype.mem_piFinset.mp hk i⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
    _ = ∏ _i : Fin d, ∑ n : T, w n.1 := (Fintype.prod_sum (fun (_ : Fin d) (n : T) => w n.1)).symm
    _ = ∏ _i : Fin d, ∑ n ∈ T, w n :=
        Finset.prod_congr rfl fun _ _ => Finset.sum_coe_sort T w
    _ = (∑ n ∈ T, w n) ^ d := by simp
    _ ≤ (∑' n : ℤ, w n) ^ d :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun n _ => hw_nn n)
          (hw_sum.sum_le_tsum T fun n _ => hw_nn n) d

/-- **Lattice Summability Theorem**: for every `d : ℕ` and `s : ℝ` with `(d : ℝ) < 2 * s`,
the series `∑' k : Fin d → ℤ, (1 + ‖2π k‖²) ^ (-s)` converges. -/
theorem summable_one_add_norm_torusFreq_sq_rpow_neg {d : ℕ} {s : ℝ} (hs : (d : ℝ) < 2 * s) :
    Summable (fun k : Fin d → ℤ => (1 + ‖torusFreq k‖ ^ 2) ^ (-s)) := by
  by_cases hd : d = 0
  · subst hd
    exact Summable.of_finite
  · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    let p : ℝ := 2 * s / (d : ℝ)
    have hp : 1 < p := by
      dsimp only [p]
      rwa [one_lt_div hd_pos]
    have hdom := summable_prod_one_dim_weight d hp
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hdom
    have hprod_le :
        ∏ i : Fin d, (1 + (2 * Real.pi * (k i : ℝ)) ^ 2) ≤ (1 + ‖torusFreq k‖ ^ 2) ^ d := by
      have hterm : ∀ i : Fin d, 1 + (2 * Real.pi * (k i : ℝ)) ^ 2 ≤ 1 + ‖torusFreq k‖ ^ 2 :=
        fun i => by linarith [four_pi_sq_mul_sq_le_norm_torusFreq_sq k i]
      have hfin : ∀ S : Finset (Fin d),
          ∏ i ∈ S, (1 + (2 * Real.pi * (k i : ℝ)) ^ 2) ≤ ∏ _i ∈ S, (1 + ‖torusFreq k‖ ^ 2) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
            rw [Finset.prod_insert ha, Finset.prod_insert ha]
            exact mul_le_mul (hterm a) ih (Finset.prod_nonneg fun _ _ => by positivity)
              (by positivity)
      exact (hfin Finset.univ).trans_eq (by simp)
    have hpow :
        ((1 + ‖torusFreq k‖ ^ 2) ^ d) ^ (-p / 2) ≤
          (∏ i : Fin d, (1 + (2 * Real.pi * (k i : ℝ)) ^ 2)) ^ (-p / 2) :=
      Real.rpow_le_rpow_of_nonpos
        (Finset.prod_pos fun i _ => by positivity) hprod_le (by linarith)
    have hlhs : ((1 + ‖torusFreq k‖ ^ 2) ^ d) ^ (-p / 2) = (1 + ‖torusFreq k‖ ^ 2) ^ (-s) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (one_add_norm_torusFreq_sq_pos k).le]
      congr 1
      dsimp only [p]
      field_simp [hd_pos.ne']
    have hrhs :
        (∏ i : Fin d, (1 + (2 * Real.pi * (k i : ℝ)) ^ 2)) ^ (-p / 2) =
          ∏ i : Fin d, (1 + (2 * Real.pi * (k i : ℝ)) ^ 2) ^ (-p / 2) :=
      (Real.finsetProd_rpow Finset.univ (fun i => 1 + (2 * Real.pi * (k i : ℝ)) ^ 2)
        (fun i _ => by positivity) (-p / 2)).symm
    rwa [hlhs, hrhs] at hpow

/-- Equivalent formulation in terms of `sobolevWeight (-s) k ^ 2`. -/
theorem summable_sobolevWeight_neg_sq {d : ℕ} {s : ℝ} (hs : (d : ℝ) < 2 * s) :
    Summable (fun k : Fin d → ℤ => sobolevWeight (-s) k ^ 2) := by
  refine (summable_one_add_norm_torusFreq_sq_rpow_neg hs).congr fun k => ?_
  exact (sobolevWeight_sq (-s) k).symm

end

end TruthMines.Core.Analysis.FluidKinetic
