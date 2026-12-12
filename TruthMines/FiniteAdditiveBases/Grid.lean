module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-! # Exact control of the finite grid in the additive basis certificates -/

@[expose] public section

open Finset Complex
open scoped Real

namespace TruthMines.FiniteAdditiveBases

noncomputable def root (M j : ℕ) : ℂ :=
  exp (((j : ℝ) * π / M : ℝ) * I)

noncomputable def uniform (j : ℕ) : ℂ :=
  if Even j then 0 else ((2 / ((j : ℝ) * π) : ℝ) : ℂ) * I

theorem norm_root (M j : ℕ) : ‖root M j‖ = 1 :=
  norm_exp_ofReal_mul_I _

theorem power_sum_bound (A : Finset ℕ) (f : ℕ → ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖∑ a ∈ A, z ^ f a‖ ≤ (A.card : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow, hz]

private theorem endpoint {M j : ℕ} (hM : 0 < M) (hj : 0 < j) :
    root M j ^ M - 1 = uniform j * ((((j : ℝ) * π : ℝ) : ℂ) * I) := by
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hn : (j : ℂ) ≠ 0 := by exact_mod_cast hj.ne'
  have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hr : root M j ^ M = (-1 : ℂ) ^ j := by
    unfold root
    rw [← exp_nat_mul, ofReal_div, ofReal_mul, ofReal_natCast, ofReal_natCast,
      show (M : ℂ) * ((j * (π : ℂ) / M) * I) = j * ((π : ℂ) * I) by field_simp,
      exp_nat_mul, exp_pi_mul_I]
  rw [hr]
  rcases Nat.even_or_odd j with he | ho
  · simp [uniform, he, he.neg_one_pow]
  · have he : ¬ Even j := Nat.not_even_iff_odd.mpr ho
    simp only [uniform, he, ite_false, ho.neg_one_pow, ofReal_div, ofReal_mul,
      ofReal_natCast, ofReal_ofNat]
    field_simp
    linear_combination -2 * I_sq

theorem grid_error {M j : ℕ} (hj : 0 < j) (hM : 0 < M)
    (hsmall : (j : ℝ) * π / M ≤ 1) :
    ‖(∑ s ∈ range M, root M j ^ s) / M - uniform j‖ ≤ (j : ℝ) * π / M := by
  let t := (j : ℝ) * π
  let z := (((t / M : ℝ) : ℂ) * I)
  let S := ∑ s ∈ range M, root M j ^ s
  have ht : 0 < t := by unfold t; positivity
  have hz : ‖z‖ = t / M := by
    unfold z
    rw [norm_mul, norm_real, Real.norm_of_nonneg (by positivity),
      norm_I, mul_one]
  have hs : ‖S‖ ≤ (M : ℝ) := by
    simpa [S] using power_sum_bound (range M) id (norm_root M j)
  have he : S * (root M j - 1) = uniform j * ((t : ℂ) * I) :=
    (geom_sum_mul (root M j) M).trans (endpoint hM hj)
  have hid : (S / M - uniform j) * ((t : ℂ) * I) =
      -(S * (exp z - 1 - z)) := by
    rw [sub_mul, ← he, show S / M * ((t : ℂ) * I) = S * z by
      unfold z
      rw [ofReal_div, ofReal_natCast]
      ring]
    change S * z - S * (exp z - 1) = _
    ring
  apply le_of_mul_le_mul_right _ ht
  change ‖S / M - uniform j‖ * t ≤ t / M * t
  calc
    _ = ‖(S / M - uniform j) * ((t : ℂ) * I)‖ := by
      rw [norm_mul, norm_mul, norm_I, mul_one, norm_real, Real.norm_of_nonneg ht.le]
    _ ≤ (M : ℝ) * (t / M) ^ 2 := by
      rw [hid, norm_neg, norm_mul]
      have h := norm_exp_sub_one_sub_id_le (x := z) (hz.trans_le hsmall)
      rw [hz] at h
      exact mul_le_mul hs h (norm_nonneg _) (by positivity)
    _ = t / M * t := by field_simp

noncomputable def angle (M s : ℕ) : ℝ := s * π / M

theorem root_power (M j s : ℕ) :
    root M j ^ s = (Real.cos (j * angle M s) : ℂ) + Real.sin (j * angle M s) * I := by
  unfold root angle
  rw [← exp_nat_mul, ofReal_cos, ofReal_sin, ← exp_mul_I]
  congr 1
  push_cast
  ring

theorem sin_nonneg {M s : ℕ} (h : s < M) : 0 ≤ Real.sin (angle M s) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast (Nat.zero_le s).trans_lt h
  have hs : (s : ℝ) ≤ M := by exact_mod_cast h.le
  unfold angle
  apply Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
  rw [div_le_iff₀ hm, mul_comm π]
  exact mul_le_mul_of_nonneg_right hs Real.pi_pos.le

theorem cos_nonneg {M s : ℕ} (h : 2 * s < M) : 0 ≤ Real.cos (angle M s) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast (Nat.zero_le _).trans_lt h
  have hs : 2 * (s : ℝ) ≤ M := by exact_mod_cast h.le
  unfold angle
  apply Real.cos_nonneg_of_mem_Icc
  constructor
  · exact (neg_nonpos.mpr (by positivity)).trans (by positivity)
  · rw [div_le_iff₀ hm]
    linarith [mul_le_mul_of_nonneg_right hs Real.pi_pos.le]

end TruthMines.FiniteAdditiveBases
