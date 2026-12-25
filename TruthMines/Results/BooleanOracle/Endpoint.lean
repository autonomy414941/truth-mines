-- SPDX-License-Identifier: MIT
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Inductions

/-!
# An endpoint bound using evaluations on a rational grid

To bound the derivative of a resampling polynomial it suffices to control its
values at the squares of 0/m, ..., m/m. The basis estimate uses cancellation
of two shifted products. No bound on the polynomial between the nodes is needed.
-/

@[expose] public section

namespace TruthMines.Results.BooleanOracle

open Finset Polynomial
noncomputable section

def grid (m j : ℕ) : ℝ := (j : ℝ)^2 / (m : ℝ)^2

@[simp] lemma grid_zero (m : ℕ) : grid m 0 = 0 := by simp [grid]

lemma grid_mem {m j : ℕ} (hj : j ≤ m) : 0 ≤ grid m j ∧ grid m j ≤ 1 := by
  unfold grid
  refine ⟨by positivity, ?_⟩
  by_cases hm : m = 0
  · simp [hm]
  exact (div_le_one (by positivity)).mpr (by gcongr)

private lemma grid_inj {m : ℕ} (hm : 0 < m) : Function.Injective (grid m) := by
  intro a b h
  have hs : (a : ℝ)^2 = (b : ℝ)^2 :=
    (div_left_inj' (by positivity : (m : ℝ)^2 ≠ 0)).mp h
  have : (a : ℝ) = b := by
    apply le_antisymm <;> nlinarith [Nat.cast_nonneg (α := ℝ) a, Nat.cast_nonneg (α := ℝ) b]
  exact_mod_cast this

private lemma lower_prod (j : ℕ) :
    (∏ k ∈ Icc 1 (j-1), (k : ℝ) / |(j : ℝ) - k|) = 1 := by
  have aux : (∏ k ∈ Icc 1 (j-1), |(j : ℝ) - k|) =
      ∏ k ∈ Icc 1 (j-1), (k : ℝ) := by
    refine prod_bij (fun k _ ↦ j - k) ?_ ?_ ?_ ?_
    · simp only [mem_Icc]
      omega
    · simp only [mem_Icc]
      omega
    · intro k hk
      simp only [mem_Icc] at *
      exact ⟨j-k, by omega, by omega⟩
    · intro k hk
      obtain ⟨_, h⟩ := mem_Icc.mp hk
      have hkj : k ≤ j := by omega
      rw [Nat.cast_sub hkj, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hkj))]
  rw [prod_div_distrib, aux]
  apply div_self
  exact prod_ne_zero_iff.mpr fun k hk ↦ Nat.cast_ne_zero.mpr (by
    have := (mem_Icc.mp hk).1
    omega)

private lemma upper_prod (j m : ℕ) :
    (∏ k ∈ Icc (j+1) m, (k : ℝ) / |(j : ℝ) - k|) =
      ∏ k ∈ Icc 1 (m-j), ((j : ℝ) + k) / k := by
  refine prod_bij (fun k _ ↦ k-j) ?_ ?_ ?_ ?_
  · simp only [mem_Icc]
    omega
  · simp only [mem_Icc]
    omega
  · intro k hk
    simp only [mem_Icc] at *
    exact ⟨k+j, by omega, by omega⟩
  · intro k hk
    have hjk : j ≤ k := by have := (mem_Icc.mp hk).1; omega
    rw [Nat.cast_sub hjk, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hjk))]
    ring_nf

private lemma shifted_prod (j m : ℕ) (hj : j ∈ Icc 1 m) :
    (∏ k ∈ (Icc 1 m).erase j, (k : ℝ) / ((j : ℝ) + k)) =
      2 * ∏ k ∈ Icc 1 m, (k : ℝ) / ((j : ℝ) + k) := by
  have hj0 : (0 : ℝ) < j := by exact_mod_cast (mem_Icc.mp hj).1
  rw [← mul_prod_erase _ (fun k : ℕ ↦ (k : ℝ) / ((j : ℝ) + k)) hj, ← mul_assoc]
  have : 2 * ((j : ℝ) / (j + j : ℝ)) = 1 := by field_simp; ring
  rw [this, one_mul]

private lemma left_prod (j m : ℕ) (hj : j ∈ Icc 1 m) :
    (∏ k ∈ (Icc 1 m).erase j, (k : ℝ) / |(j : ℝ) - k|) =
      ∏ k ∈ Icc 1 (m-j), ((j : ℝ) + k) / k := by
  have hjm := mem_Icc.mp hj
  have he : (Icc 1 m).erase j = Icc 1 (j-1) ∪ Icc (j+1) m := by
    ext x
    simp only [mem_erase, mem_Icc, mem_union]
    omega
  have hd : Disjoint (Icc 1 (j-1)) (Icc (j+1) m) := by
    rw [disjoint_left]
    intro k hk hk'
    simp only [mem_Icc] at *
    omega
  rw [he, prod_union hd, lower_prod, one_mul, upper_prod]

private lemma basis_factor (m j k : ℕ) (hm : 0 < m) :
    |eval (0 : ℝ) (Lagrange.basisDivisor (grid m j) (grid m k))| =
        (k : ℝ) / |(j : ℝ) - k| * ((k : ℝ) / ((j : ℝ) + k)) := by
  simp only [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, zero_sub,
    abs_mul, abs_neg, abs_inv, grid, abs_div, abs_pow, Nat.abs_cast]
  rw [← sub_div, abs_div, sq_sub_sq, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ) + k)]
  by_cases h : (j : ℝ) = k
  · simp [h]
  have hsub : |(j : ℝ) - k| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr h)
  have hadd : (j : ℝ) + k ≠ 0 := by
    have ha : 0 ≤ (j : ℝ) := by positivity
    have hb : 0 ≤ (k : ℝ) := by positivity
    grind
  rw [abs_pow, Nat.abs_cast]
  field_simp

private lemma basis_bound {m j : ℕ} (hm : 0 < m) (hj : j ∈ Icc 1 m) :
    |eval (0 : ℝ) (Lagrange.basis (Icc 1 m) (grid m) j)| ≤ 2 := by
  rw [Lagrange.basis, eval_prod, abs_prod]
  simp_rw [fun k ↦ basis_factor m j k hm]
  rw [prod_mul_distrib, left_prod j m hj, shifted_prod j m hj]
  let r (k : ℕ) : ℝ := (j + (k : ℝ)) / k
  have hsub : Icc 1 (m-j) ⊆ Icc 1 m := by
    intro i hi
    simp only [mem_Icc] at *
    omega
  have pos : ∀ i ∈ Icc 1 m, 0 < (i : ℝ) := fun i hi ↦ by exact_mod_cast (mem_Icc.mp hi).1
  have hle : (∏ k ∈ Icc 1 (m-j), r k) ≤ (∏ k ∈ Icc 1 m, r k) := by
    apply prod_le_prod_of_subset_of_one_le₀ hsub
    · intro k hk
      unfold r
      positivity
    · intro k hk _
      unfold r
      exact (one_le_div (pos k hk)).mpr (by simp)
  have hr : 0 < ∏ k ∈ Icc 1 m, r k := by
    apply prod_pos
    intro k hk
    have := pos k hk
    unfold r
    positivity
  have hinv : (∏ k ∈ Icc 1 m, (k : ℝ) / ((j : ℝ) + k)) = (∏ k ∈ Icc 1 m, r k)⁻¹ := by
    simp [r]
  rw [hinv]
  change (∏ k ∈ Icc 1 (m-j), r k) * (2 * (∏ k ∈ Icc 1 m, r k)⁻¹) ≤ 2
  rw [← mul_assoc, ← div_eq_mul_inv, div_le_iff₀ hr]
  linarith

private lemma div_bound {m j : ℕ} {p : ℝ[X]} (hm : 0 < m) (hj : j ∈ Icc 1 m)
    (hval : ∀ i ≤ m, -1 ≤ p.eval (grid m i) ∧ p.eval (grid m i) ≤ 2) :
    |p.divX.eval (grid m j)| ≤ 3 * (m : ℝ)^2 := by
  have hm' : (0 : ℝ) < m := by positivity
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.mp hj).1
  have hj0 : (0 : ℝ) < j := by linarith
  have hg : 0 < grid m j := by unfold grid; positivity
  have h0 := hval 0 (Nat.zero_le m)
  rw [grid_zero] at h0
  have h1 := hval j (mem_Icc.mp hj).2
  have he := congrArg (eval (grid m j)) p.divX_mul_X_add
  simp only [eval_add, eval_mul, eval_X, eval_C, coeff_zero_eq_eval_zero] at he
  apply le_of_mul_le_mul_right _ hg
  calc
    |p.divX.eval (grid m j)| * grid m j = |p.eval (grid m j) - p.eval 0| := by
      have hs : p.eval (grid m j) - p.eval 0 = p.divX.eval (grid m j) * grid m j := by linarith
      rw [hs, abs_mul, abs_of_pos hg]
    _ ≤ 3 := by rw [abs_le]; constructor <;> linarith
    _ ≤ 3 * (m : ℝ)^2 * grid m j := by
      unfold grid
      field_simp
      nlinarith

/-- A grid bound for the linear coefficient, i.e. the derivative at zero. -/
theorem endpoint_bound {m : ℕ} {p : ℝ[X]} (hm : 0 < m) (hdeg : p.natDegree ≤ m)
    (hval : ∀ i ≤ m, -1 ≤ p.eval (grid m i) ∧ p.eval (grid m i) ≤ 2) :
    |p.coeff 1| ≤ 6 * (m : ℝ)^3 := by
  by_cases hp : p = 0
  · subst p
    simp
  have hd : p.divX.degree < ↑(Icc 1 m).card := by
    rw [Nat.card_Icc, Nat.add_sub_cancel]
    exact lt_of_lt_of_le (degree_divX_lt hp)
      (degree_le_natDegree.trans (by exact_mod_cast hdeg))
  have he := congrArg (eval (0 : ℝ)) (Lagrange.eq_interpolate (grid_inj hm).injOn hd)
  rw [← coeff_zero_eq_eval_zero, coeff_divX, Lagrange.interpolate_apply, eval_finsetSum] at he
  simp only [zero_add, eval_mul, eval_C] at he
  rw [he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h := sum_le_card_nsmul (Icc 1 m)
    (fun j ↦ |p.divX.eval (grid m j) * eval (0 : ℝ) (Lagrange.basis (Icc 1 m) (grid m) j)|)
    (3 * (m : ℝ)^2 * 2) (by
      intro j hj
      rw [abs_mul]
      exact mul_le_mul (div_bound hm hj hval) (basis_bound hm hj) (abs_nonneg _) (by positivity))
  refine h.trans ?_
  rw [Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  exact le_of_eq (by ring)

end
end TruthMines.Results.BooleanOracle
