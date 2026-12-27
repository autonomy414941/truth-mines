module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! Spectral replacement for the rational Boolean counting algorithm.
The local vectors are written in the actual coordinate basis (without
square roots), so the exceptional measurements have integral coefficients. -/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Core.Complexity.SubexponentialSAT

open scoped BigOperators
open Finset

section Local

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- The sign of the two-coordinate swap on the mode indexed by an ordered pair. -/
def modeSign (a : α × α) : ℚ := if a.1 ≤ a.2 then 1 else -1

/-- The dual normalization of a local mode. -/
def modeWeight (a : α × α) : ℚ := if a.1 = a.2 then 1 else 1 / 2

/-- An unnormalized integral mode: the two orders of a distinct pair index
the symmetric and antisymmetric vectors respectively. -/
def mode (a x : α × α) : ℚ :=
  if x = a then 1 else if x = a.swap then modeSign a else 0

omit [Fintype α] in
lemma modeSign_sq (a : α × α) : modeSign a * modeSign a = 1 := by
  unfold modeSign
  split <;> norm_num

omit [Fintype α] [LinearOrder α] in
private lemma swap_eq_iff (a : α × α) : a.swap = a ↔ a.1 = a.2 := by
  rcases a with ⟨a, b⟩
  simp [Prod.ext_iff, eq_comm]

omit [Fintype α] in
private lemma modeSign_swap (a : α × α) (h : a.swap ≠ a) :
    modeSign a.swap = -modeSign a := by
  have hn := mt (swap_eq_iff a).2 h
  rcases lt_or_gt_of_ne hn with hlt | hgt
  · simp [modeSign, le_of_lt hlt, not_le_of_gt hlt]
  · simp [modeSign, le_of_lt hgt, not_le_of_gt hgt]

omit [Fintype α] in
lemma mode_swap (a x : α × α) :
    mode a x.swap = modeSign a * mode a x := by
  by_cases hs : a.swap = a
  · have ha := (swap_eq_iff a).1 hs
    by_cases h : x = a
    · subst x
      simp [mode, modeSign, ha, hs]
    · have hx : x.swap ≠ a := by
        intro hh
        have := congrArg Prod.swap hh
        exact h (by simpa [hs] using this)
      simp [mode, modeSign, ha, hs, h, hx]
  · by_cases h : x = a
    · subst x
      simp [mode, hs]
    · by_cases h' : x = a.swap
      · subst x
        simpa [mode, hs, Ne.symm hs] using (modeSign_sq a).symm
      · have hx : x.swap ≠ a := by
          intro hh
          exact h' (by simpa using congrArg Prod.swap hh)
        have hx' : x.swap ≠ a.swap := by
          intro hh
          exact h (by simpa using congrArg Prod.swap hh)
        simp [mode, h, h', hx, hx']

omit [Fintype α] in
lemma mode_abs_le (a x : α × α) : |mode a x| ≤ 1 := by
  unfold mode modeSign
  split <;> try norm_num
  split <;> try norm_num
  split <;> norm_num

/-- The coordinate resolution of the identity. -/
theorem sum_mode_resolution (x y : α × α) :
    ∑ a : α × α, modeWeight a * mode a x * mode a y =
      if x = y then 1 else 0 := by
  classical
  have hz (a : α × α) (h1 : a ≠ x) (h2 : a ≠ x.swap) : mode a x = 0 := by
    have h3 : x ≠ a.swap := by
      intro hh
      exact h2 (by simpa using (congrArg Prod.swap hh).symm)
    simp [mode, Ne.symm h1, h3]
  by_cases hx : x.swap = x
  · rw [Finset.sum_eq_single x]
    · have hxx := (swap_eq_iff x).1 hx
      simp [modeWeight, mode, modeSign, hxx, hx, eq_comm]
    · intro a _ ha
      simp [hz a ha (by simpa [hx] using ha)]
    · simp
  · have hnx : x ≠ x.swap := Ne.symm hx
    have hset : ({x, x.swap} : Finset (α × α)) ⊆ univ := subset_univ _
    rw [← Finset.sum_subset hset (fun a _ ha => by
      simp only [mem_insert, mem_singleton, not_or] at ha
      simp [hz a ha.1 ha.2]), Finset.sum_insert (by simpa using hnx),
      Finset.sum_singleton]
    have hxx := mt (swap_eq_iff x).2 hx
    have hww : x.2 ≠ x.1 := Ne.symm hxx
    have hsg := modeSign_swap x hx
    by_cases h : y = x
    · subst y
      simp [modeWeight, mode, hxx, hww, hnx, hsg]
      nlinarith [modeSign_sq x]
    · by_cases h' : y = x.swap
      · subst y
        simp [modeWeight, mode, hxx, hww, hx, hnx, hsg]
      · simp [modeWeight, mode, hxx, hww, hnx, h, h', Ne.symm h]

end Local

section Array

variable {α ι : Type*} [Fintype α] [LinearOrder α] [Fintype ι] [DecidableEq ι]

/-- The array of paired labels for all the interpolation nodes. -/
abbrev ArrayLabel (ι α : Type*) := ι → α × α

/-- Swap one node of the array. -/
def flipAt (i : ι) (x : ArrayLabel ι α) : ArrayLabel ι α :=
  Function.update x i (x i).swap

/-- Swap all nodes. -/
def flipAll (x : ArrayLabel ι α) : ArrayLabel ι α := fun i => (x i).swap

/-- Product mode indexed by one array of local mode labels. -/
def arrayMode (a x : ArrayLabel ι α) : ℚ := ∏ i, mode (a i) (x i)

/-- Product normalization of the dual product mode. -/
def arrayWeight (a : ArrayLabel ι α) : ℚ := ∏ i, modeWeight (a i)

/-- Eigenvalue of the operator summing all one-node swaps. -/
def swapSum (a : ArrayLabel ι α) : ℚ := ∑ i, modeSign (a i)

/-- Eigenvalue of the simultaneous swap. -/
def swapProduct (a : ArrayLabel ι α) : ℚ := ∏ i, modeSign (a i)

omit [DecidableEq ι] [Fintype α] in
lemma arrayMode_flipAll (a x : ArrayLabel ι α) :
    arrayMode a (flipAll x) = swapProduct a * arrayMode a x := by
  simp only [arrayMode, flipAll, swapProduct, mode_swap, Finset.prod_mul_distrib]

omit [Fintype α] in
lemma arrayMode_flipAt (a x : ArrayLabel ι α) (i : ι) :
    arrayMode a (flipAt i x) = modeSign (a i) * arrayMode a x := by
  classical
  unfold arrayMode
  rw [← Finset.mul_prod_erase _ _ (mem_univ i), ← Finset.mul_prod_erase _ _ (mem_univ i)]
  simp only [flipAt, Function.update_self, mode_swap]
  have he : (∏ j ∈ (univ : Finset ι).erase i, mode (a j) (Function.update x i (x i).swap j)) =
      ∏ j ∈ (univ : Finset ι).erase i, mode (a j) (x j) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [he]
  ring

/-- The rational product-mode basis resolves the identity on the entire array. -/
theorem sum_array_resolution (x y : ArrayLabel ι α) :
    ∑ a : ArrayLabel ι α, arrayWeight a * arrayMode a x * arrayMode a y =
      if x = y then 1 else 0 := by
  classical
  simp only [arrayWeight, arrayMode, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ := fun _ : ι => α × α)
    (fun i a => modeWeight a * mode a (x i) * mode a (y i))]
  simp_rw [sum_mode_resolution]
  by_cases h : x = y
  · subst y
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    exact Finset.prod_eq_zero (mem_univ i) (ite_eq_right hi)

omit [DecidableEq ι] [Fintype α] in
lemma arrayMode_abs_le (a x : ArrayLabel ι α) : |arrayMode a x| ≤ 1 := by
  unfold arrayMode
  rw [Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun i _ => abs_nonneg (mode (a i) (x i)))
    (fun i _ => mode_abs_le (a i) (x i))

/-- Kernel of the simultaneous swap followed by powers of the sum of
one-node swaps. -/
def swapKernel : ℕ → ArrayLabel ι α → ArrayLabel ι α → ℚ
  | 0, x, y => if flipAll x = y then 1 else 0
  | k + 1, x, y => ∑ i : ι, swapKernel k (flipAt i x) y

theorem swapKernel_modes (k : ℕ) (x y : ArrayLabel ι α) :
    swapKernel k x y = ∑ a : ArrayLabel ι α,
      arrayWeight a * arrayMode a x * arrayMode a y *
        (swapProduct a * swapSum a ^ k) := by
  classical
  induction k generalizing x with
  | zero =>
      rw [swapKernel, ← sum_array_resolution (flipAll x) y]
      apply Finset.sum_congr rfl
      intro a ha
      rw [arrayMode_flipAll]
      ring
  | succ k ih =>
      simp only [swapKernel, ih, arrayMode_flipAt]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a ha
      rw [swapSum, pow_succ]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

/-- Number of nodes at which the input-group label fails to match the
output-group label of the row. -/
def mismatches (x y : ArrayLabel ι α) : ℕ :=
  (univ.filter fun i => (y i).1 ≠ (x i).2).card

omit [Fintype α] in
private lemma mismatches_flipAt_le (x y : ArrayLabel ι α) (i : ι) :
    mismatches x y ≤ mismatches (flipAt i x) y + 1 := by
  classical
  unfold mismatches
  have hs : (univ.filter fun j => (y j).1 ≠ (x j).2) ⊆
      insert i (univ.filter fun j => (y j).1 ≠ (flipAt i x j).2) := by
    intro j hj
    by_cases h : j = i
    · simp [h]
    · simp only [mem_filter, mem_univ, true_and] at hj
      apply mem_insert_of_mem
      exact Finset.mem_filter.mpr ⟨mem_univ _, by
        simpa [flipAt, Function.update_of_ne h] using hj⟩
  exact (Finset.card_le_card hs).trans (Finset.card_insert_le _ _)

omit [Fintype α] in
/-- A power of the sum of individual swaps cannot destroy group matching
at more nodes than its degree. -/
theorem swapKernel_zero_of_mismatches (k : ℕ) (x y : ArrayLabel ι α)
    (h : k < mismatches x y) : swapKernel k x y = 0 := by
  induction k generalizing x with
  | zero =>
      unfold swapKernel
      by_cases he : flipAll x = y
      · subst y
        simp [mismatches, flipAll] at h
      · simp [he]
  | succ k ih =>
      rw [swapKernel]
      apply Finset.sum_eq_zero
      intro i hi
      apply ih
      have hm := mismatches_flipAt_le x y i
      omega

/-- Low-degree interpolation of the commuting swaps, in the true array
coordinate basis. -/
def replacementKernel (p : Polynomial ℚ) (x y : ArrayLabel ι α) : ℚ :=
  ∑ k ∈ range (p.natDegree + 1), p.coeff k * swapKernel k x y

omit [Fintype α] in
theorem replacementKernel_zero_of_mismatches (p : Polynomial ℚ)
    (x y : ArrayLabel ι α) (h : p.natDegree < mismatches x y) :
    replacementKernel p x y = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  rw [swapKernel_zero_of_mismatches k x y (by simp only [mem_range] at hk; omega),
    mul_zero]

theorem replacementKernel_modes (p : Polynomial ℚ) (x y : ArrayLabel ι α) :
    replacementKernel p x y = ∑ a : ArrayLabel ι α,
      arrayWeight a * arrayMode a x * arrayMode a y *
        (swapProduct a * p.eval (swapSum a)) := by
  classical
  unfold replacementKernel
  simp_rw [swapKernel_modes, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  ring

/-- All remaining directions of the identity are in the modes on which the
interpolating polynomial has the wrong swap eigenvalue. -/
theorem replacementKernel_complement (p : Polynomial ℚ) (x y : ArrayLabel ι α) :
    (if x = y then 1 else 0) - replacementKernel p x y =
      ∑ a ∈ (univ : Finset (ArrayLabel ι α)).filter
          (fun a => swapProduct a * p.eval (swapSum a) ≠ 1),
        arrayWeight a * arrayMode a x * arrayMode a y *
          (1 - swapProduct a * p.eval (swapSum a)) := by
  classical
  rw [← sum_array_resolution x y, replacementKernel_modes, ← Finset.sum_sub_distrib]
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a ha
  split
  · ring
  · rename_i hn
    have h : swapProduct a * p.eval (swapSum a) = 1 := not_not.mp hn
    rw [h]
    ring

end Array

end TruthMines.Core.Complexity.SubexponentialSAT
