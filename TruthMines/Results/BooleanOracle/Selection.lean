-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Endpoint
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# The selection polynomial of a set function

The polynomial averages a real-valued test over independent Bernoulli choices.
Only the union of the selectors relevant to a summand contributes to its degree.
-/

@[expose] public section

namespace TruthMines.Results.BooleanOracle

open Finset Polynomial
open scoped BigOperators
noncomputable section

variable {ι : Type*}

/-- Expectation under independent selection with the same bias at each place. -/
def bias (s : Finset ι) (f : Finset ι → ℝ) : ℝ[X] :=
  ∑ t ∈ s.powerset, C (f t) * X ^ t.card * (1-X) ^ (s.card - t.card)

@[simp] lemma bias_empty (f : Finset ι → ℝ) : bias ∅ f = C (f ∅) := by
  simp [bias]

lemma bias_add (s : Finset ι) (f g : Finset ι → ℝ) :
    bias s (fun t ↦ f t + g t) = bias s f + bias s g := by
  simp only [bias, map_add, add_mul, sum_add_distrib]

lemma bias_const_mul (s : Finset ι) (f : Finset ι → ℝ) (a : ℝ) :
    bias s (fun t ↦ a * f t) = C a * bias s f := by
  simp only [bias, map_mul, mul_sum, mul_assoc]

lemma bias_sum {α : Type*} (s : Finset ι) (u : Finset α) (f : α → Finset ι → ℝ) :
    bias s (fun t ↦ ∑ a ∈ u, f a t) = ∑ a ∈ u, bias s (f a) := by
  simp only [bias, map_sum, sum_mul]
  rw [sum_comm]

lemma eval_bias (s : Finset ι) (f : Finset ι → ℝ) (x : ℝ) :
    eval x (bias s f) = ∑ t ∈ s.powerset, f t * x ^ t.card * (1-x) ^ (s.card - t.card) := by
  simp only [bias, eval_finsetSum, eval_mul, eval_pow, eval_C, eval_X, eval_sub, eval_one]

section Decidable
variable [DecidableEq ι]

lemma bias_insert (s : Finset ι) (f : Finset ι → ℝ) {i : ι} (hi : i ∉ s) :
    bias (insert i s) f = (1-X) * bias s f + X * bias s (fun t ↦ f (insert i t)) := by
  unfold bias
  rw [sum_powerset_insert hi, mul_sum, mul_sum, card_insert_of_notMem hi]
  congr 1
  · refine sum_congr rfl fun t ht ↦ ?_
    have hle := card_le_card (mem_powerset.mp ht)
    rw [show s.card + 1 - t.card = s.card - t.card + 1 by omega, pow_succ]
    ring
  · refine sum_congr rfl fun t ht ↦ ?_
    have hni : i ∉ t := fun h ↦ hi (mem_powerset.mp ht h)
    rw [card_insert_of_notMem hni, Nat.add_sub_add_right, pow_succ]
    ring

@[simp] lemma coeff_zero_bias (s : Finset ι) (f : Finset ι → ℝ) :
    (bias s f).coeff 0 = f ∅ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [bias_insert s f hi, sub_mul, one_mul, coeff_add, coeff_sub,
      coeff_X_mul_zero, coeff_X_mul_zero, ih]
    ring

lemma coeff_one_bias (s : Finset ι) (f : Finset ι → ℝ) :
    (bias s f).coeff 1 = ∑ i ∈ s, (f {i} - f ∅) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [bias_insert s f hi, sub_mul, one_mul, coeff_add, coeff_sub,
      coeff_X_mul _ 0, coeff_X_mul _ 0, coeff_zero_bias, coeff_zero_bias, ih, sum_insert hi]
    simp only [insert_empty_eq]
    ring

lemma bias_natDegree (s : Finset ι) (f : Finset ι → ℝ) :
    (bias s f).natDegree ≤ s.card := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i s hi ih =>
    have h : (1 - X : ℝ[X]).natDegree ≤ 1 := by
      exact (natDegree_sub_le _ _).trans (by simp)
    rw [bias_insert s f hi, card_insert_of_notMem hi, Nat.add_comm]
    exact natDegree_add_le_of_degree_le
      (natDegree_mul_le_of_le h (ih _))
      (natDegree_mul_le_of_le (by simp) (ih _))

lemma bias_restrict (s t : Finset ι) (f : Finset ι → ℝ)
    (h : ∀ a b : Finset ι, (∀ i ∈ t, i ∈ a ↔ i ∈ b) → f a = f b) :
    bias s f = bias (s ∩ t) f := by
  induction s using Finset.induction_on generalizing f with
  | empty => simp
  | @insert i s hi ih =>
    rw [bias_insert s f hi]
    by_cases hit : i ∈ t
    · have hst : i ∉ s ∩ t := fun h' ↦ hi (mem_inter.mp h').1
      have hk : (insert i s) ∩ t = insert i (s ∩ t) := by
        ext a
        simp only [mem_inter, mem_insert]
        grind
      rw [hk, bias_insert (s ∩ t) f hst, ih f h, ih (fun u ↦ f (insert i u)) (by
        intro a b hab
        apply h
        intro j hj
        simp only [mem_insert, hab j hj])]
    · have hk : (insert i s) ∩ t = s ∩ t := by
        ext a
        simp only [mem_inter, mem_insert]
        grind
      have hf : (fun u ↦ f (insert i u)) = f := by
        funext a
        apply h
        intro j hj
        simp only [mem_insert]
        grind
      rw [hf, hk, ih f h]
      ring

lemma bias_support (s t : Finset ι) (f : Finset ι → ℝ)
    (h : ∀ a b : Finset ι, (∀ i ∈ t, i ∈ a ↔ i ∈ b) → f a = f b) :
    (bias s f).natDegree ≤ t.card := by
  rw [bias_restrict s t f h]
  exact (bias_natDegree _ _).trans (card_le_card inter_subset_right)

@[simp] lemma bias_const (s : Finset ι) (c : ℝ) : bias s (fun _ ↦ c) = C c := by
  rw [bias_restrict s ∅ _ (by simp), inter_empty, bias_empty]

end Decidable

lemma bias_mono (s : Finset ι) {f g : Finset ι → ℝ} {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1)
    (h : ∀ u ∈ s.powerset, f u ≤ g u) :
    eval t (bias s f) ≤ eval t (bias s g) := by
  rw [eval_bias, eval_bias]
  have ht0 := sub_nonneg.mpr ht'
  refine sum_le_sum fun u hu ↦ ?_
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h u hu)
    (by positivity)) (by positivity)

section Average
variable {α : Type*} [Fintype α]

lemma eval_bias_expect (s : Finset ι) (f : α → Finset ι → ℝ) (t : ℝ) :
    eval t (bias s fun u ↦ 𝔼 a, f a u) = 𝔼 a, eval t (bias s (f a)) := by
  simp only [eval_bias, expect_sum_comm, expect_mul]

lemma bias_expect_natDegree (s : Finset ι) (f : α → Finset ι → ℝ) {m : ℕ}
    (h : ∀ a, (bias s (f a)).natDegree ≤ m) :
    (bias s fun u ↦ 𝔼 a, f a u).natDegree ≤ m := by
  simp only [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  rw [bias_const_mul, bias_sum]
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C, zero_add]
  exact natDegree_sum_le_of_forall_le _ _ (fun a _ ↦ h a)

end Average
end
end TruthMines.Results.BooleanOracle
