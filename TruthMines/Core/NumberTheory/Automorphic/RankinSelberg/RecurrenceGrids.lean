/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.RankinSelberg.RecurrenceProducts

/-!
# Separating finitely many recurrence directions

A function on a finite-dimensional nonnegative integer grid satisfying
one recurrence per coordinate is a finite sum of products of the
one-dimensional basis solutions. The finite rectangle consists of its
actual initial data.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.RankinSelberg

open Finset

variable {k I : Type*} [Field k] [Fintype I] [DecidableEq I]

private theorem recurrence_grid_ext (E : I → LinearRecurrence k) (f g : (I → ℕ) → k)
    (hf : ∀ i a, (E i).IsSolution (fun n => f (Function.update a i n)))
    (hg : ∀ i a, (E i).IsSolution (fun n => g (Function.update a i n)))
    (hbox : ∀ a, (∀ i, a i < (E i).order) → f a = g a) : f = g := by
  have h (N : ℕ) : ∀ a : I → ℕ, (∑ i, a i) = N → f a = g a := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro a ha
      by_cases hb : ∀ i, a i < (E i).order
      · exact hbox a hb
      obtain ⟨i, hi⟩ := not_forall.mp hb
      let n := a i - (E i).order
      have hn : n + (E i).order = a i := Nat.sub_add_cancel (Nat.le_of_not_gt hi)
      have hfa := hf i a n
      have hga := hg i a n
      change f (Function.update a i (n + (E i).order)) =
        ∑ j : Fin (E i).order, (E i).coeffs j * f (Function.update a i (n + j.val)) at hfa
      change g (Function.update a i (n + (E i).order)) =
        ∑ j : Fin (E i).order, (E i).coeffs j * g (Function.update a i (n + j.val)) at hga
      rw [hn, Function.update_eq_self] at hfa hga
      rw [hfa, hga]
      refine sum_congr rfl fun j _ => ?_
      let b := Function.update a i (n + j.val)
      have hb₁ : b i < a i := by
        rw [show b i = n + j.val from Function.update_self i _ _]
        exact (Nat.add_lt_add_left j.isLt n).trans_eq hn
      have hbe : (∑ l ∈ univ.erase i, b l) = ∑ l ∈ univ.erase i, a l :=
        sum_congr rfl fun l hl => Function.update_of_ne (ne_of_mem_erase hl) _ _
      have hlt : (∑ l, b l) < N := by
        rw [← ha, ← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ _ (mem_univ i), hbe]
        exact Nat.add_lt_add_left hb₁ _
      change (E i).coeffs j * f b = (E i).coeffs j * g b
      rw [ih _ hlt b rfl]
  exact funext fun a => h _ a rfl

private theorem recurrence_basis_at_initial (E : LinearRecurrence k) (b c : Fin E.order) :
    (E.basis b).val c.val = if b = c then 1 else 0 := by
  rw [← E.repr_basis_apply, Module.Basis.repr_self]
  simp [Finsupp.single_apply]

/-- Simultaneous coordinate recurrences yield a separated expansion in
the genuine Mathlib recurrence bases. -/
theorem eq_sum_recurrence_grid (E : I → LinearRecurrence k) (f : (I → ℕ) → k)
    (hf : ∀ i a, (E i).IsSolution (fun n => f (Function.update a i n))) (a : I → ℕ) :
    f a = ∑ b : (i : I) → Fin (E i).order,
      f (fun i => (b i).val) * ∏ i, ((E i).basis (b i)).val (a i) := by
  classical
  let g : (I → ℕ) → k := fun a => ∑ b : (i : I) → Fin (E i).order,
    f (fun i => (b i).val) * ∏ i, ((E i).basis (b i)).val (a i)
  have hg (i : I) (a : I → ℕ) : (E i).IsSolution (fun n => g (Function.update a i n)) := by
    change (fun n => g (Function.update a i n)) ∈ (E i).solSpace
    have he : (fun n => g (Function.update a i n)) =
        ∑ b : (j : I) → Fin (E j).order,
          (fun n => f (fun i => (b i).val) *
            ∏ j, ((E j).basis (b j)).val (Function.update a i n j)) := by
      ext n
      simp only [g, Finset.sum_apply]
    rw [he]
    refine Submodule.sum_mem _ fun b _ => ?_
    let c := f (fun j => (b j).val) * ∏ j ∈ univ.erase i, ((E j).basis (b j)).val (a j)
    have hc : (fun n => f (fun j => (b j).val) *
          ∏ j, ((E j).basis (b j)).val (Function.update a i n j)) =
        c • ((E i).basis (b i)).val := by
      ext n
      rw [← prod_erase_mul _ _ (mem_univ i), Function.update_self, ← mul_assoc]
      have heq : (∏ j ∈ univ.erase i,
            ((E j).basis (b j)).val (Function.update a i n j)) =
          ∏ j ∈ univ.erase i, ((E j).basis (b j)).val (a j) :=
        prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
      rw [heq]
      rfl
    rw [hc]
    exact (E i).solSpace.smul_mem c ((E i).basis (b i)).property
  have hbox (x : I → ℕ) (hx : ∀ i, x i < (E i).order) : f x = g x := by
    let y : (i : I) → Fin (E i).order := fun i => ⟨x i, hx i⟩
    change f x = ∑ b : (i : I) → Fin (E i).order,
      f (fun i => (b i).val) * ∏ i, ((E i).basis (b i)).val (y i).val
    rw [sum_eq_single y]
    · change f x = f x * ∏ i, ((E i).basis (y i)).val (y i).val
      have he (i : I) : ((E i).basis (y i)).val (y i).val = 1 := by
        rw [recurrence_basis_at_initial, ite_eq_left rfl]
      simp [he]
    · intro b _ hb
      obtain ⟨i, hi⟩ : ∃ i, b i ≠ y i := Function.ne_iff.mp hb
      have hzero : ((E i).basis (b i)).val (y i).val = 0 := by
        rw [recurrence_basis_at_initial, ite_eq_right hi]
      rw [prod_eq_zero (mem_univ i) hzero, mul_zero]
    · simp
  exact congrFun (recurrence_grid_ext E f g hf hg hbox) a

end TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
