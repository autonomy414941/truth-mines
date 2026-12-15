import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! # Two incidence identities and a packing bound -/

open Finset
open scoped Classical
noncomputable section
namespace CubicSurfaces

variable {α β : Type}

lemma first_moment (s : Finset α) (t : Finset β) (r : α → β → Prop) [∀ x y, Decidable (r x y)] :
    ∑ y ∈ t, #{x ∈ s | r x y} = ∑ x ∈ s, #{y ∈ t | r x y} := by
  simpa only [sum_boole, Nat.cast_id] using
    sum_comm (s := t) (t := s) (f := fun y x => if r x y then (1:ℕ) else 0)

lemma second_moment (s : Finset α) (t : Finset β) (r : α → β → Prop) [∀ x y, Decidable (r x y)] :
    ∑ y ∈ t, (#{x ∈ s | r x y})^2 =
      ∑ x ∈ s, ∑ z ∈ s, #{y ∈ t | r x y ∧ r z y} := by
  calc
    _ = ∑ y ∈ t, ∑ x ∈ s, ∑ z ∈ s, if r x y ∧ r z y then (1 : ℕ) else 0 := by
      refine sum_congr rfl fun y _ => ?_
      have h (x z : α) : (if r x y ∧ r z y then (1 : ℕ) else 0) =
          (if r x y then 1 else 0) * (if r z y then 1 else 0) := by
        split_ifs <;> simp_all
      simp only [h, ← mul_sum, ← sum_mul, sum_boole, Nat.cast_id, sq]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun x _ => ?_
      rw [sum_comm]
      simp only [sum_boole, Nat.cast_id]

lemma diagonal_sum (s : Finset α) (w : α → α → ℕ) (g : α → ℕ) {c : ℕ}
    (h : ∀ x ∈ s, w x x ≤ g x)
    (h' : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → w x y ≤ c) :
    ∑ x ∈ s, ∑ y ∈ s, w x y ≤ ∑ x ∈ s, g x + (#s)^2 * c := by
  have he : (#s)^2 * c = ∑ _ ∈ s, ∑ _ ∈ s, c := by simp [sq,mul_assoc]
  rw [he, ← sum_add_distrib]
  apply sum_le_sum
  intro x hx
  calc
    _ ≤ ∑ y ∈ s, ((if x = y then g x else 0) + c) := by
      apply sum_le_sum
      intro y hy
      by_cases e : x = y
      · subst y
        simpa using (h x hx).trans (Nat.le_add_right (g x) c)
      simpa [e] using h' x hx y hy e
    _ = _ := by simp [sum_add_distrib, hx]

lemma cauchy_nat (s : Finset α) (w : α → ℕ) :
    (∑ x ∈ s, w x)^2 ≤ #s * ∑ x ∈ s, (w x)^2 := by
  simpa using sum_mul_sq_le_sq_mul_sq s (fun _ => 1) w

private lemma packing_aux {a n t b l : ℕ}
    (h : a^2 ≤ n * (a + t^2*b)) (ht : n*t ≤ a*l)
    (hn : 0 < n) (hb : 2*l^2*b ≤ n) : a ≤ 2*n := by
  have h1 : 2*n*(t^2*b) ≤ a^2 := by
    apply le_of_mul_le_mul_left _ hn
    calc
      _ = 2*(n*t)^2*b := by ring
      _ ≤ 2*(a*l)^2*b := by gcongr
      _ = a^2*(2*l^2*b) := by ring
      _ ≤ a^2*n := Nat.mul_le_mul_left _ hb
      _ = n*a^2 := mul_comm _ _
  by_contra! h2
  have hu := Nat.mul_lt_mul_of_pos_left h2 (by omega : 0 < a)
  nlinarith only [h1,h,hu]

lemma packing [DecidableEq α] (s : Finset α) (t : Finset (Finset α)) {b l : ℕ}
    (hn : 0 < #s) (hb : 2*l^2*b ≤ #s)
    (hs : ∀ u ∈ t, u ⊆ s)
    (hl : ∀ u ∈ t, #s ≤ #u * l)
    (h : ∀ u ∈ t, ∀ v ∈ t, u ≠ v → #(u ∩ v) ≤ b) :
    ∑ u ∈ t, #u ≤ 2*#s := by
  have hf (u v : Finset α) (hu : u ∈ t) :
      s.filter (fun x => x ∈ u ∧ x ∈ v) = u ∩ v := by
    ext x
    simp only [mem_inter, mem_filter]
    exact and_iff_right_of_imp fun e => hs u hu e.1
  have he := first_moment t s (fun u x => x ∈ u)
  have he' : (∑ x ∈ s, #{u ∈ t | x ∈ u}) = ∑ u ∈ t, #u := by
    rw [he]
    refine sum_congr rfl fun u hu => ?_
    rw [filter_mem_eq_inter, inter_eq_right.mpr (hs u hu)]
  apply packing_aux (l := l) (t := #t) (b := b) _ _ hn hb
  · rw [← he']
    refine (cauchy_nat _ _).trans (Nat.mul_le_mul_left _ ?_)
    rw [second_moment t s (fun u x => x ∈ u), he']
    apply diagonal_sum
    · intro u hu
      rw [hf u u hu, inter_self]
    · intro u hu v hv e
      rw [hf u v hu]
      exact h u hu v hv e
  · rw [sum_mul]
    simpa [mul_comm] using sum_le_sum hl

end CubicSurfaces
