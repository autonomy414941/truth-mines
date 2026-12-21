module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Tactic.LinearCombination

/-!
# Finite probability masses on an arbitrary type
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiniteSums

open Finset Function Real
open scoped Classical

/-- The support is exact. The ambient type need not be finite. -/
structure Law (A : Type) where
  s : Finset A
  p : A → ℝ
  nn : ∀ x, 0 ≤ p x
  mem : ∀ x, x ∈ s ↔ 0 < p x
  total : ∑ x ∈ s, p x = 1

variable {A B : Type}

namespace Law

variable (q : Law A)

theorem pos {x} (hx : x ∈ q.s) : 0 < q.p x := (q.mem x).mp hx

theorem outside {x} (hx : x ∉ q.s) : q.p x = 0 :=
  le_antisymm (not_lt.mp (mt (q.mem _).mpr hx)) (q.nn _)

theorem nonempty : q.s.Nonempty := by
  by_contra! h
  have := q.total
  simp [h] at this

theorem le_one (x : A) : q.p x ≤ 1 := by
  by_cases hx : x ∈ q.s
  · exact (single_le_sum (f := q.p) (fun i _ ↦ q.nn i) hx).trans_eq q.total
  · simp [q.outside hx]

theorem maximum : ∃ t ∈ q.s, ∀ x, q.p x ≤ q.p t := by
  obtain ⟨t,ht,hm⟩ := exists_max_image q.s q.p q.nonempty
  refine ⟨t,ht,fun x ↦ ?_⟩
  by_cases hx : x ∈ q.s
  · exact hm x hx
  · rw [q.outside hx]; exact q.nn _

def E (g : A → ℝ) : ℝ := ∑ x ∈ q.s, q.p x * g x

@[simp] theorem const (c : ℝ) : q.E (fun _ ↦ c) = c := by
  rw [E, ← sum_mul, q.total, one_mul]

theorem add (g h : A → ℝ) :
    q.E (fun x ↦ g x + h x) = q.E g + q.E h := by
  simp only [E, mul_add, sum_add_distrib]

theorem sub (g h : A → ℝ) :
    q.E (fun x ↦ g x - h x) = q.E g - q.E h := by
  simp only [E, mul_sub, sum_sub_distrib]

theorem mul (c : ℝ) (g : A → ℝ) :
    q.E (fun x ↦ c * g x) = c * q.E g := by
  simp only [E, mul_sum]
  exact sum_congr rfl fun _ _ ↦ mul_left_comm ..

theorem split (g h : A → ℝ) :
    q.E (fun x ↦ (g x + h x) / 2) = (q.E g + q.E h) / 2 := by
  simp only [E, div_eq_mul_inv, ← mul_assoc, mul_add, ← sum_mul, sum_add_distrib]

theorem commute (r : Law B) (g : A → B → ℝ) :
    q.E (fun x ↦ r.E (g x)) = r.E (fun y ↦ q.E (fun x ↦ g x y)) := by
  simp only [E, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ mul_left_comm ..

theorem mono {g h : A → ℝ} (hg : ∀ x ∈ q.s, g x ≤ h x) : q.E g ≤ q.E h :=
  sum_le_sum fun x hx ↦ mul_le_mul_of_nonneg_left (hg x hx) (q.nn x)

theorem strict {g h : A → ℝ} (hg : ∀ x ∈ q.s, g x < h x) : q.E g < q.E h :=
  sum_lt_sum_of_nonempty q.nonempty fun x hx ↦
    mul_lt_mul_of_pos_left (hg x hx) (q.pos hx)

theorem bound {g : A → ℝ} {a : ℝ} (hg : ∀ x ∈ q.s, g x ≤ a) : q.E g ≤ a :=
  (q.mono (h := fun _ ↦ a) hg).trans_eq (q.const _)

theorem congr {g h : A → ℝ} (hg : ∀ x ∈ q.s, g x = h x) : q.E g = q.E h :=
  sum_congr rfl fun x hx ↦ by rw [hg x hx]

theorem test (x : A) (c : ℝ) :
    q.E (fun y ↦ if y = x then c else 0) = q.p x * c := by
  by_cases h : x ∈ q.s
  · simp [E, mul_ite, h]
  · simp [E, mul_ite, h, q.outside h]

@[ext] theorem ext {q r : Law A} (h : ∀ f, q.E f = r.E f) : q = r := by
  have he : q.p = r.p := by
    funext x
    simpa only [test, mul_one] using h (fun y ↦ if y = x then 1 else 0)
  have hs : q.s = r.s := by ext x; rw [q.mem, r.mem, he]
  cases q; cases r; congr

end Law

end TruthMines.FiniteSums
