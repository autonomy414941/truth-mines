module

public import TruthMines.Results.SevenTermProgressions.Digits
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Squared norms

On genuine polynomial rows the top difference after squaring is a positive
multiple of the square of the old top difference. Including the overflow
digit ensures that if all old top differences vanish, so does the one on
the original integers.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.SevenTermProgressions

private theorem lin_sq {g : Seq} (hp : Linear g) : Quadratic (fun i => (g i)^2) := by
  intro i hi
  have a := hp i (by omega)
  have b := hp (i+1) (by omega)
  norm_num [d2, Nat.add_assoc] at a b
  simp only [d3]
  rw [show g (i+3) = 3*g (i+1) - 2*g i by omega,
      show g (i+2) = 2*g (i+1) - g i by omega]
  ring

private theorem lin_top {g : Seq} (hp : Linear g) :
    d2 (fun i => (g i)^2) 0 = 2*(g 0 - g 1)^2 := by
  have a := hp 0 (by decide)
  simp only [d2] at a ⊢
  rw [show g (0+2) = 2*g (0+1) - g 0 by omega]
  ring

private theorem quad_sq {g : Seq} (hp : Quadratic g) : Quartic (fun i => (g i)^2) := by
  intro i hi
  have a := hp i (by omega)
  have b := hp (i+1) (by omega)
  have c := hp (i+2) (by omega)
  norm_num [d3, Nat.add_assoc] at a b c
  simp only [d5]
  rw [show g (i+5) = 6*g i - 15*g (i+1) + 10*g (i+2) by omega,
      show g (i+4) = 3*g i - 8*g (i+1) + 6*g (i+2) by omega,
      show g (i+3) = g i - 3*g (i+1) + 3*g (i+2) by omega]
  ring

private theorem quad_top {g : Seq} (hp : Quadratic g) :
    d4 (fun i => (g i)^2) 0 = 6*(d2 g 0)^2 := by
  have a := hp 0 (by decide)
  have b := hp 1 (by decide)
  norm_num [d3] at a b
  norm_num [d4, d2]
  rw [show g 4 = 3*g 0 - 8*g 1 + 6*g 2 by omega,
      show g 3 = g 0 - 3*g 1 + 3*g 2 by omega]
  ring

def energy (q m : ℤ) (d : ℕ) (x : ℤ) : ℤ :=
  ∑ j ∈ range (d+1), (digit q j (m*x))^2

variable {q m : ℤ} {d : ℕ} {A B : Finset ℤ}

theorem energy_bound (hq : 0 < q) (m : ℤ) (d : ℕ) (x : ℤ) :
    energy q m d x ∈ Ico 0 (((d : ℤ)+1)*q^2) := by
  rw [mem_Ico, energy]
  refine ⟨sum_nonneg fun j _ => sq_nonneg _, ?_⟩
  have h := sum_lt_sum_of_nonempty (s := range (d+1)) ⟨0, by simp⟩
    (f := fun j => (digit q j (m*x))^2) (g := fun _ => q^2)
    (fun j _ => by
      obtain ⟨a,b⟩ := digit_bound hq j (m*x)
      nlinarith)
  simpa using h

private theorem lin_sum {g : ℕ → Seq} (h : ∀ j < d+1, Linear (g j)) (t : ℤ) :
    Quadratic (fun i => (∑ j ∈ range (d+1), (g j i)^2) - t) ∧
    d2 (fun i => (∑ j ∈ range (d+1), (g j i)^2) - t) 0 =
      ∑ j ∈ range (d+1), 2*(g j 0 - g j 1)^2 := by
  constructor
  · intro i hi
    have H := sum_eq_zero (s := range (d+1))
      (f := fun j => d3 (fun k => (g j k)^2) i)
      (fun j hj => lin_sq (h j (mem_range.mp hj)) i hi)
    simp only [d3, sum_add_distrib, sum_sub_distrib, sum_neg_distrib, ← mul_sum] at H ⊢
    linear_combination H
  · have H := sum_congr (s₁ := range (d+1)) rfl (fun j hj => lin_top (h j (mem_range.mp hj)))
    simp only [d2, sum_add_distrib, sum_sub_distrib, ← mul_sum] at H ⊢
    linear_combination H

private theorem quad_sum {g : ℕ → Seq} (h : ∀ j < d+1, Quadratic (g j)) (t : ℤ) :
    Quartic (fun i => (∑ j ∈ range (d+1), (g j i)^2) - t) ∧
    d4 (fun i => (∑ j ∈ range (d+1), (g j i)^2) - t) 0 =
      ∑ j ∈ range (d+1), 6*(d2 (g j) 0)^2 := by
  constructor
  · intro i hi
    have H := sum_eq_zero (s := range (d+1))
      (f := fun j => d5 (fun k => (g j k)^2) i)
      (fun j hj => quad_sq (h j (mem_range.mp hj)) i hi)
    simp only [d5, sum_add_distrib, sum_sub_distrib, sum_neg_distrib, ← mul_sum] at H ⊢
    linear_combination H
  · have H := sum_congr (s₁ := range (d+1)) rfl (fun j hj => quad_top (h j (mem_range.mp hj)))
    simp only [d4, sum_add_distrib, sum_sub_distrib, ← mul_sum] at H ⊢
    linear_combination H

theorem descend_linear (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q)
    (hA : A ⊆ Ico 0 (q^d)) (hl : Lift Linear q m d A)
    (hb : NoQuadratic B) (t : ℤ) (he : ∀ x ∈ A, energy q m d x - t ∈ B) :
    NoLinear A := by
  intro f hf hp
  let g : ℕ → Seq := fun j i => digit q j (m*f i)
  have hg : ∀ j < d+1, Linear (g j) := linear_digits hq hm hmq hA hl hf hp
  obtain ⟨hs,ht⟩ := lin_sum hg t
  have hh := hb _ (fun i hi => he (f i) (hf i hi)) hs
  have H := (sum_eq_zero_iff_of_nonneg (s := range (d+1))
    (f := fun j => 2*(g j 0 - g j 1)^2) (fun j _ => by positivity)).mp (ht.symm.trans hh)
  apply mul_left_cancel₀ hm.ne'
  rw [← expanded hq hm hmq hA (hf 0 (by decide)), ← expanded hq hm hmq hA (hf 1 (by decide)),
    ← prefix_sum hq, ← prefix_sum hq]
  apply sum_congr rfl
  intro j hj
  have h := H j hj
  have e : g j 0 = g j 1 := by nlinarith
  exact congrArg (q^j * ·) e

theorem descend_quadratic (hq : 0 < q) (hm : 0 < m) (hmq : m ≤ q)
    (hA : A ⊆ Ico 0 (q^d)) (hl : Lift Quadratic q m d A)
    (hb : NoQuartic B) (t : ℤ) (he : ∀ x ∈ A, energy q m d x - t ∈ B) :
    NoQuadratic A := by
  intro f hf hp
  let g : ℕ → Seq := fun j i => digit q j (m*f i)
  have hg : ∀ j < d+1, Quadratic (g j) := quadratic_digits hq hm hmq hA hl hf hp
  obtain ⟨hs,ht⟩ := quad_sum hg t
  have hh := hb _ (fun i hi => he (f i) (hf i hi)) hs
  have H := (sum_eq_zero_iff_of_nonneg (s := range (d+1))
    (f := fun j => 6*(d2 (g j) 0)^2) (fun j _ => by positivity)).mp (ht.symm.trans hh)
  have eq : ∑ j ∈ range (d+1), q^j * d2 (g j) 0 = 0 := by
    apply sum_eq_zero
    intro j hj
    have e : d2 (g j) 0 = 0 := by nlinarith [H j hj]
    rw [e, mul_zero]
  simp only [d2, g, mul_add, mul_sub, mul_left_comm (q^_) (2 : ℤ), sum_add_distrib,
    sum_sub_distrib, ← mul_sum, prefix_sum hq, expanded hq hm hmq hA (hf 0 (by decide)),
    expanded hq hm hmq hA (hf (0+1) (by decide)),
    expanded hq hm hmq hA (hf (0+2) (by decide))] at eq
  apply mul_left_cancel₀ hm.ne'
  unfold d2
  linear_combination eq

end TruthMines.Results.SevenTermProgressions
