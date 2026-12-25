module

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
public import TruthMines.Results.TridiscGrowth.Lattice

/-!
# A contractive quadratic form

Charge a new coefficient once on the input side. On the output side a
one-unit drop of the denominator pays for adding it to an arbitrary sum.
Reflection matches the two charges exactly.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.TridiscGrowth

variable {m : ℕ}

def input (m : ℕ) (f : Coeff) (v : Point) : ℝ := weight m v * ‖f v‖ ^ 2
def output (m : ℕ) (f : Coeff) (r : Point) : ℝ := ‖hankel m f r‖ ^ 2 / weight m r

def energy (m : ℕ) (f : Coeff) : ℝ :=
  (∑ v ∈ box m, input m f v) + ∑ r ∈ box m, output m f r

lemma input_nonneg (m : ℕ) (f : Coeff) (v : Point) : 0 ≤ input m f v :=
  mul_nonneg (weight_pos m v).le (sq_nonneg _)

lemma output_nonneg (m : ℕ) (f : Coeff) (r : Point) : 0 ≤ output m f r :=
  div_nonneg (sq_nonneg _) (weight_pos m r).le

lemma input_sum (m : ℕ) (a : Axis) (f : Coeff) :
    ∑ v ∈ box m, input m (move (step a) f) v ≤
      ∑ v ∈ box m, weight m (v + step a) * ‖f v‖ ^ 2 := by
  let s := (box m).image (· + step a)
  let F := input m (move (step a) f)
  have he : ∑ v ∈ box m ∪ s, F v = ∑ v ∈ s, F v := by
    symm
    refine sum_subset subset_union_right fun v hv hvs => ?_
    have hmem := (mem_union.mp hv).resolve_right hvs
    have hn : ¬step a ≤ v := by
      intro h
      apply hvs
      refine mem_image.mpr ⟨v - step a, ?_, tsub_add_cancel_of_le h⟩
      exact in_box.mpr fun b => (Nat.sub_le _ _).trans (in_box.mp hmem b)
    simp [F, input, move_apply, hn]
  have hl : ∑ v ∈ box m, F v ≤ ∑ v ∈ box m ∪ s, F v :=
    sum_le_sum_of_subset_of_nonneg subset_union_left (fun _ _ _ => input_nonneg _ _ _)
  rw [he, sum_image (by exact fun _ _ _ _ h => add_right_cancel h)] at hl
  simpa only [F, input, move_add] using hl

lemma output_sum (m : ℕ) (a : Axis) (f : Coeff) :
    ∑ r ∈ box m, output m f (r + step a) ≤ ∑ r ∈ box m, output m f r := by
  let s := (box m).image (· + step a)
  have he : ∑ v ∈ box m, output m f v = ∑ v ∈ box m ∪ s, output m f v := by
    refine sum_subset subset_union_left fun r _ hr => ?_
    simp [output, hankel_out hr]
  have hl : ∑ r ∈ s, output m f r ≤ ∑ r ∈ box m ∪ s, output m f r :=
    sum_le_sum_of_subset_of_nonneg subset_union_right (fun _ _ _ => output_nonneg _ _ _)
  rw [← he, sum_image (by exact fun _ _ _ _ h => add_right_cancel h)] at hl
  exact hl

/-- Adding one summand under a reciprocal weight. -/
lemma add_payment {u w : ℝ} (hu : 0 < u) (hw : u + 1 ≤ w) (x y : ℂ) :
    ‖x + y‖ ^ 2 / w ≤ ‖x‖ ^ 2 / u + ‖y‖ ^ 2 := by
  calc
    _ ≤ (‖x‖ + ‖y‖) ^ 2 / (u + 1) :=
      div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2)
        (by positivity) hw
    _ ≤ _ := by
      field_simp
      nlinarith only [sq_nonneg (‖x‖ - u * ‖y‖)]

def charge (a : Axis) (f : Coeff) (v : Point) (j : Leaf m) : ℝ :=
  if Cross a j v then ‖f v‖ ^ 2 else 0

def receipt (a : Axis) (f : Coeff) (r : Point) (j : Leaf m) : ℝ :=
  if Cross a j r then ‖f (mirror a j r)‖ ^ 2 else 0

lemma pay_input (m : ℕ) (a : Axis) (f : Coeff) (v : Point) :
    weight m (v + step a) * ‖f v‖ ^ 2 + ∑ j : Leaf m, charge a f v j ≤
      input m f v := by
  unfold input charge
  by_cases h : ∃ j : Leaf m, Cross a j v
  · obtain ⟨j, hj⟩ := h
    rw [sum_eq_single_of_mem j (mem_univ _) (fun i _ hi =>
       ite_eq_right (fun g : Cross a i v => hi (g.unique hj))), ite_eq_left hj]
    simpa only [add_mul, one_mul] using
      mul_le_mul_of_nonneg_right hj.weight_drop (sq_nonneg ‖f v‖)
  · push Not at h
    simp only [h, ite_false, sum_const_zero, add_zero]
    exact mul_le_mul_of_nonneg_right (weight_anti m (le_step v a)) (sq_nonneg _)

lemma pay_output (m : ℕ) (a : Axis) (f : Coeff) (r : Point) :
    output m (move (step a) f) r ≤ output m f (r + step a) +
      ∑ j : Leaf m, receipt a f r j := by
  unfold output receipt
  rw [hankel_move]
  by_cases h : ∃ j : Leaf m, Cross a j r
  · obtain ⟨j, hj⟩ := h
    have hn (i : Leaf m) (_ : i ∈ Finset.univ) (hi : i ≠ j) : ¬ Cross a i r :=
      fun g => hi (g.unique hj)
    rw [sum_eq_single_of_mem j (mem_univ _) (fun i h hi => ite_eq_right (hn i h hi)),
      sum_eq_single_of_mem j (mem_univ _) (fun i h hi => ite_eq_right (hn i h hi)),
      ite_eq_left hj, ite_eq_left hj]
    exact add_payment (weight_pos _ _) hj.weight_drop _ _
  · push Not at h
    simp only [h, ite_false, sum_const_zero, add_zero]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (weight_pos _ _) (weight_anti m (le_step r a))

lemma balanced (m : ℕ) (a : Axis) (f : Coeff) :
    ∑ r ∈ box m, ∑ j : Leaf m, receipt a f r j =
      ∑ v ∈ box m, ∑ j : Leaf m, charge a f v j := by
  rw [sum_comm, sum_comm (s := box m)]
  refine sum_congr rfl fun j _ => ?_
  unfold receipt charge
  rw [← sum_filter, ← sum_filter]
  have hm (r : Point) (hr : r ∈ (box m).filter (Cross a j)) :
      mirror a j r ∈ (box m).filter (Cross a j) := by
    have hh := (mem_filter.mp hr).2.mirror_cross
    exact mem_filter.mpr ⟨hh.mem_box, hh⟩
  have inv (r : Point) (hr : r ∈ (box m).filter (Cross a j)) :
      mirror a j (mirror a j r) = r := (mem_filter.mp hr).2.mirror_twice
  exact sum_nbij' (mirror a j) (mirror a j) hm hm inv inv (fun _ _ => rfl)

theorem energy_move (m : ℕ) (a : Axis) (f : Coeff) :
    energy m (move (step a) f) ≤ energy m f := by
  have hi := sum_le_sum (s := box m) (fun v _ => pay_input m a f v)
  have ho := sum_le_sum (s := box m) (fun r _ => pay_output m a f r)
  rw [sum_add_distrib] at hi
  rw [sum_add_distrib, balanced] at ho
  unfold energy
  linarith only [input_sum m a f, output_sum m a f, hi, ho]

end TruthMines.Results.TridiscGrowth
