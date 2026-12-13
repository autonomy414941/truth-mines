module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Weighted inverse squares on the projective circle

Angles are taken modulo π. A pole of mass `w i` contributes the **square** of
the mass to the inverse-square potential. The auxiliary cotangent sum uses
the masses themselves. All assertions evaluating the potential at individual
directions exclude poles explicitly.
-/

@[expose] public section

open Finset Real

noncomputable section

namespace TruthMines.CirclePolarization

variable {ι : Type*} [Fintype ι]

def mass (w : ι → ℝ) : ℝ := ∑ i, w i

def Separated (a : ι → ℝ) : Prop := ∀ i j, i ≠ j → sin (a i - a j) ≠ 0

def Regular (a : ι → ℝ) (x : ℝ) : Prop := ∀ j, sin (x - a j) ≠ 0

def potential (w a : ι → ℝ) (x : ℝ) : ℝ := ∑ i, w i ^ 2 / sin (x - a i) ^ 2

def phase (w a : ι → ℝ) (x : ℝ) : ℝ := -(∑ i, w i * cot (x - a i))

def slope (w a : ι → ℝ) (x : ℝ) : ℝ := ∑ i, w i / sin (x - a i) ^ 2

/-- The diagonal term is zero by the totalized convention for cotangent. -/
def force (w a : ι → ℝ) (i : ι) : ℝ := ∑ j, w j * cot (a i - a j)

def Balanced (w a : ι → ℝ) : Prop := ∀ i, force w a i = 0

def imbalance (w a : ι → ℝ) : ℝ := ∑ i, w i * force w a i ^ 2

variable {a w : ι → ℝ} {x : ℝ}

theorem mass_pos [Nonempty ι] (hw : ∀ i, 0 < w i) : 0 < mass w :=
  sum_pos (fun i _ => hw i) univ_nonempty

theorem slope_pos [Nonempty ι] (hw : ∀ i, 0 < w i) (hx : Regular a x) :
    0 < slope w a x :=
  sum_pos (fun i _ => div_pos (hw i) (sq_pos_of_ne_zero (hx i))) univ_nonempty

theorem potential_pos [Nonempty ι] (hw : ∀ i, 0 < w i) (hx : Regular a x) :
    0 < potential w a x :=
  sum_pos (fun i _ => div_pos (sq_pos_of_pos (hw i)) (sq_pos_of_ne_zero (hx i))) univ_nonempty

theorem imbalance_zero_iff (hw : ∀ i, 0 < w i) : imbalance w a = 0 ↔ Balanced w a := by
  unfold imbalance Balanced
  rw [sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))]
  simp [mul_eq_zero, fun i => (hw i).ne']

lemma cot_swap (x y : ℝ) : cot (y - x) = -cot (x - y) := by
  rw [← neg_sub x y, cot_eq_cos_div_sin, cos_neg, sin_neg, div_neg, cot_eq_cos_div_sin]

lemma cot_product {x y : ℝ} (hx : sin x ≠ 0) (hy : sin y ≠ 0) (h : sin (y - x) ≠ 0) :
    1 + cot x * cot y = cot (y - x) * (cot x - cot y) := by
  simp only [cot_eq_cos_div_sin]
  field_simp
  rw [sin_sub, cos_sub]
  ring

lemma one_add_cot_sq (hx : sin x ≠ 0) : 1 + cot x ^ 2 = 1 / sin x ^ 2 := by
  rw [cot_eq_cos_div_sin]
  field_simp
  nlinarith [sin_sq_add_cos_sq x]

theorem sum_force (w a : ι → ℝ) : ∑ i, w i * force w a i = 0 := by
  unfold force
  simp only [mul_sum]
  have h : ∑ i, ∑ j, w i * (w j * cot (a i - a j)) =
      -(∑ i, ∑ j, w i * (w j * cot (a i - a j))) := by
    conv => lhs; rw [sum_comm]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [cot_swap (a j) (a i)]
    ring
  linarith

/-- Collapse all mixed terms of the square to a single cotangent sum. -/
theorem potential_residual (w : ι → ℝ) (ha : Separated a) (hx : Regular a x) :
    potential w a x - (mass w ^ 2 + phase w a x ^ 2) =
      -2 * ∑ i, w i * force w a i * cot (x - a i) := by
  classical
  let c (i : ι) := cot (x - a i)
  let b (i j : ι) := w i * (w j * cot (a i - a j)) * c i
  have pair (i j : ι) :
      w i * w j + w i * c i * (w j * c j) =
      (if i = j then w i ^ 2 / sin (x - a i) ^ 2 else 0) + b i j + b j i := by
    split_ifs with h
    · subst j
      simp only [b, c, sub_self, cot_eq_cos_div_sin 0, sin_zero, div_zero, mul_zero,
        zero_mul, add_zero]
      linear_combination w i ^ 2 * one_add_cot_sq (hx i)
    · have hcot := cot_product (hx i) (hx j) (by
        rw [show x - a j - (x - a i) = a i - a j by ring]
        exact ha i j h)
      rw [show x - a j - (x - a i) = a i - a j by ring] at hcot
      unfold b c
      rw [cot_swap (a i) (a j)]
      linear_combination w i * w j * hcot
  have hsum : mass w ^ 2 + phase w a x ^ 2 =
      potential w a x + (∑ i, ∑ j, b i j) + ∑ j, ∑ i, b i j := by
    unfold mass phase potential
    rw [neg_sq, sq, sq]
    simp only [sum_mul, mul_sum, ← sum_add_distrib, show ∀ i, cot (x - a i) = c i from
      fun _ => rfl]
    simp only [pair, sum_add_distrib, Fintype.sum_ite_eq']
    exact add_right_comm _ _ _
  rw [sum_comm (f := fun j i => b i j)] at hsum
  rw [hsum]
  have hb : (∑ i, w i * force w a i * cot (x - a i)) = ∑ i, ∑ j, b i j := by
    simp only [force, mul_sum, sum_mul, b, c]
  rw [hb]
  ring

end TruthMines.CirclePolarization
