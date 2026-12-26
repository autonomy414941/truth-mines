module

public import TruthMines.Results.CrossPolytopePacking.Cuts
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Two orthogonal directions carrying a large share of the squared norm

For a statistic `h`, take the direction `∑ j, h j • cut j`. Cauchy–Schwarz
lower bounds the energy captured by this direction in terms of just its
length and the second moment of `h`. The linear and quadratic statistics
give orthogonal directions and explicit finite-size corrections.
-/

@[expose] public noncomputable section

open Finset Real
open scoped Classical

namespace TruthMines.Results.CrossPolytopePacking

variable {ι : Type} [Fintype ι] {d : ℕ}

def unit (e : ι → ℝ) (i : ι) : ℝ := e i / √(inner e e)

lemma unit_norm {e : ι → ℝ} (he : 0 < inner e e) : inner (unit e) (unit e) = 1 := by
  rw [inner]
  simp only [unit, div_mul_div_comm, Real.mul_self_sqrt he.le, ← sum_div]
  exact div_self he.ne'

lemma unit_cross {e f : ι → ℝ} (h : inner e f = 0) : inner (unit e) (unit f) = 0 := by
  simp only [inner, unit, div_mul_div_comm, ← sum_div]
  unfold inner at h
  rw [h, zero_div]

def direction (h : Fin d → ℝ) (l : Fin d) : ℝ := ∑ j, h j * cut j l

def proj (e : Fin d → ℝ) (j : Fin d) : ℝ := inner (cut j) (unit e)

private lemma projection_mass (h : Fin d → ℝ) (e : Fin d → ℝ) (he : e = direction h)
    (hp : 0 < inner e e) {a : ℝ} (ha : (∑ j, (h j)^2) * a < inner e e) :
    a < ∑ j, (proj e j)^2 := by
  have h₀ : ∑ j, h j * proj e j = √(inner e e) := by
    calc
      _ = inner (direction h) (unit e) := by
        simp only [proj, inner, direction, mul_sum, sum_mul, mul_assoc]
        rw [sum_comm]
      _ = _ := by
        rw [← he]
        simp only [unit, inner, ← mul_div_assoc, ← sum_div, Real.div_sqrt]
  have h₁ := sum_mul_sq_le_sq_mul_sq univ h (proj e)
  rw [h₀, sq_sqrt hp.le] at h₁
  exact lt_of_mul_lt_mul_left (ha.trans_le h₁) (sum_nonneg (fun _ _ => sq_nonneg _))

def firstDir (l : Fin d) : ℝ := √(weightCut l) * area d l.val

def secondDir (l : Fin d) : ℝ := firstDir l * (2/3) * (d - 2*(l.val : ℝ))

private lemma direction_entry (h : ℝ → ℝ) (hh : ∑ j ∈ range d, h j = 0) (l : Fin d) :
    direction (fun j => h j.val) l = √(weightCut l) * ∑ j ∈ range l.val, h j := by
  have he (j : Fin d) : h j.val * cut j l =
      √(weightCut l) * (h j.val * mark j l - h j.val * (l.val / (d : ℝ))) := by
    unfold cut
    ring
  simp only [direction, he, ← mul_sum, sum_sub_distrib, ← sum_mul]
  rw [sum_mark l (fun j => h j), Fin.sum_univ_eq_sum_range (fun j => h j), hh]
  ring

lemma firstDir_eq (d : ℕ) : (firstDir (d := d)) = direction (fun j => linear d j.val) := by
  funext l
  rw [direction_entry (linear d) (by simp [sum_linear, area]), sum_linear]
  rfl

lemma secondDir_eq (d : ℕ) : (secondDir (d := d)) = direction (fun j => quadratic d j.val) := by
  funext l
  rw [direction_entry (quadratic d) (by simp [sum_quadratic, area]), sum_quadratic]
  unfold secondDir firstDir
  ring

private lemma firstDir_entry (l : Fin d) :
    firstDir l * firstDir l = d * (shape d l.val * area d l.val) := by
  rw [← sq, firstDir, mul_pow, sq_sqrt (weightCut_nonneg _)]
  rcases Nat.eq_zero_or_pos l.val with h | h
  · simp [h, area]
  · have := area_pos h
    unfold weightCut
    field_simp

lemma orthogonal (d : ℕ) : inner (firstDir (d := d)) secondDir = 0 := by
  calc
    _ = d * (2/3) * ∑ l : Fin d, shape d l.val * area d l.val * (d - 2*(l.val : ℝ)) := by
      rw [inner, mul_sum]
      refine sum_congr rfl fun l _ => ?_
      unfold secondDir
      rw [← mul_assoc, ← mul_assoc, firstDir_entry]
      ring
    _ = _ := by rw [shape_odd, mul_zero]

variable [NeZero d]

private lemma firstDir_norm (d : ℕ) [NeZero d] :
    inner (firstDir (d := d)) firstDir =
      (d : ℝ) * (((d : ℝ)^2-1)*(257*(d : ℝ)^2+42)/(1500*d)) := by
  simp only [inner, firstDir_entry, ← mul_sum, shape_even]

private lemma secondDir_norm (d : ℕ) [NeZero d] :
    inner (secondDir (d := d)) secondDir =
      d * (4/9) * (((d : ℝ)^2-1)*((d : ℝ)^2-4)*(49*(d : ℝ)^2+30)/(1500*d)) := by
  rw [← shape_even_sq d, inner, mul_sum]
  refine sum_congr rfl fun l _ => ?_
  unfold secondDir
  rw [← sq, mul_pow, mul_pow, sq (firstDir l), firstDir_entry]
  ring

variable (hd : (3 : ℝ) ≤ d)
include hd

lemma firstDir_pos : 0 < inner (firstDir (d := d)) firstDir := by
  have ha : 0 < (d : ℝ)^2 - 1 := by nlinarith
  have h : (0 : ℝ) < d := by linarith
  rw [firstDir_norm]
  positivity

lemma secondDir_pos : 0 < inner (secondDir (d := d)) secondDir := by
  have ha : 0 < (d : ℝ)^2 - 1 := by nlinarith
  have hb : 0 < (d : ℝ)^2 - 4 := by nlinarith
  have h : (0 : ℝ) < d := by linarith
  rw [secondDir_norm]
  positivity

lemma first_mass :
    d * (0.514 : ℝ) < ∑ j : Fin d, (proj firstDir j)^2 := by
  refine projection_mass _ _ (firstDir_eq d) (firstDir_pos hd) ?_
  rw [sum_linear_sq, firstDir_norm]
  have h : (0 : ℝ) < d := by linarith
  field_simp
  nlinarith

lemma second_mass :
    d * (49/300 : ℝ) < ∑ j : Fin d, (proj secondDir j)^2 := by
  refine projection_mass _ _ (secondDir_eq d) (secondDir_pos hd) ?_
  rw [sum_quadratic_sq, secondDir_norm]
  have h : (0 : ℝ) < d := by linarith
  have ha : 0 < (d : ℝ)^2 - 1 := by nlinarith
  have hb : 0 < (d : ℝ)^2 - 4 := by nlinarith
  field_simp
  nlinarith [mul_pos ha hb]

end TruthMines.Results.CrossPolytopePacking
