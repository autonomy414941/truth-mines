module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Discrete moments of the two projections

The cut weights have a quadratic modulation. All moments needed for
the norms, orthogonality and entropy are finite polynomial sums.
-/

@[expose] public noncomputable section

open Finset Real

namespace TruthMines.Results.CrossPolytopePacking

def area (D x : ℝ) : ℝ := x * (D - x)
def linear (D x : ℝ) : ℝ := D - 1 - 2*x
def quadratic (D x : ℝ) : ℝ := (linear D x)^2 - (D^2-1)/3
def tilt (D x : ℝ) : ℝ := 0.84 * area D x / D^2 - 0.14
def shape (D x : ℝ) : ℝ := 1 + tilt D x

private lemma telescope (n : ℕ) (f F : ℝ → ℝ)
    (h : ∀ t, f t = F (t+1) - F t) :
    ∑ i ∈ range n, f i = F n - F 0 := by
  simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, ← h] using
    sum_range_sub (fun j => F j) n

private lemma grid (d : ℕ) (f F : ℝ → ℝ) (h : ∀ t, f t = F (t+1) - F t) :
    ∑ j : Fin d, f j.val = F d - F 0 :=
  (Fin.sum_univ_eq_sum_range (fun j => f j) d).trans (telescope d f F h)

lemma sum_linear (D : ℝ) (n : ℕ) : ∑ j ∈ range n, linear D j = area D n := by
  rw [telescope n (linear D) (area D) (by intro t; unfold area linear; ring)]
  simp [area]

lemma sum_quadratic (D : ℝ) (n : ℕ) :
    ∑ j ∈ range n, quadratic D j = 2/3 * area D n * (D - 2*n) := by
  rw [telescope n (quadratic D) (fun t => 2/3 * area D t * (D - 2*t))
    (by intro t; unfold area quadratic linear; ring)]
  simp [area]

variable (d : ℕ)

lemma sum_linear_sq :
    ∑ j : Fin d, (linear d j.val)^2 = d * ((d : ℝ)^2-1)/3 := by
  let D : ℝ := d
  rw [grid d (fun x => (linear D x)^2)
    (fun t => t * (3*D^2 - 6*D*t + 4*t^2 - 1)/3)
    (by intro; unfold linear; ring)]
  dsimp [D]
  ring

lemma sum_quadratic_sq :
    ∑ j : Fin d, (quadratic d j.val)^2 = 4/45 * d * ((d : ℝ)^2-1) * ((d : ℝ)^2-4) := by
  let D : ℝ := d
  rw [grid d (fun x => (quadratic D x)^2)
    (fun t => 4*t*(5*D^4-30*D^3*t+80*D^2*t^2-15*D^2-90*D*t^3+30*D*t+36*t^4-20*t^2+4)/45)
    (by intro; unfold quadratic linear; ring)]
  dsimp [D]
  ring

private lemma sum_area :
    ∑ j : Fin d, area d j.val = d * ((d : ℝ)^2-1)/6 := by
  rw [grid d (area d) (fun t => t*(t-1)*(3*d-2*t+1)/6) (by intro; unfold area; ring)]
  ring

private lemma sum_area_sq :
    ∑ j : Fin d, (area d j.val)^2 = d * ((d : ℝ)^4-1)/30 := by
  let D : ℝ := d
  rw [grid d (fun x => (area D x)^2)
    (fun t => t*(t-1)*(10*D^2*t-5*D^2-15*D*t^2+15*D*t+6*t^3-9*t^2+t+1)/30)
    (by intro; unfold area; ring)]
  dsimp [D]
  ring

private lemma sum_area_cube :
    ∑ j : Fin d, (area d j.val)^3 =
      d * ((d : ℝ)^2-1) * (3*(d : ℝ)^4 + 3*(d : ℝ)^2 + 10)/420 := by
  let D : ℝ := d
  rw [grid d (fun x => (area D x)^3)
    (fun t => t*(1-t)*(-105*D^3*t^2+105*D^3*t+252*D^2*t^3-378*D^2*t^2+42*D^2*t+42*D^2-
      210*D*t^4+420*D*t^3-105*D*t^2-105*D*t+60*t^5-150*t^4+60*t^3+60*t^2-10*t-10)/420)
    (by intro; unfold area; ring)]
  dsimp [D]
  ring

lemma shape_odd :
    ∑ j : Fin d, shape d j.val * area d j.val * (d - 2*(j.val : ℝ)) = 0 := by
  let D : ℝ := d
  let a := 0.84 / D^2
  have he (x : ℝ) : shape D x = 0.86 + a * area D x := by unfold shape tilt a; ring
  rw [grid d (fun x => shape D x * area D x * (D - 2*x))
    (fun t => t*(t-D)*(t-1)*(t-D-1)*(0.86/2 - a*(-2*D*t+D+2*t^2-2*t-1)/6))
    (by intro x; rw [he]; unfold area; ring)]
  simp [D]

variable [NeZero d]

lemma sum_tilt : ∑ j : Fin d, tilt d j.val = -0.14 / d := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  simp only [tilt, sum_sub_distrib, div_eq_mul_inv, ← sum_mul, ← mul_sum, sum_area, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma sum_tilt_sq :
    ∑ j : Fin d, (tilt d j.val)^2 =
      0.00392 * ((d : ℝ)^4 + 10 * (d : ℝ)^2 - 6) / (d : ℝ)^3 := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have he (x : ℝ) : (tilt d x)^2 = ((0.84/(d : ℝ)^2)^2 * (area d x)^2 -
      (0.28 * 0.84/(d : ℝ)^2) * area d x) + 0.14^2 := by unfold tilt; ring
  simp only [he, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_area_sq, sum_area,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

lemma shape_even :
    ∑ j : Fin d, shape d j.val * area d j.val =
      ((d : ℝ)^2-1)*(257*(d : ℝ)^2+42)/(1500*d) := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have he (x : ℝ) : shape d x * area d x = 0.86 * area d x +
      0.84/(d : ℝ)^2 * (area d x)^2 := by unfold shape tilt; ring
  simp only [he, sum_add_distrib, ← mul_sum, sum_area_sq, sum_area]
  field_simp
  ring

lemma shape_even_sq :
    ∑ j : Fin d, shape d j.val * area d j.val * (d - 2*(j.val : ℝ))^2 =
      ((d : ℝ)^2-1)*((d : ℝ)^2-4)*(49*(d : ℝ)^2+30)/(1500*d) := by
  have hd : (d : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  have he (x : ℝ) : shape d x * area d x * (d - 2*x)^2 =
      0.86 * (d : ℝ)^2 * area d x - 2.6 * (area d x)^2 -
      3.36/(d : ℝ)^2 * (area d x)^3 := by
    unfold shape tilt area
    field_simp
    ring
  simp only [he, sum_sub_distrib, ← mul_sum, sum_area_sq, sum_area_cube, sum_area]
  field_simp
  ring

end TruthMines.Results.CrossPolytopePacking
