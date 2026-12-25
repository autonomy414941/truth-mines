module

public import TruthMines.Results.IsingGap.Coefficients
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Weighted absolute Fourier mass and the diagonal part of the generator. -/

@[expose] public noncomputable section

open scoped Classical
open scoped symmDiff
open Finset
namespace TruthMines.Results.IsingGap

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Weight (V : Type*) := Finset V → ℝ

def mass (W : Weight V) (f : Obs V) := ∑ S, |coeff f S| * W S

def orderPart (f : Obs V) := ∑ i, part i f

def tailMass (W : Weight V) (f : Obs V) := ∑ i, mass W (part i f)

theorem coeff_order (f : Obs V) (S : Finset V) :
    coeff (orderPart f) S = S.card * coeff f S := by
  simp only [orderPart, coeff_sum, coeff_part]
  rw [← sum_filter]
  simp

theorem tailMass_eq (W : Weight V) (f : Obs V) :
    tailMass W f = ∑ S, (S.card : ℝ) * |coeff f S| * W S := by
  unfold tailMass mass
  rw [sum_comm]
  apply sum_congr rfl
  intro S _
  simp only [coeff_part, apply_ite abs, abs_zero, ite_mul, zero_mul]
  rw [← sum_filter]
  simp [mul_assoc]

theorem mass_order (W : Weight V) (f : Obs V) {r : ℝ} (hr : 0 ≤ r) :
    mass W (orderPart f + r • f) = tailMass W f + r * mass W f := by
  rw [tailMass_eq, mass, mass, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro S _
  rw [coeff_add, coeff_order, coeff_scale, ← add_mul, abs_mul, abs_of_nonneg (by positivity)]
  ring

theorem mass_scale (W : Weight V) (r : ℝ) (f : Obs V) :
    mass W (r • f) = |r| * mass W f := by
  simp only [mass, coeff_scale, abs_mul, mul_assoc, mul_sum]

theorem mass_refl (W : Weight V) (i : V) (f : Obs V) :
    mass W (refl i f) = mass W f := by
  apply sum_congr rfl
  intro S _
  rw [coeff_refl]
  split <;> simp

variable {W : Weight V} (hW : ∀ S, 0 ≤ W S)
include hW

theorem mass_nonneg (f : Obs V) : 0 ≤ mass W f :=
  sum_nonneg fun S _ => mul_nonneg (abs_nonneg _) (hW S)

theorem mass_add (f g : Obs V) : mass W (f + g) ≤ mass W f + mass W g := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro S _
  rw [coeff_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (hW S)

theorem mass_sub (f g : Obs V) : mass W (f - g) ≤ mass W f + mass W g := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro S _
  rw [coeff_sub, ← add_mul]
  exact mul_le_mul_of_nonneg_right (abs_sub _ _) (hW S)

theorem mass_sum {ι : Type*} (s : Finset ι) (f : ι → Obs V) :
    mass W (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mass W (f i) := by
  unfold mass
  rw [sum_comm]
  apply sum_le_sum
  intro S _
  rw [coeff_sum, ← sum_mul]
  exact mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (hW S)

theorem mass_avg (i : V) (f : Obs V) : mass W (avg i f) ≤ mass W f := by
  apply sum_le_sum
  intro S _
  rw [coeff_avg]
  split
  · rw [abs_zero, zero_mul]
    exact mul_nonneg (abs_nonneg _) (hW S)
  · exact le_rfl

theorem mass_tail (f : Obs V) :
    mass W (f - coeff f ∅ • (1 : Obs V)) ≤ tailMass W f := by
  rw [tailMass_eq]
  apply sum_le_sum
  intro S _
  rw [coeff_sub, coeff_scale, coeff_one]
  by_cases h : S = ∅
  · simp [h]
  rw [ite_eq_right h, mul_zero, sub_zero]
  have hs : (1 : ℝ) ≤ S.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h)
  exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg _) hs) (hW S)

theorem mass_le_coeff_tail (h0 : W ∅ = 1) (f : Obs V) :
    mass W f ≤ |coeff f ∅| + tailMass W f := by
  have he : mass W (1 : Obs V) = 1 := by
    simp [mass, coeff_one, apply_ite abs, ite_mul, h0]
  have hh := mass_add hW (f - coeff f ∅ • (1 : Obs V)) (coeff f ∅ • (1 : Obs V))
  rw [sub_add_cancel, mass_scale, he] at hh
  linarith [mass_tail hW f]

end TruthMines.Results.IsingGap
