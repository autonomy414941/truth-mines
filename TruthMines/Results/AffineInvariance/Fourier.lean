module

public import TruthMines.Results.AffineInvariance.Moves
public import Mathlib.Analysis.Fourier.ZMod

/-! # Fourier mass and the symmetric difference metric

We use positive phases and unnormalized sums, so total mass is p times the
cardinality and the mass at zero is the square of the cardinality.
-/

@[expose] public section

namespace TruthMines.Results.AffineInvariance

open Finset ZMod
open scoped Classical ComplexConjugate

variable {p : ℕ} [Fact p.Prime]

noncomputable def coeff (f : ZMod p → ℂ) (r : ZMod p) :=
  ∑ x, stdAddChar (r * x) * f x

lemma parseval (f : ZMod p → ℂ) :
    ∑ r, ‖coeff f r‖ ^ 2 = (p : ℝ) * ∑ x, ‖f x‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
    ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  have h (x y : ZMod p) : ∑ r, (stdAddChar (r * x) * f x) *
      conj (stdAddChar (r * y) * f y) = if y = x then (p : ℂ) * (f x * conj (f x)) else 0 := by
    calc
      _ = ∑ r, stdAddChar (r * (x - y)) * (f x * conj (f y)) := by
        refine sum_congr rfl fun r _ => ?_
        rw [map_mul (starRingEnd ℂ), ← AddChar.map_neg_eq_conj, mul_sub, sub_eq_add_neg, AddChar.map_add_eq_mul]
        ring
      _ = _ := by
        rw [← sum_mul, AddChar.sum_mulShift _ (isPrimitive_stdAddChar p), ZMod.card]
        by_cases he : y = x
        · simp [he]
        · simp [he, sub_ne_zero.mpr (Ne.symm he)]
  simp only [coeff, map_sum, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  simp only [h, sum_ite_eq, mem_univ, ite_true]

variable (A : Finset (ZMod p))

noncomputable def ind (x : ZMod p) : ℂ := if x ∈ A then 1 else 0

noncomputable def mass (r : ZMod p) : ℝ := ‖coeff (ind A) r‖ ^ 2

lemma mass_nonneg (r : ZMod p) : 0 ≤ mass A r := sq_nonneg _

lemma mass_sum : ∑ r, mass A r = (p : ℝ) * A.card := by
  unfold mass
  rw [parseval]
  simp [ind, apply_ite]

lemma mass_zero : mass A 0 = (A.card : ℝ) ^ 2 := by
  simp [mass, coeff, ind, AddChar.map_zero_eq_one]

lemma coeff_diff (a b : ZMod p) (ha : a ≠ 0) :
    ∑ r, ‖coeff (ind A) (a * r) - stdAddChar (b * r) * coeff (ind A) r‖ ^ 2 =
      (p : ℝ) * changes A a (-b) := by
  let f := fun x => ind A x - ind A (a * x - b)
  have he (r : ZMod p) : coeff (ind A) (a * r) - stdAddChar (b * r) * coeff (ind A) r =
      coeff f (a * r) := by
    unfold coeff f
    simp only [mul_sub, sum_sub_distrib]
    congr 1
    rw [mul_sum, ← Equiv.sum_comp (affine a (-b) ha)
      (fun x => stdAddChar (b * r) * (stdAddChar (r * x) * ind A x))]
    refine sum_congr rfl fun x _ => ?_
    rw [affine_apply, ← mul_assoc, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg]
    congr 2
    ring
  simp only [he]
  erw [Equiv.sum_comp (Equiv.mulLeft₀ a ha) (fun r => ‖coeff f r‖ ^ 2),
    parseval, changes_sum]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ A <;> by_cases hy : a * x + -b ∈ A <;>
    simp [f, ind, mismatch, sub_eq_add_neg, hx, hy]

lemma translate_identity (b : ZMod p) :
    ∑ r, mass A r * ‖stdAddChar (b * r) - 1‖ ^ 2 = (p : ℝ) * changes A 1 (-b) := by
  rw [← coeff_diff A 1 b one_ne_zero]
  refine sum_congr rfl fun r _ => ?_
  rw [one_mul, norm_sub_rev (coeff (ind A) r), ← sub_one_mul, norm_mul, mul_pow, mul_comm]
  rfl

lemma dilate_identity (a : ZMod p) (ha : a ≠ 0) :
    ∑ r, ‖coeff (ind A) (a * r) - coeff (ind A) r‖ ^ 2 = (p : ℝ) * changes A a 0 := by
  simpa only [zero_mul, AddChar.map_zero_eq_one, one_mul, neg_zero] using coeff_diff A a 0 ha

end TruthMines.Results.AffineInvariance
