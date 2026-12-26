module

public import TruthMines.Results.CirclePolarization.Potential
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Quadrature on a cotangent level set

An extra row and column complete the cotangent matrix to an orthogonal
system with respect to two diagonal inner products. Applying Parseval to
the extra coordinate and to the force vector determines the first two
moments of the inverse-square potential on *each* level.
-/

@[expose] public section

open Finset Real Matrix

noncomputable section

namespace TruthMines.CirclePolarization

variable {ι : Type*} [Fintype ι]

private lemma parseval [DecidableEq ι] (A : Matrix ι ι ℝ) (l r : ι → ℝ)
    (hr : ∀ i, r i ≠ 0) (h : ∀ i k, (∑ j, l j * A i j * A k j) = if i = k then r k else 0)
    (d e : ι → ℝ) :
    (∑ i, (∑ j, l j * d j * A i j) * (∑ j, l j * e j * A i j) / r i) =
      ∑ j, l j * d j * e j := by
  let B : Matrix ι ι ℝ := Matrix.of fun j i => l j * A i j / r i
  have hAB : A * B = 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    calc
      _ = (∑ j, l j * A i j * A k j) / r k := by
        rw [sum_div]
        refine sum_congr rfl fun j _ => ?_
        simp only [B, of_apply]
        ring
      _ = _ := by rw [h]; split <;> simp [hr]
  let v (i : ι) := ∑ j, l j * e j * A i j
  have hv : v = A *ᵥ (fun j => l j * e j) := by
    funext i
    unfold v
    rw [Matrix.mulVec, dotProduct]
    exact sum_congr rfl fun j _ => mul_comm _ _
  have hBv : B *ᵥ v = fun j => l j * e j := by
    rw [hv, mulVec_mulVec, mul_eq_one_comm.mp hAB, one_mulVec]
  calc
    _ = ∑ i, ∑ j, d j * (B j i * v i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_mul, sum_div]
      refine sum_congr rfl fun j _ => ?_
      dsimp only [B, of_apply, v]
      ring
    _ = ∑ j, d j * (B *ᵥ v) j := by
      rw [sum_comm]
      simp only [Matrix.mulVec, dotProduct, mul_sum]
    _ = _ := by rw [hBv]; exact sum_congr rfl fun j _ => by dsimp; ring

/-- A full set of regular representatives of a level of the cotangent sum. -/
structure Fiber (w a : ι → ℝ) (t : ℝ) (x : ι → ℝ) : Prop where
  regular : ∀ i, Regular a (x i)
  sep : Separated x
  level : ∀ i, phase w a (x i) = t

variable {w a x : ι → ℝ} {t : ℝ}

private lemma Fiber.orthogonal [DecidableEq ι] (h : Fiber w a t x) (i k : ι) :
    mass w + (∑ j, w j * cot (x i - a j) * cot (x k - a j)) =
      if i = k then slope w a (x k) else 0 := by
  unfold mass
  rw [← sum_add_distrib]
  split_ifs with he
  · subst k
    refine sum_congr rfl fun j _ => ?_
    linear_combination w j * one_add_cot_sq (h.regular i j)
  · calc
      _ = cot (x k - x i) * (-phase w a (x i) + phase w a (x k)) := by
        simp only [phase, neg_neg, ← sub_eq_add_neg, ← sum_sub_distrib, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        have H := cot_product (h.regular i j) (h.regular k j) (by
          rw [sub_sub_sub_cancel_right]
          exact h.sep k i (Ne.symm he))
        rw [sub_sub_sub_cancel_right] at H
        linear_combination w j * H
      _ = 0 := by rw [h.level, h.level, neg_add_cancel, mul_zero]

private def augmented (w a x : ι → ℝ) (t : ℝ) : Matrix (Option ι) (Option ι) ℝ :=
  Matrix.of fun i j => match i, j with
    | none, none => t / mass w
    | some i, some j => cot (x i - a j)
    | _, _ => 1

private def extend (c : ℝ) (f : ι → ℝ) : Option ι → ℝ
  | none => c
  | some i => f i

variable [Nonempty ι]

theorem model_pos (hw : ∀ i, 0 < w i) (t : ℝ) : 0 < mass w ^ 2 + t ^ 2 :=
  add_pos_of_pos_of_nonneg (sq_pos_of_pos (mass_pos hw)) (sq_nonneg _)

private lemma Fiber.apply_parseval (hw : ∀ i, 0 < w i) (h : Fiber w a t x)
    (d e : Option ι → ℝ) :
    let l := extend (mass w) w
    let r := extend ((mass w ^ 2 + t ^ 2) / mass w) (fun i => slope w a (x i))
    let A := augmented w a x t
    (∑ i, (∑ j, l j * d j * A i j) * (∑ j, l j * e j * A i j) / r i) =
      ∑ j, l j * d j * e j := by
  classical
  have hc := (mass_pos hw).ne'
  refine parseval _ _ _ ?_ ?_ d e
  · rintro (_|i)
    · exact div_ne_zero (model_pos hw t).ne' hc
    · exact (slope_pos hw (h.regular i)).ne'
  · rintro (_|i) (_|k) <;> simp only [Fintype.sum_option, augmented, of_apply, extend,
      reduceCtorEq, Option.some.injEq, ↓reduceIte, mul_one]
    · change mass w * (t / mass w) * (t / mass w) + mass w = _
      field_simp
      ring
    · have hk := h.level k
      unfold phase at hk
      rw [mul_div_cancel₀ _ hc]
      linarith
    · have hi := h.level i
      unfold phase at hi
      rw [mul_div_cancel₀ _ hc]
      linarith
    · exact h.orthogonal i k

/-- The density of the pushforward of angular measure. -/
theorem Fiber.density (hw : ∀ i, 0 < w i) (h : Fiber w a t x) :
    (∑ i, 1 / slope w a (x i)) = mass w / (mass w ^ 2 + t ^ 2) := by
  have hc := (mass_pos hw).ne'
  have hm := (model_pos hw t).ne'
  have H := h.apply_parseval hw (extend 1 (fun _ => 0)) (extend 1 (fun _ => 0))
  simp only [Fintype.sum_option, augmented, of_apply, extend, mul_zero, zero_mul,
    mul_one, add_zero, sum_const_zero, mul_div_cancel₀ _ hc] at H
  apply mul_left_cancel₀ (show mass w * mass w ≠ 0 from mul_ne_zero hc hc)
  rw [mul_sum]
  simp only [← mul_div_assoc, mul_one]
  rw [eq_sub_of_add_eq' H]
  field_simp
  ring

/-- On each level, every individual cotangent has the same weighted mean. -/
theorem Fiber.cotangent (hw : ∀ i, 0 < w i) (h : Fiber w a t x) (j : ι) :
    (∑ i, (cot (x i - a j) + t / mass w) / slope w a (x i)) = 0 := by
  classical
  have hc := (mass_pos hw).ne'
  have hj := (hw j).ne'
  have H := h.apply_parseval hw (extend 1 (fun _ => 0))
    (extend 0 (fun k => if k = j then 1 else 0))
  simp [Fintype.sum_option, augmented, extend, mul_ite, ite_mul, mul_div_cancel₀ _ hc] at H
  simp_rw [add_div, ← mul_one_div (t / mass w), sum_add_distrib, ← mul_sum, h.density hw]
  apply mul_left_cancel₀ (mul_ne_zero hc hj)
  rw [mul_zero, mul_add, mul_sum]
  simp_rw [← mul_div_assoc]
  have hsum : ∀ i, mass w * w j * cot (x i - a j) =
      mass w * (w j * cot (x i - a j)) := fun i => mul_assoc _ _ _
  simp_rw [hsum]
  rw [← H]
  field_simp
  ring

omit [Nonempty ι] in
private lemma Fiber.force_row (ha : Separated a) (h : Fiber w a t x) (i : ι) :
    (∑ j, w j * force w a j * cot (x i - a j)) =
      -(potential w a (x i) - (mass w ^ 2 + t ^ 2)) / 2 := by
  have H := potential_residual w ha (h.regular i)
  rw [h.level] at H
  linarith

/-- At every level the conditional mean of the potential is the model value. -/
theorem Fiber.centered (hw : ∀ i, 0 < w i) (ha : Separated a) (h : Fiber w a t x) :
    (∑ i, (potential w a (x i) - (mass w ^ 2 + t ^ 2)) / slope w a (x i)) = 0 := by
  have H := h.apply_parseval hw (extend 1 (fun _ => 0)) (extend 0 (force w a))
  simp only [Fintype.sum_option, augmented, of_apply, extend, mul_zero, zero_mul,
    mul_one, add_zero, zero_add, sum_const_zero, sum_force, zero_div, h.force_row ha] at H
  apply (mul_eq_zero.mp (show -(mass w / 2) * _ = 0 from ?_)).resolve_left
    (neg_ne_zero.mpr (div_ne_zero (mass_pos hw).ne' two_ne_zero))
  rw [mul_sum, ← H]
  exact sum_congr rfl fun i _ => by ring

/-- The unnormalized conditional second central moment is *constant* in the level. -/
theorem Fiber.variance (hw : ∀ i, 0 < w i) (ha : Separated a) (h : Fiber w a t x) :
    (∑ i, (potential w a (x i) - (mass w ^ 2 + t ^ 2)) ^ 2 / slope w a (x i)) =
      4 * imbalance w a := by
  have H := h.apply_parseval hw (extend 0 (force w a)) (extend 0 (force w a))
  simp only [Fintype.sum_option, augmented, of_apply, extend, mul_zero, zero_mul,
    mul_one, zero_add, sum_force, zero_div, h.force_row ha] at H
  simp only [mul_assoc,
    ← sq] at H
  unfold imbalance
  rw [← H, mul_sum]
  exact sum_congr rfl fun i _ => by ring

end TruthMines.CirclePolarization
