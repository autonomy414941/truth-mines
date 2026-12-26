module

public import TruthMines.Results.CrossPolytopePacking.Features

/-!
# Recursion for the homogeneous zonal kernels

This file keeps track of three contractions of coordinate derivatives. The
recursion is set up on all of Euclidean space, before restricting to the sphere.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CrossPolytopePacking.Kernel

variable {ι : Type} [Fintype ι]

def const (c : ℝ) : Kernel ι where
  val _ _ := c
  grad _ _ _ := 0
  mixed _ _ _ := 0
  symm _ _ := rfl
  first _ _ _ := hasDerivAt_const _ _
  second _ _ _ := hasDerivAt_const _ _

lemma first_left (P : Kernel ι) (x y : ι → ℝ) (i : ι) :
    HasDerivAt (fun s => P.val (line x i s) y) (P.grad y x i) 0 := by
  simp_rw [P.symm (line _ _ _)]
  exact P.first y x i

lemma inner_left (x y : ι → ℝ) (i : ι) :
    HasDerivAt (fun s => inner (line x i s) y) (y i) 0 := by
  simp_rw [inner_comm (line _ _ _)]
  exact inner_deriv y x i

def step (P Q : Kernel ι) (b : ℝ) : Kernel ι where
  val x y := inner x y * P.val x y - b * (inner x x * (inner y y * Q.val x y))
  grad x y i := x i * P.val x y + inner x y * P.grad x y i -
    b * (inner x x * (2 * y i * Q.val x y + inner y y * Q.grad x y i))
  mixed x y i := P.val x y + x i * P.grad y x i + y i * P.grad x y i +
    inner x y * P.mixed x y i -
    b * (2 * x i * (2 * y i * Q.val x y + inner y y * Q.grad x y i) +
      inner x x * (2 * y i * Q.grad y x i + inner y y * Q.mixed x y i))
  symm x y := by rw [inner_comm x y, P.symm x y, Q.symm x y]; ring
  first x y i := by
    have h₁ := (inner_deriv x y i).fun_mul (P.first x y i)
    have h₂ := (((norm_deriv y i).fun_mul (Q.first x y i)).const_mul (inner x x)).const_mul b
    simpa only [line_zero] using h₁.fun_sub h₂
  second x y i := by
    have h₁ := (line_deriv x i i).fun_mul (P.first_left x y i)
    have h₂ := (inner_left x y i).fun_mul (P.second x y i)
    have h₃ := ((Q.first_left x y i).const_mul (2 * y i)).fun_add
      ((Q.second x y i).const_mul (inner y y))
    have h₄ := ((norm_deriv x i).fun_mul h₃).const_mul b
    simpa only [line_zero, ite_true, one_mul, add_assoc] using (h₁.fun_add h₂).fun_sub h₄

def euler (P : Kernel ι) (x y : ι → ℝ) : ℝ := ∑ i, y i * P.grad x y i

def lower (P : Kernel ι) (x y : ι → ℝ) : ℝ := ∑ i, x i * P.grad x y i

def trace (P : Kernel ι) (x y : ι → ℝ) : ℝ := ∑ i, P.mixed x y i

variable (P Q : Kernel ι) (b : ℝ) (x y : ι → ℝ)

lemma euler_step :
    (step P Q b).euler x y = inner x y * (P.val x y + P.euler x y) -
      b * inner x x * inner y y * (2 * Q.val x y + Q.euler x y) := by
  unfold euler
  simp only [step]
  rw [mul_add, mul_add (b * inner x x * inner y y),
    show inner x y * P.val x y = ∑ i, x i * y i * P.val x y from (sum_mul ..),
    show b * inner x x * inner y y * (2 * Q.val x y) =
      b * inner x x * ∑ i, y i * y i * (2 * Q.val x y) from
      (mul_assoc ..).trans (congrArg (b * inner x x * ·) (sum_mul ..))]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma lower_step :
    (step P Q b).lower x y = inner x x * P.val x y + inner x y * P.lower x y -
      b * inner x x * (2 * inner x y * Q.val x y + inner y y * Q.lower x y) := by
  unfold lower
  simp only [step]
  rw [show inner x x * P.val x y = ∑ i, x i * x i * P.val x y from (sum_mul ..)]
  conv_rhs =>
    arg 2
    arg 2
    arg 1
    rw [mul_assoc, show inner x y * Q.val x y = ∑ i, x i * y i * Q.val x y from (sum_mul ..)]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma trace_step :
    (step P Q b).trace x y = Fintype.card ι * P.val x y + P.euler y x + P.euler x y +
        inner x y * P.trace x y -
      b * (4 * inner x y * Q.val x y + 2 * inner y y * Q.lower x y +
        2 * inner x x * Q.lower y x + inner x x * inner y y * Q.trace x y) := by
  unfold trace euler lower
  simp only [step]
  rw [show 4 * inner x y * Q.val x y = 4 * ∑ i, x i * y i * Q.val x y from
    (mul_assoc ..).trans (congrArg (4 * ·) (sum_mul ..))]
  rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
  simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

end TruthMines.Results.CrossPolytopePacking.Kernel
