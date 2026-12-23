module

public import TruthMines.BiquadraticDicksonK3.Branch
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Quadratic terms on special fibers

Each critical point of either Dickson polynomial is simple. Away from
the distinguished line, the affine quintic therefore has nondegenerate
Hessian at every critical point. The line can have contact of order
two, with nonvanishing transverse derivative in that case.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

open Polynomial

variable {K : Type*} [Field K] {b c x r : K}

def dxxQ (b c x r : K) : K :=
  (derivative (derivative (quintic (C b) (C c) X (C r) 1))).eval x

def drrQ (b c x r : K) : K :=
  (derivative (derivative (quintic (C b) (C c) (C x) X 1))).eval r

def dxrQ (b c x r : K) : K :=
  (derivative ((derivative
    (quintic (C (C b)) (C (C c)) X (C X) 1)).eval (C x))).eval r

theorem eval_dxxQ (b c x r : K) : dxxQ b c x r = 10*x*(2*x^2-3) := by
  simp [dxxQ, quintic, derivative_mul, derivative_pow]
  ring

theorem eval_drrQ (b c x r : K) : drrQ b c x r = 4*b*(3*(r-2)^2-2) := by
  simp [drrQ, quintic, derivative_mul, derivative_pow]
  ring

theorem eval_dxrQ (b c x r : K) : dxrQ b c x r = 0 := by
  simp [dxrQ, quintic, derivative_mul, derivative_pow]

theorem drQ_line (b c x : K) : drQ b c x 0 1 = -16*b := by
  have h := eval_drQ b c x 0 1
  simp only [mul_one] at h
  rw [h]
  ring

variable [CharZero K]

theorem critical_x_simple (hx : dxQ b c x r 1 = 0) : dxxQ b c x r ≠ 0 := by
  have v := eval_dxQ b c x r 1
  simp only [mul_one, one_pow, hx] at v
  have he := (mul_eq_zero.mp v.symm).resolve_left (by norm_num)
  rw [eval_dxxQ]
  have hn : x ≠ 0 := fun e => by simp [e] at he
  refine mul_ne_zero (mul_ne_zero (by norm_num) hn) ?_
  intro h
  have hh : (5 : K) = 0 := by linear_combination (2*x^2-3)*h - 4*he
  norm_num at hh

theorem critical_r_simple (hb : b ≠ 0) (hr : drQ b c x r 1 = 0) :
    drrQ b c x r ≠ 0 := by
  have v := eval_drQ b c x r 1
  simp only [mul_one, one_pow, hr] at v
  have he := (mul_eq_zero.mp v.symm).resolve_left (mul_ne_zero (by norm_num) hb)
  rw [eval_drrQ]
  refine mul_ne_zero (mul_ne_zero (by norm_num) hb) ?_
  intro h
  rcases mul_eq_zero.mp he with h₁ | h₂
  · norm_num [h₁] at h
  · have hh : (4 : K) = 0 := by linear_combination h - 3*h₂
    norm_num at hh

theorem hessian_ne (hb : b ≠ 0) (hx : dxQ b c x r 1 = 0) (hr : drQ b c x r 1 = 0) :
    dxxQ b c x r * drrQ b c x r - dxrQ b c x r ^ 2 ≠ 0 := by
  rw [eval_dxrQ, zero_pow (by decide), sub_zero]
  exact mul_ne_zero (critical_x_simple hx) (critical_r_simple hb hr)


end TruthMines.BiquadraticDicksonK3
