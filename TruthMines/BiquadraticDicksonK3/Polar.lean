module

public import TruthMines.BiquadraticDicksonK3.Coefficients
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# A polar along the branch line

The normal derivative at R = 0 is a pure fourth power. Pull it
through the coordinate change, then work in coordinates on that
line given by the target. This avoids excluding any total flexes.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

open Polynomial

variable {K : Type*} [Field K]

def Transforms (b c B C a j k d e f g h : K) : Prop :=
  ∀ x r z : K, quintic B C (a*x + j*r + k*z) (d*r) (e*x + f*r + g*z) =
    h * quintic b c x r z

def Equivalent (b c B C : K) : Prop := ∃ a j k d e f g h : K,
  a*g - k*e ≠ 0 ∧ d ≠ 0 ∧ h ≠ 0 ∧ Transforms b c B C a j k d e f g h

def polar (b c j d f x z : K) : K :=
  5*j*x^4 - 10*f*x^3*z - 15*j*x^2*z^2 + 20*f*x*z^3 +
    (5*j - 16*d*b + 5*f*(2*b+c))*z^4

def normalSlice (b c j d f x z : K) : K[X] :=
  quintic (C b) (C c) (C x + C j*X) (C d*X) (C z + C f*X)

theorem normal_eval (b c j d f x z r : K) :
    (normalSlice b c j d f x z).eval r = quintic b c (x+j*r) (d*r) (z+f*r) := by
  simp [normalSlice, quintic]

theorem normal_derivative (b c j d f x z : K) :
    (derivative (normalSlice b c j d f x z)).eval 0 = polar b c j d f x z := by
  simp [normalSlice, quintic, derivative_pow, derivative_mul, polar]
  ring

variable [CharZero K] {b c B C' a j k d e f g h : K}

theorem Transforms.normal (p : Transforms b c B C' a j k d e f g h) (x z : K) :
    polar B C' j d f (a*x+k*z) (e*x+g*z) = -16*h*b*z^4 := by
  have e₀ : normalSlice B C' j d f (a*x+k*z) (e*x+g*z) =
      C h * normalSlice b c 0 1 0 x z := by
    apply Polynomial.funext
    intro r
    simp only [normal_eval, eval_mul, eval_C, zero_mul, add_zero, one_mul]
    rw [add_right_comm (a*x), add_right_comm (e*x)]
    exact p x r z
  rw [← normal_derivative, e₀, derivative_C_mul, eval_mul, eval_C, normal_derivative]
  unfold polar
  ring

theorem Transforms.normal_image (p : Transforms b c B C' a j k d e f g h) (y : K) :
    let D := a*g-k*e
    polar B C' j d f (D*y) D = -16*h*b*(a-e*y)^4 := by
  have v := p.normal (g*y-k) (a-e*y)
  rw [show a*(g*y-k)+k*(a-e*y) = (a*g-k*e)*y by ring,
      show e*(g*y-k)+g*(a-e*y) = a*g-k*e by ring] at v
  exact v


end TruthMines.BiquadraticDicksonK3
