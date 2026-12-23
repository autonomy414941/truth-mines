module

public import TruthMines.BiquadraticDicksonK3.Branch
public import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Recovering coefficients from a polynomial identity

We restrict a projective transformation to three lines. An identity
of functions on an infinite field gives all six coefficients at once.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

open Polynomial

variable {K : Type*} [Field K] [CharZero K]

theorem quintic_coeff {a b c d e f : K}
    (h : ∀ x : K, a*x^5 + b*x^4 + c*x^3 + d*x^2 + e*x + f = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 ∧ f = 0 := by
  have p : C a*X^5 + C b*X^4 + C c*X^3 + C d*X^2 + C e*X^1 + C f*X^0 = 0 :=
    Polynomial.funext (fun x => by simpa using h x)
  have h5 := congrArg (fun q : K[X] => q.coeff 5) p
  have h4 := congrArg (fun q : K[X] => q.coeff 4) p
  have h3 := congrArg (fun q : K[X] => q.coeff 3) p
  have h2 := congrArg (fun q : K[X] => q.coeff 2) p
  have h1 := congrArg (fun q : K[X] => q.coeff 1) p
  have h0 := congrArg (fun q : K[X] => q.coeff 0) p
  norm_num [coeff_C_mul_X_pow] at h5 h4 h3 h2 h1 h0
  exact ⟨h5, h4, h3, h2, h1, h0⟩


end TruthMines.BiquadraticDicksonK3
