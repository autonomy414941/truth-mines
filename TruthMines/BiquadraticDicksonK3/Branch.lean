module

public import TruthMines.BiquadraticDicksonK3.Quotient
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The projective branch curve

The affine equation of the double plane homogenizes to the product of
a line and this quintic. The three partials below evaluate actual
polynomial derivatives. The critical values of both Dickson polynomials
are contained in the same pair of points.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

open Polynomial

def quintic {R : Type*} [CommRing R] (b c x r z : R) : R :=
  x ^ 5 - 5 * x ^ 3 * z ^ 2 + 5 * x * z ^ 4 +
    b * (r ^ 4 * z - 8 * r ^ 3 * z ^ 2 + 20 * r ^ 2 * z ^ 3 -
      16 * r * z ^ 4 + 2 * z ^ 5) + c * z ^ 5

variable {K : Type*} [Field K]

theorem affine (b c x r : K) : quintic b c x r 1 = d5 x + b * d4 (r - 2) + c := by
  unfold quintic d5 d4
  ring

theorem homogenize (b c x r z : K) : quintic b c (x * z) (r * z) z =
    (d5 x + b * d4 (r - 2) + c) * z ^ 5 := by
  unfold quintic d5 d4
  ring

theorem line_times_quintic (b c x r : K) : r * quintic b c x r 1 = rhs b c x r := by
  rw [affine, rhs]

theorem critical_five (x : K) : d5 x ^ 2 - 4 =
    (x ^ 2 - 4) * (x ^ 4 - 3 * x ^ 2 + 1) ^ 2 := by
  unfold d5
  ring

theorem critical_four (x : K) : d4 x ^ 2 - 4 =
    (x ^ 2 - 4) * (x * (x ^ 2 - 2)) ^ 2 := by
  unfold d4
  ring

/-- Off the four lines of critical values, with nonzero quartic coefficient. -/
def Good (b c : K) : Prop := b ≠ 0 ∧
  ∀ x y : K, x ^ 2 = 4 → y ^ 2 = 4 → x + b * y + c ≠ 0

def dxQ (b c x r z : K) : K :=
  (derivative (quintic (C b) (C c) X (C r) (C z))).eval x

def drQ (b c x r z : K) : K :=
  (derivative (quintic (C b) (C c) (C x) X (C z))).eval r

def dzQ (b c x r z : K) : K :=
  (derivative (quintic (C b) (C c) (C x) (C r) X)).eval z

theorem eval_dxQ (b c x r z : K) :
    dxQ b c (x * z) (r * z) z = 5 * (x ^ 4 - 3 * x ^ 2 + 1) * z ^ 4 := by
  simp [dxQ, quintic, derivative_mul, derivative_pow]
  ring

theorem eval_drQ (b c x r z : K) :
    drQ b c (x * z) (r * z) z =
      4 * b * ((r - 2) * ((r - 2) ^ 2 - 2)) * z ^ 4 := by
  simp [drQ, quintic, derivative_mul, derivative_pow]
  ring

theorem eval_dzQ (b c r : K) : dzQ b c 0 r 0 = b * r ^ 4 := by
  simp [dzQ, quintic, derivative_mul, derivative_pow]


end TruthMines.BiquadraticDicksonK3
