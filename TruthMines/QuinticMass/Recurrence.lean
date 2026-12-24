module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# The quadratic recurrences in the two primitive real characters
-/

@[expose] public section

namespace TruthMines.QuinticMass

noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℝ V]


variable {T : V →ₗ[ℝ] V} {a b : ℝ} {x y : V}

def Rotation (T : V →ₗ[ℝ] V) (a : ℝ) (x : V) : Prop :=
  T (T x) = a • T x - x

theorem Rotation.step (hx : Rotation T a x) : Rotation T a (T x) := by
  unfold Rotation at *
  rw [congrArg T hx, map_sub, map_smul]

theorem Rotation.cubic (hx : Rotation T a x) :
    T (T (T x)) = (a^2-1) • T x - a • x := by
  rw [show T (T (T x)) = a • T (T x) - T x from hx.step,
    show T (T x) = a • T x - x from hx]
  rw [smul_sub, smul_smul, ← pow_two, sub_smul, one_smul, sub_right_comm]

/-- The joint action on two arguments belongs to the symmetric square
and the determinant. The joint polynomial has degree three. -/
theorem two_slots (f : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hx : Rotation T a x)
    (hy : Rotation T a y) :
    f (T (T (T x))) (T (T (T y))) - f x y =
    (a^2 - 1) * (f (T (T x)) (T (T y)) - f (T x) (T y)) := by
  rw [hx.cubic, hy.cubic, show T (T x) = a • T x - x from hx,
    show T (T y) = a • T y - y from hy]
  simp only [map_sub, map_smul, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
  ring

theorem separate (d : a ^ 2 ≠ b ^ 2) {u v w z : ℝ}
    (p : z - u = (a ^ 2 - 1) * (w - v))
    (q : u - z = (b ^ 2 - 1) * (v - w)) :
    w = v := by
  have e : (a^2-b^2) * (w-v) = 0 := by linear_combination -p - q
  exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr d))

end

end TruthMines.QuinticMass
