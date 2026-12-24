module

public import TruthMines.OddRotation.Coordinates
import Mathlib.Tactic.Abel

/-!
# Extending rotations to the ambient quadratic space
-/

@[expose] public section

namespace TruthMines.OddRotation

noncomputable section

variable {A : Type*} [AddCommGroup A] [Module ℝ A]
variable (g : A →ₗ[ℝ] A →ₗ[ℝ] ℝ) (u : V →ₗ[ℝ] A) (d : ℝ)

/-- The endomorphism that applies an operator to the real period
summand and is the identity on its orthogonal complement. -/
def extend (R : V →ₗ[ℝ] V) : A →ₗ[ℝ] A :=
  LinearMap.id + u.comp ((R - LinearMap.id).comp (coordinates g u d))

theorem extend_apply (R : V →ₗ[ℝ] V) (x : A) :
    extend g u d R x = x + u (R (coordinates g u d x) - coordinates g u d x) := rfl

theorem extend_fixed (R : V →ₗ[ℝ] V) (x : A) (hx : ∀ v, g (u v) x = 0) :
    extend g u d R x = x := by
  rw [extend_apply, (coordinate_orthogonal g u d x).mpr (Or.inl hx)]
  simp

variable (hd : d ≠ 0) (hu : ∀ x y, g (u x) (u y) = d * lorentz x y)
include hd hu

theorem extend_on (R : V →ₗ[ℝ] V) (v : V) :
    extend g u d R (u v) = u (R v) := by
  rw [extend_apply, retract g u d hd hu, map_sub]
  abel

theorem projected (R : V →ₗ[ℝ] V) (x : A) :
    coordinates g u d (extend g u d R x) = R (coordinates g u d x) := by
  rw [extend_apply, map_add, retract g u d hd hu]
  abel

theorem compose (R S : V →ₗ[ℝ] V) (x : A) :
    extend g u d R (extend g u d S x) = extend g u d (R.comp S) x := by
  rw [extend_apply, projected g u d hd hu, extend_apply, extend_apply,
    LinearMap.comp_apply]
  simp only [map_sub]
  abel

theorem extend_isometry (hg : ∀ x y, g x y = g y x)
    (R : V →ₗ[ℝ] V) (hr : ∀ x y, lorentz (R x) (R y) = lorentz x y) (x y : A) :
    g (extend g u d R x) (extend g u d R y) = g x y := by
  rw [extend_apply, extend_apply, map_add g, LinearMap.add_apply, map_add,
    map_add, hg x (u _), pairing g u d hd, pairing g u d hd, hu]
  let v := coordinates g u d x
  let w := coordinates g u d y
  change g x y + d * lorentz (R w - w) v +
    (d * lorentz (R v - v) w + d * lorentz (R v - v) (R w - w)) = g x y
  have hs (a b : V) : lorentz a b = lorentz b a := by
    simp only [lorentz_apply]
    ring
  rw [hs (R w - w) v]
  simp only [map_sub, LinearMap.sub_apply, hr]
  ring

end

end TruthMines.OddRotation
