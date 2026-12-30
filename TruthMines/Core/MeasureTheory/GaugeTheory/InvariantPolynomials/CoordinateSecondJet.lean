module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.StdBasis

/-! # The invertible second coordinate jet group

The second Taylor jet fixing the origin is specified by an invertible
linear map and a symmetric bilinear second derivative. Multiplication
uses reverse composition, so that pullback is a left action.
The construction is the opposite group of the usual second jet group
in Kolár--Michor--Slovák, *Natural Operations in Differential Geometry*,
§13 (jet groups), §52.3--52.4.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

variable (E : Type*) [AddCommGroup E] [Module ℝ E]

/-- Second Taylor jets of invertible coordinate changes fixing zero.
The entries are the first derivative and the full (not half) Hessian. -/
@[ext] structure CoordinateSecondJet where
  linear : E ≃ₗ[ℝ] E
  hessian : E →ₗ[ℝ] E →ₗ[ℝ] E
  symmetric : ∀ x y, hessian x y = hessian y x

namespace CoordinateSecondJet

variable {E}

/-- Identity coordinate chart. -/
def identity : CoordinateSecondJet E where
  linear := LinearEquiv.refl ℝ E
  hessian := 0
  symmetric _ _ := rfl

/-- Second-order chain rule, in the order in which pullbacks act. -/
def compose (v u : CoordinateSecondJet E) : CoordinateSecondJet E where
  linear := v.linear.trans u.linear
  hessian := v.hessian.compr₂ₛₗ u.linear.toLinearMap +
    u.hessian.compl₁₂ v.linear.toLinearMap v.linear.toLinearMap
  symmetric x y := by
    change u.linear (v.hessian x y) + u.hessian (v.linear x) (v.linear y) =
      u.linear (v.hessian y x) + u.hessian (v.linear y) (v.linear x)
    rw [v.symmetric x y, u.symmetric]

/-- The inverse chain rule solving for the Hessian of the inverse. -/
def inverse (u : CoordinateSecondJet E) : CoordinateSecondJet E where
  linear := u.linear.symm
  hessian := -((u.hessian.compl₁₂ u.linear.symm.toLinearMap
    u.linear.symm.toLinearMap).compr₂ₛₗ u.linear.symm.toLinearMap)
  symmetric x y := by
    change -(u.linear.symm (u.hessian (u.linear.symm x) (u.linear.symm y))) =
      -(u.linear.symm (u.hessian (u.linear.symm y) (u.linear.symm x)))
    rw [u.symmetric]

instance : Group (CoordinateSecondJet E) where
  mul := compose
  one := identity
  inv := inverse
  mul_assoc v u w := by
    apply CoordinateSecondJet.ext
    · ext x
      rfl
    · ext x y
      change w.linear (u.linear (v.hessian x y) + u.hessian (v.linear x) (v.linear y)) +
          w.hessian (u.linear (v.linear x)) (u.linear (v.linear y)) =
        w.linear (u.linear (v.hessian x y)) +
          (w.linear (u.hessian (v.linear x) (v.linear y)) +
            w.hessian (u.linear (v.linear x)) (u.linear (v.linear y)))
      rw [map_add, add_assoc]
  one_mul u := by
    apply CoordinateSecondJet.ext
    · ext x
      rfl
    · ext x y
      change u.linear 0 + u.hessian x y = u.hessian x y
      simp
  mul_one u := by
    apply CoordinateSecondJet.ext
    · ext x
      rfl
    · ext x y
      change u.hessian x y + 0 = u.hessian x y
      simp
  inv_mul_cancel u := by
    apply CoordinateSecondJet.ext
    · ext x
      exact u.linear.apply_symm_apply x
    · ext x y
      change u.linear (-(u.linear.symm (u.hessian (u.linear.symm x)
        (u.linear.symm y)))) + u.hessian (u.linear.symm x) (u.linear.symm y) = 0
      rw [map_neg, u.linear.apply_symm_apply, neg_add_cancel]

@[simp] theorem one_linear (x : E) : (1 : CoordinateSecondJet E).linear x = x := rfl
@[simp] theorem one_hessian (x y : E) : (1 : CoordinateSecondJet E).hessian x y = 0 := rfl

@[simp] theorem mul_linear (v u : CoordinateSecondJet E) (x : E) :
    (v * u).linear x = u.linear (v.linear x) := rfl

@[simp] theorem mul_hessian (v u : CoordinateSecondJet E) (x y : E) :
    (v * u).hessian x y = u.linear (v.hessian x y) +
      u.hessian (v.linear x) (v.linear y) := rfl

@[simp] theorem inv_linear (u : CoordinateSecondJet E) (x : E) :
    (u⁻¹).linear x = u.linear.symm x := rfl

@[simp] theorem inv_hessian (u : CoordinateSecondJet E) (x y : E) :
    (u⁻¹).hessian x y = -(u.linear.symm (u.hessian (u.linear.symm x) (u.linear.symm y))) := rfl

end CoordinateSecondJet

end TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials
