module

public import TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials.GaugeProlongation
public import Mathlib.Algebra.Lie.OfAssociative

/-! # The adjoint representation of an actual group of algebra units

Conjugation by units of an associative algebra is the Lie algebra
adjoint action. This provides the genuine matrix general linear
gauge group instance of the second-prolongation construction,
without requesting invariance under all Lie automorphisms.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials

attribute [local instance 100] LieRing.ofAssociativeRing

variable (A : Type*) [Ring A] [Algebra ℝ A]

/-- Conjugation by a unit, with its actual inverse unit. -/
def unitGaugeConjugation (g : Aˣ) : A ≃ₗ[ℝ] A where
  toFun a := (g : A) * a * ↑g⁻¹
  invFun a := (↑g⁻¹ : A) * a * ↑g
  left_inv a := by
    change (↑g⁻¹ : A) * ((g : A) * a * ↑g⁻¹) * ↑g = a
    calc
      _ = ((↑g⁻¹ : A) * ↑g) * a * ((↑g⁻¹ : A) * ↑g) := by simp only [mul_assoc]
      _ = a := by simp
  right_inv a := by
    change (g : A) * ((↑g⁻¹ : A) * a * ↑g) * ↑g⁻¹ = a
    calc
      _ = ((g : A) * ↑g⁻¹) * a * ((g : A) * ↑g⁻¹) := by simp only [mul_assoc]
      _ = a := by simp
  map_add' a b := by simp [mul_add,add_mul]
  map_smul' r a := by simp [Algebra.mul_smul_comm,Algebra.smul_mul_assoc]

/-- The actual adjoint representation of the entire unit group on its
associative commutator Lie algebra. -/
def unitGaugeAdjoint : GaugeAdjoint Aˣ A where
  representation :=
    { toFun := unitGaugeConjugation A
      map_one' := by
        ext a
        simp [unitGaugeConjugation]
      map_mul' := by
        intro g h
        ext a
        change (↑(g*h) : A) * a * ↑(g*h)⁻¹ =
          (g : A) * ((h : A) * a * ↑h⁻¹) * ↑g⁻¹
        simp only [Units.val_mul, mul_inv_rev, mul_assoc] }
  map_bracket g a b := by
    change (g : A) * ⁅a,b⁆ * ↑g⁻¹ =
      ⁅(g : A) * a * ↑g⁻¹,(g : A) * b * ↑g⁻¹⁆
    simp only [LieRing.of_associative_ring_bracket, mul_sub,sub_mul]
    have h (x y : A) : ((g : A) * x * ↑g⁻¹) * ((g : A) * y * ↑g⁻¹) =
        (g : A) * (x*y) * ↑g⁻¹ := by
      calc
        _ = (g : A) * x * ((↑g⁻¹ : A) * ↑g) * y * ↑g⁻¹ := by simp only [mul_assoc]
        _ = _ := by simp [mul_assoc]
    rw [h,h]

end TruthMines.Core.MeasureTheory.GaugeTheory.InvariantPolynomials
