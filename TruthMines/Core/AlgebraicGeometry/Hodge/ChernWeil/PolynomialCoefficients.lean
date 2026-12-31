module

public import Mathlib.Algebra.Polynomial.Derivative

/-!
# Coefficientwise additive maps for polynomial connections

The same coefficient calculus extends a differential on forms and
a trace into a different ring to a polynomial cylinder. In particular
the trace does not have to be multiplicative.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialCylinder

open Polynomial

variable {R S : Type*} [Ring R] [Ring S]

/-- Apply an additive map to every coefficient, allowing a different target ring. -/
def coeffMap (δ : R →+ S) : R[X] →+ S[X] where
  toFun p := p.sum fun n a => monomial n (δ a)
  map_zero' := sum_zero_index _
  map_add' p q := sum_add_index p q _ (by intro i; simp)
    (by intro i a b; simp only [map_add])

@[simp] theorem coeffMap_monomial (δ : R →+ S) (k : ℕ) (x : R) :
    coeffMap δ (monomial k x) = monomial k (δ x) := by
  show (monomial k x).sum (fun n a => monomial n (δ a)) = _
  exact sum_monomial_index x _ (by rw [map_zero, map_zero])

@[simp] theorem coeff_coeffMap (δ : R →+ S) (p : R[X]) (n : ℕ) :
    (coeffMap δ p).coeff n = δ (p.coeff n) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial k a =>
      by_cases h : k = n
      · subst n; simp
      · simp [coeff_monomial, h]

theorem coeffMap_mul (σ : R →+* R) (δ : R →+ R)
    (hδ : ∀ x y, δ (x * y) = δ x * y + σ x * δ y) (p q : R[X]) :
    coeffMap δ (p * q) = coeffMap δ p * q + p.map σ * coeffMap δ q := by
  ext n
  rw [coeff_coeffMap, coeff_mul, map_sum, coeff_add, coeff_mul, coeff_mul,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [coeff_coeffMap, coeff_map, hδ]

@[simp] theorem coeffMap_derivative (δ : R →+ S) (p : R[X]) :
    coeffMap δ (derivative p) = derivative (coeffMap δ p) := by
  ext n
  rw [coeff_coeffMap, coeff_derivative, coeff_derivative, coeff_coeffMap]
  simpa only [nsmul_eq_mul', Nat.cast_succ] using δ.map_nsmul (n + 1) (p.coeff (n + 1))

theorem coeffMap_map_anti (σ : R →+* R) (δ : R →+ R)
    (hδ : ∀ x, δ (σ x) = -(σ (δ x))) (p : R[X]) :
    coeffMap δ (p.map σ) = -((coeffMap δ p).map σ) := by
  ext n
  simp only [coeff_coeffMap, coeff_map, coeff_neg, hδ]

theorem map_involutive (σ : R →+* R) (hσ : ∀ x, σ (σ x) = x) (p : R[X]) :
    (p.map σ).map σ = p := by
  ext n
  simp only [coeff_map, hσ]

@[simp] theorem coeffMap_C (δ : R →+ S) (x : R) :
    coeffMap δ (C x) = C (δ x) :=
  coeffMap_monomial δ 0 x

@[simp] theorem coeffMap_X_mul (δ : R →+ S) (p : R[X]) :
    coeffMap δ (X * p) = X * coeffMap δ p := by
  ext i
  cases i with
  | zero => simp
  | succ i => simp only [coeff_coeffMap, coeff_X_mul]

/-- Evaluation at either endpoint of the polynomial path. -/
def evalEndpoint (t : Bool) : R[X] →+* R :=
  eval₂RingHom' (RingHom.id R) (if t then 1 else 0) (by
    intro x
    cases t <;> simp [Commute])

theorem evalEndpoint_apply (t : Bool) (p : R[X]) :
    evalEndpoint t p = p.eval (if t then 1 else 0) := rfl

theorem evalEndpoint_coeffMap (δ : R →+ S) (t : Bool) (p : R[X]) :
    evalEndpoint t (coeffMap δ p) = δ (evalEndpoint t p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial k a =>
      cases t with
      | false =>
          simp only [coeffMap_monomial, evalEndpoint_apply, Bool.false_eq_true,
            ite_false, ← coeff_zero_eq_eval_zero, ← coeff_coeffMap δ (monomial k a) 0,
            coeffMap_monomial]
      | true => simp [evalEndpoint_apply, eval_monomial]


theorem evalEndpoint_C (t : Bool) (x : R) : evalEndpoint t (C x) = x := by
  rw [evalEndpoint_apply, eval_C]

theorem evalEndpoint_X (t : Bool) : evalEndpoint t (X : R[X]) = if t then 1 else 0 := by
  rw [evalEndpoint_apply, eval_X]

end TruthMines.Core.AlgebraicGeometry.Hodge.PolynomialCylinder
