/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.Polynomial.PlanarJacobian.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Inductions
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-! # Bivariate polynomial bracket calculus.

Coordinate, support, additive, Leibniz, composition and power formulae for
the planar Jacobian bracket, using the native polynomial derivations.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Algebra.PlanarJacobian

open MvPolynomial
open scoped BigOperators

section MonomialsAndBracket

variable {R : Type*} [CommRing R]

@[simp]
theorem xyExp_zero (i j : ℕ) : xyExp i j 0 = i := by
  simp [xyExp]

@[simp]
theorem xyExp_one (i j : ℕ) : xyExp i j 1 = j := by
  simp [xyExp]

@[simp]
theorem xyExp_zero_zero : xyExp 0 0 = 0 := by
  ext k
  fin_cases k <;> simp [xyExp]

theorem xyExp_add (i₁ j₁ i₂ j₂ : ℕ) :
    xyExp i₁ j₁ + xyExp i₂ j₂ = xyExp (i₁ + i₂) (j₁ + j₂) := by
  ext k
  fin_cases k <;> simp [xyExp]

theorem xyExp_inj {i₁ j₁ i₂ j₂ : ℕ} (h : xyExp i₁ j₁ = xyExp i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  refine ⟨?_, ?_⟩
  · simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
  · simpa using congrArg (fun f : Fin 2 →₀ ℕ => f 1) h

/-- Monomial `c * x^i * y^j` in `MvPolynomial (Fin 2) R`. -/
noncomputable def monomXY (i j : ℕ) (c : R) : MvPolynomial (Fin 2) R :=
  monomial (xyExp i j) c

@[simp]
theorem jacobianBracket_self (P : MvPolynomial (Fin 2) R) :
    jacobianBracket P P = 0 := by
  unfold jacobianBracket
  ring

theorem jacobianBracket_skew (P Q : MvPolynomial (Fin 2) R) :
    jacobianBracket P Q = -jacobianBracket Q P := by
  unfold jacobianBracket
  ring

theorem jacobianBracket_add_right (P Q₁ Q₂ : MvPolynomial (Fin 2) R) :
    jacobianBracket P (Q₁ + Q₂) = jacobianBracket P Q₁ + jacobianBracket P Q₂ := by
  unfold jacobianBracket
  simp only [map_add]
  ring

theorem jacobianBracket_add_left (P₁ P₂ Q : MvPolynomial (Fin 2) R) :
    jacobianBracket (P₁ + P₂) Q = jacobianBracket P₁ Q + jacobianBracket P₂ Q := by
  unfold jacobianBracket
  simp only [map_add]
  ring

@[simp]
theorem jacobianBracket_C_right (P : MvPolynomial (Fin 2) R) (c : R) :
    jacobianBracket P (C c) = 0 := by
  unfold jacobianBracket
  simp

@[simp]
theorem jacobianBracket_C_left (c : R) (Q : MvPolynomial (Fin 2) R) :
    jacobianBracket (C c) Q = 0 := by
  unfold jacobianBracket
  simp

theorem jacobianBracket_one (P : MvPolynomial (Fin 2) R) :
    jacobianBracket P 1 = 0 := by
  simpa only [map_one] using jacobianBracket_C_right P 1

theorem coeffXY_eq_zero_of_not_mem {S : ℕ → ℕ → Prop} {P : MvPolynomial (Fin 2) R}
    (hP : SupportedIn S P) {i j : ℕ} (hij : ¬ S i j) :
    coeffXY P i j = 0 := by
  unfold coeffXY
  by_contra hne
  have hmem : xyExp i j ∈ P.support := mem_support_iff.mpr hne
  have hS := hP (xyExp i j) hmem
  simp only [xyExp_zero, xyExp_one] at hS
  exact hij hS

end MonomialsAndBracket

noncomputable section

variable {K : Type*} [CommRing K]

theorem bracket_mul (P F G : MvPolynomial (Fin 2) K) :
    jacobianBracket P (F*G) = F*jacobianBracket P G+G*jacobianBracket P F := by
  simp only [jacobianBracket, MvPolynomial.pderiv_mul]
  ring

theorem bracket_sum {ι : Type*} (P : MvPolynomial (Fin 2) K) (S : Finset ι)
    (f : ι → MvPolynomial (Fin 2) K) :
    jacobianBracket P (∑ i ∈ S, f i) = ∑ i ∈ S, jacobianBracket P (f i) := by
  induction S using Finset.cons_induction with
  | empty =>
    simpa only [map_zero,Finset.sum_empty] using jacobianBracket_C_right P 0
  | cons a s ha ih =>
    rw [Finset.sum_cons,Finset.sum_cons,jacobianBracket_add_right,ih]

theorem bracket_base (P : MvPolynomial (Fin 2) K) (B : Polynomial K) :
    jacobianBracket P (Polynomial.aeval P B)=0 := by
  induction B using Polynomial.induction_on with
  | C a => rw [Polynomial.aeval_C,MvPolynomial.algebraMap_eq,jacobianBracket_C_right]
  | add p q hp hq => rw [map_add,jacobianBracket_add_right,hp,hq,zero_add]
  | monomial n a ih =>
    rw [pow_succ,← mul_assoc,map_mul,Polynomial.aeval_X,bracket_mul,
      jacobianBracket_self,ih,mul_zero,mul_zero,zero_add]

theorem bracket_power (P F : MvPolynomial (Fin 2) K) (n : ℕ) :
    F*jacobianBracket P (F^n)=(n:MvPolynomial (Fin 2) K)*F^n*jacobianBracket P F := by
  induction n with
  | zero =>
    rw [pow_zero,jacobianBracket_one,mul_zero,Nat.cast_zero,zero_mul,zero_mul]
  | succ n ih =>
    rw [pow_succ,bracket_mul,Nat.cast_succ]
    linear_combination F*ih

/-- Numerator of the bracket logarithmic derivative of the product of powers,
after clearing the factors F and G. -/
def logTerm (P F G : MvPolynomial (Fin 2) K) (m n : ℕ) :=
  (m:MvPolynomial (Fin 2) K)*G*jacobianBracket P F+
    (n:MvPolynomial (Fin 2) K)*F*jacobianBracket P G

theorem bracket_term (P F G V : MvPolynomial (Fin 2) K) (m n : ℕ) :
    F*G*jacobianBracket P (V*F^m*G^n)=
      F*G*jacobianBracket P V*F^m*G^n+logTerm P F G m n*(V*F^m*G^n) := by
  rw [bracket_mul,bracket_mul,logTerm]
  linear_combination V*G*G^n*bracket_power P F m+V*F*F^m*bracket_power P G n


end
end TruthMines.Core.Algebra.PlanarJacobian
