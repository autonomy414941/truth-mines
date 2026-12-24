/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.LaurentEquivalence
public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.Euler

/-!
# Laurent evaluation at the actual unramified inducing values
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open scoped BigOperators Classical

noncomputable section

variable {n : ℕ}

def torusPowerCharacter (α : Fin n → ℂˣ) : Multiplicative (Fin n → ℤ) →* ℂ where
  toFun a := (∏ i, α i ^ a.toAdd i : ℂˣ)
  map_one' := by simp
  map_mul' a b := by
    change ((∏ i, α i ^ ((a.toAdd+b.toAdd) i) : ℂˣ) : ℂ) =
      ((∏ i, α i ^ a.toAdd i : ℂˣ) : ℂ) * ((∏ i, α i ^ b.toAdd i : ℂˣ) : ℂ)
    simp [Pi.add_apply,zpow_add,Finset.prod_mul_distrib]

def evaluateLaurent (α : Fin n → ℂˣ) : LaurentTorus n →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Fin n → ℤ) (torusPowerCharacter α)

theorem evaluateLaurent_single (α : Fin n → ℂˣ) (a : Fin n → ℤ) (c : ℂ) :
    evaluateLaurent α (AddMonoidAlgebra.single a c) =
      c * ((∏ i, α i ^ a i : ℂˣ) : ℂ) := by
  simp [evaluateLaurent,torusPowerCharacter,smul_eq_mul]

theorem evaluateLaurent_polynomial (α : Fin n → ℂˣ) (p : MvPolynomial (Fin n) ℂ) :
    evaluateLaurent α (polynomialToLaurent n p) =
      MvPolynomial.aeval (fun i => (α i : ℂ)) p := by
  have h : (evaluateLaurent α).comp (polynomialToLaurent n) =
      MvPolynomial.aeval (fun i => (α i : ℂ)) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply,polynomialToLaurent_X,evaluateLaurent_single,one_mul,MvPolynomial.aeval_X]
    apply congrArg (fun z : ℂˣ => (z:ℂ))
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ h; rw [Pi.single_eq_of_ne h,zpow_zero]
    · simp
  exact congrArg (fun g : MvPolynomial (Fin n) ℂ →ₐ[ℂ] ℂ => g p) h

def evaluateSymmetricLaurent (α : Fin n → ℂˣ) : SymmetricLaurent n →ₐ[ℂ] ℂ :=
  (evaluateLaurent α).comp (symmetricLaurentSubalgebra n).val

theorem evaluateSymmetricLaurent_elementary (α : Fin n → ℂˣ) (r : ℕ) :
    evaluateSymmetricLaurent α (elementaryLaurent n r) = minusculeEulerCoefficient α r := by
  change evaluateLaurent α (polynomialToLaurent n (MvPolynomial.esymm (Fin n) ℂ r)) = _
  rw [evaluateLaurent_polynomial,minusculeEulerCoefficient_eq_sum]
  simp [MvPolynomial.esymm]

theorem evaluateSymmetricLaurent_uniform (α : Fin n → ℂˣ) (m : ℤ) :
    evaluateSymmetricLaurent α (uniformLaurent n m) = ((∏ i, α i ^ m : ℂˣ) : ℂ) := by
  change evaluateLaurent α (AddMonoidAlgebra.single (fun _ : Fin n => m) 1) = _
  rw [evaluateLaurent_single,one_mul]

end

end TruthMines.Core.NumberTheory.Automorphic.Spherical
