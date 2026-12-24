/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Spherical.MinusculePresentation

/-!
# Scaling the noncentral generators by units
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Spherical

open scoped BigOperators Classical

noncomputable section

variable {n : ℕ}

def exponentScaleUnit (u : Fin n → ℂˣ) (a : SatakeExponents n) : ℂˣ :=
  ∏ i, u i ^ a.1 i

theorem exponentScaleUnit_add (u : Fin n → ℂˣ) (a b : SatakeExponents n) :
    exponentScaleUnit u (a+b) = exponentScaleUnit u a * exponentScaleUnit u b := by
  simp [exponentScaleUnit,Pi.add_apply,pow_add,Finset.prod_mul_distrib]

theorem exponentScaleUnit_inverse (u : Fin n → ℂˣ) (a : SatakeExponents n) :
    exponentScaleUnit u a * exponentScaleUnit (fun i => (u i)⁻¹) a = 1 := by
  unfold exponentScaleUnit
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun i _ => by rw [inv_pow,mul_inv_cancel])

private def exponentScaleMonoidHom (u : Fin n → ℂˣ) :
    Multiplicative (SatakeExponents n) →* SatakeExponentAlgebra n where
  toFun a := AddMonoidAlgebra.single a.toAdd (exponentScaleUnit u a.toAdd : ℂ)
  map_one' := by
    change AddMonoidAlgebra.single (0 : SatakeExponents n) (exponentScaleUnit u 0 : ℂ) = 1
    have h : exponentScaleUnit u 0 = 1 := by simp [exponentScaleUnit]
    rw [h]
    rfl
  map_mul' a b := by
    change AddMonoidAlgebra.single (a.toAdd+b.toAdd) (exponentScaleUnit u (a.toAdd+b.toAdd) : ℂ) =
      AddMonoidAlgebra.single a.toAdd (exponentScaleUnit u a.toAdd : ℂ) *
        AddMonoidAlgebra.single b.toAdd (exponentScaleUnit u b.toAdd : ℂ)
    rw [exponentScaleUnit_add,Units.val_mul,AddMonoidAlgebra.single_mul_single]

@[no_expose]
def exponentScaleHom (u : Fin n → ℂˣ) : SatakeExponentAlgebra n →ₐ[ℂ] SatakeExponentAlgebra n :=
  AddMonoidAlgebra.lift ℂ (SatakeExponentAlgebra n) (SatakeExponents n) (exponentScaleMonoidHom u)

theorem exponentScaleHom_single (u : Fin n → ℂˣ) (a : SatakeExponents n) (b : ℂ) :
    exponentScaleHom u (AddMonoidAlgebra.single a b) =
      AddMonoidAlgebra.single a (b * (exponentScaleUnit u a : ℂ)) := by
  rw [exponentScaleHom,AddMonoidAlgebra.lift_single]
  change b • AddMonoidAlgebra.single a (exponentScaleUnit u a : ℂ) = _
  rw [AddMonoidAlgebra.smul_single,smul_eq_mul]

private theorem exponentScale_inverse_comp (u : Fin n → ℂˣ) :
    (exponentScaleHom (fun i => (u i)⁻¹)).comp (exponentScaleHom u) =
      AlgHom.id ℂ (SatakeExponentAlgebra n) := by
  apply AlgHom.toLinearMap_injective
  apply AddMonoidAlgebra.lhom_ext'
  intro a
  apply LinearMap.ext
  intro b
  change exponentScaleHom (fun i => (u i)⁻¹) (exponentScaleHom u (AddMonoidAlgebra.single a b)) =
    AddMonoidAlgebra.single a b
  rw [exponentScaleHom_single,exponentScaleHom_single,mul_assoc,← Units.val_mul,
    exponentScaleUnit_inverse,Units.val_one,mul_one]

@[no_expose]
def exponentScale (u : Fin n → ℂˣ) : SatakeExponentAlgebra n ≃ₐ[ℂ] SatakeExponentAlgebra n where
  __ := exponentScaleHom u
  invFun := exponentScaleHom (fun i => (u i)⁻¹)
  left_inv x := congrArg (fun f : SatakeExponentAlgebra n →ₐ[ℂ] SatakeExponentAlgebra n => f x)
    (exponentScale_inverse_comp u)
  right_inv x := by
    have he := exponentScale_inverse_comp (fun i => (u i)⁻¹)
    simp only [inv_inv] at he
    exact congrArg (fun f : SatakeExponentAlgebra n →ₐ[ℂ] SatakeExponentAlgebra n => f x) he

theorem exponentScale_single (u : Fin n → ℂˣ) (a : SatakeExponents n) (b : ℂ) :
    exponentScale u (AddMonoidAlgebra.single a b) =
      AddMonoidAlgebra.single a (b * (exponentScaleUnit u a : ℂ)) :=
  exponentScaleHom_single u a b

theorem exponentScale_central (u : Fin n → ℂˣ) (m : ℤ) :
    exponentScale u (AddMonoidAlgebra.single ((0,m) : SatakeExponents n) 1) =
      AddMonoidAlgebra.single ((0,m) : SatakeExponents n) 1 := by
  rw [exponentScale_single]
  simp [exponentScaleUnit]

theorem exponentScale_noncentral (u : Fin n → ℂˣ) (i : Fin n) :
    exponentScale u (AddMonoidAlgebra.single ((Pi.single i 1,0) : SatakeExponents n) 1) =
      AddMonoidAlgebra.single ((Pi.single i 1,0) : SatakeExponents n) (u i : ℂ) := by
  rw [exponentScale_single,one_mul]
  have he : exponentScaleUnit u (Pi.single i 1,0) = u i := by
    change (∏ j : Fin n, u j ^ (Pi.single i 1 : Fin n → ℕ) j) = u i
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ h; rw [Pi.single_eq_of_ne h,pow_zero]
    · simp
  rw [he]

end

end TruthMines.Core.NumberTheory.Automorphic.Spherical
