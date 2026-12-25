/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Algebra.CentralSimple.SkolemNoether
public import Mathlib.Algebra.Ring.Action.ConjAct
public import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Scalar kernel of the inner automorphism homomorphism

The native conjugation action induces the ordinary multiplicative
homomorphism from units to algebra automorphisms. In a nontrivial
central algebra its kernel is precisely the image of the scalar
units.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.Algebra.CentralSimple

variable (K A : Type*) [Field K] [Ring A] [Algebra K A]

/-- The actual algebra automorphism homomorphism induced by
conjugation by a unit. -/
def unitConjugationHom : Aˣ →* (A ≃ₐ[K] A) :=
  (MulSemiringAction.toAlgAut (ConjAct Aˣ) K A).comp ConjAct.toConjAct.toMonoidHom

@[simp]
theorem unitConjugationHom_apply (u : Aˣ) (a : A) :
    unitConjugationHom K A u a = (u : A) * a * (↑u⁻¹ : A) := rfl

/-- Scalar units embed injectively in the units of a nontrivial algebra. -/
theorem scalarUnits_injective [Nontrivial A] :
    Function.Injective (Units.map (algebraMap K A).toMonoidHom) := by
  intro u v h
  apply Units.ext
  apply (FaithfulSMul.algebraMap_injective K A)
  exact congrArg Units.val h

/-- The scalar-unit image is the entire kernel of inner conjugation
for a central algebra. -/
theorem unitConjugationHom_ker [Nontrivial A] [Algebra.IsCentral K A] :
    (unitConjugationHom K A).ker = (Units.map (algebraMap K A).toMonoidHom).range := by
  ext u
  constructor
  · intro hu
    change unitConjugationHom K A u = 1 at hu
    have h (a : A) : (u : A) * a * (↑u⁻¹ : A) =
        ((1 : Aˣ) : A) * a * (↑(1 : Aˣ)⁻¹ : A) := by
      simpa using congrArg (fun e : A ≃ₐ[K] A => e a) hu
    obtain ⟨k,hk,heq⟩ := conjugatingUnit_eq_scalar_mul (K := K) u 1 h
    refine ⟨Units.mk0 k hk, ?_⟩
    apply Units.ext
    simpa using heq.symm
  · rintro ⟨k,rfl⟩
    change unitConjugationHom K A (Units.map (algebraMap K A).toMonoidHom k) = 1
    ext a
    rw [unitConjugationHom_apply]
    change algebraMap K A (k : K) * a * algebraMap K A (↑k⁻¹ : K) = a
    rw [Algebra.commutes (k : K) a, mul_assoc, ← map_mul]
    simp

end TruthMines.Core.Algebra.CentralSimple
