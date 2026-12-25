module

public import TruthMines.Core.NumberTheory.Automorphic.Minuscule.LocalResidue
public import TruthMines.Core.NumberTheory.Arith.Place.Residue
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-!
# The actual residue quotient of the integral general linear group

The residual finite matrix group used in the norm comparison is the
image of the native integral group. Lift each entry and use the local
unit criterion on the determinant; the resulting group map is
surjective even at small residue primes.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open IsLocalRing NumberField Matrix
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani

/-- A surjective local ring map is surjective on genuine invertible
matrices: lift the entries and reflect unitness of the determinant. -/
theorem glMap_surjective_of_local {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) [IsLocalHom f] (n : ℕ) :
    Function.Surjective (GeneralLinearGroup.map (n := Fin n) f) := by
  classical
  intro A
  choose a ha using fun (i j : Fin n) ↦ hf (A i j)
  let M : Matrix (Fin n) (Fin n) R := a
  have hM : f.mapMatrix M = (A : Matrix (Fin n) (Fin n) S) := Matrix.ext ha
  have hu : IsUnit M.det := (isUnit_map_iff f M.det).mp (by
    rw [RingHom.map_det, hM]
    exact (GeneralLinearGroup.det A).isUnit)
  exact ⟨GeneralLinearGroup.mk'' M hu, Units.ext hM⟩

/-- Reduction is surjective on the actual general linear group of a
local ring, not only on its individual matrix entries. -/
theorem residue_gl_surjective (R : Type*) [CommRing R] [IsLocalRing R] (n : ℕ) :
    Function.Surjective (GeneralLinearGroup.map (n := Fin n) (residue R)) :=
  glMap_surjective_of_local (residue R) residue_surjective n

variable {K : Type*} [Field K] [NumberField K]

/-- The existing minuscule reduction map is surjective on the native
finite-place integral subgroup. -/
theorem reduceIntegralGroup_surjective (n : ℕ) (v : FinPlace K) :
    Function.Surjective (Minuscule.reduceIntegralGroup n v) :=
  (residue_gl_surjective _ _).comp (Minuscule.finitePlaceIntegralEquiv n v).symm.surjective

end TruthMines.Core.NumberTheory.Automorphic.Shintani
