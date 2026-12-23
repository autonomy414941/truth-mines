module

public import TruthMines.Core.NumberTheory.Automorphic.LocalGL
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

/-- Reduction is surjective on the actual general linear group of a
local ring, not only on its individual matrix entries. -/
theorem residue_gl_surjective (R : Type*) [CommRing R] [IsLocalRing R] (n : ℕ) :
    Function.Surjective (GeneralLinearGroup.map (n := Fin n) (residue R)) := by
  classical
  intro A
  choose a ha using fun (i j : Fin n) ↦ residue_surjective (A i j)
  let M : Matrix (Fin n) (Fin n) R := a
  have hM : (residue R).mapMatrix M = (A : Matrix (Fin n) (Fin n) (ResidueField R)) := by
    ext i j
    exact ha i j
  have hu : IsUnit M.det := (residue_ne_zero_iff_isUnit M.det).mp (by
    rw [RingHom.map_det, hM]
    exact Units.ne_zero (GeneralLinearGroup.det A))
  exact ⟨GeneralLinearGroup.mk'' M hu, Units.ext hM⟩

variable {K : Type*} [Field K] [NumberField K]

/-- Identify the existing integral subgroup at a finite place with
matrices over that very valuation ring. -/
def finitePlaceIntegralMatrixEquiv (n : ℕ) (v : FinPlace K) :
    GeneralLinearGroup (Fin n) (integers (Place.fin v).Completion) ≃*
      finitePlaceIntegralSubgroup n v := by
  let f : GeneralLinearGroup (Fin n) (integers (Place.fin v).Completion) →*
      FinitePlaceGL n v := GeneralLinearGroup.map (Place.fin v).subring.subtype
  have hf : Function.Injective f :=
    Units.map_injective (Matrix.map_injective (Place.fin v).subring.subtype_injective)
  exact MulEquiv.ofBijective f.rangeRestrict
    ⟨MonoidHom.rangeRestrict_injective_iff.mpr hf, f.rangeRestrict_surjective⟩

/-- Reduction on the native finite-place integral subgroup. -/
def finitePlaceIntegralReduction (n : ℕ) (v : FinPlace K) :
    finitePlaceIntegralSubgroup n v →*
      GeneralLinearGroup (Fin n) (res (Place.fin v).Completion) :=
  (GeneralLinearGroup.map (residue (integers (Place.fin v).Completion))).comp
    (finitePlaceIntegralMatrixEquiv n v).symm.toMonoidHom

theorem finitePlaceIntegralReduction_surjective (n : ℕ) (v : FinPlace K) :
    Function.Surjective (finitePlaceIntegralReduction n v) :=
  (residue_gl_surjective _ _).comp (finitePlaceIntegralMatrixEquiv n v).symm.surjective

end TruthMines.Core.NumberTheory.Automorphic.Shintani
