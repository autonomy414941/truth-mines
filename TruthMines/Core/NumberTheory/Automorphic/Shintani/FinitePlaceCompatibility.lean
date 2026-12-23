module

public import TruthMines.Core.NumberTheory.Automorphic.Shintani.FinitePlaceNorm
public import TruthMines.Core.NumberTheory.Arith.Place.Residue

/-!
# Compatibility with finite places that lie over one another

Use the existing completion embedding for an actual number-field
extension, rather than choosing an arbitrary normed algebra on two
completions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Matrix NumberField IsLocalRing
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local

namespace TruthMines.Core.NumberTheory.Automorphic.Shintani

variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
variable {v : FinPlace F} {w : FinPlace E}
variable (hw : (Place.fin w).comap (algebraMap F E) = Place.fin v)

/-- The canonical residue map induced by the place lying above agrees
with reducing the image of a global integer. -/
theorem finitePlaceAbove_map_red (x : 𝓞 F) :
    letI := Place.mapAlgebra (algebraMap F E) hw
    algebraMap (res (Place.fin v).Completion) (res (Place.fin w).Completion) (v.red x) =
      w.red (algebraMap (𝓞 F) (𝓞 E) x) := by
  let := Place.mapAlgebra (algebraMap F E) hw
  change algebraMap (res (Place.fin v).Completion) (res (Place.fin w).Completion) (v.red x) =
    w.red (algebraMap (𝓞 F) (𝓞 E) x)
  simp only [FinPlace.red, RingHom.comp_apply, ResidueField.algebraMap_residue]
  congr 1
  apply Subtype.ext
  rw [coe_algebraMap_integers, FinPlace.coe_intHom, FinPlace.coe_intHom]
  change Place.map (algebraMap F E) hw (algebraMap F (Place.fin v).Completion (x : F)) =
    algebraMap E (Place.fin w).Completion (algebraMap F E (x : F))
  exact Place.map_algebraMap (algebraMap F E) hw x

/-- The native map on integral matrix groups for the given number-field
extension and the given finite place above the base place. -/
def finitePlaceAbove_integralMap (n : ℕ) :
    finitePlaceIntegralSubgroup n v →* finitePlaceIntegralSubgroup n w :=
  letI := Place.mapAlgebra (algebraMap F E) hw
  (Minuscule.finitePlaceIntegralEquiv n w).toMonoidHom.comp
    ((GeneralLinearGroup.map (algebraMap (integers (Place.fin v).Completion)
      (integers (Place.fin w).Completion))).comp (Minuscule.finitePlaceIntegralEquiv n v).symm.toMonoidHom)

/-- The integral-matrix map and the induced map of actual residue-field
matrix groups form a commutative reduction square. -/
theorem finitePlaceAbove_integralReduction_commutes (n : ℕ) (X : finitePlaceIntegralSubgroup n v) :
    letI := Place.mapAlgebra (algebraMap F E) hw
    Minuscule.reduceIntegralGroup n w (finitePlaceAbove_integralMap hw n X) =
      GeneralLinearGroup.map (algebraMap (res (Place.fin v).Completion) (res (Place.fin w).Completion))
        (Minuscule.reduceIntegralGroup n v X) := by
  let := Place.mapAlgebra (algebraMap F E) hw
  let Z := (Minuscule.finitePlaceIntegralEquiv n v).symm X
  let ι := algebraMap (integers (Place.fin v).Completion) (integers (Place.fin w).Completion)
  change GeneralLinearGroup.map (residue (integers (Place.fin w).Completion))
    ((Minuscule.finitePlaceIntegralEquiv n w).symm
      (Minuscule.finitePlaceIntegralEquiv n w (GeneralLinearGroup.map ι Z))) = _
  rw [MulEquiv.symm_apply_apply]
  apply Units.ext
  apply Matrix.ext
  intro i j
  change residue _ (ι (Z i j)) =
    algebraMap (res (Place.fin v).Completion) (res (Place.fin w).Completion) (residue _ (Z i j))
  exact (ResidueField.algebraMap_residue (Z i j)).symm

/-- Apply the residue Shintani norm to the genuine integral matrices at
a specified place lying above the chosen base finite place. -/
def finitePlaceAboveResidueShintaniNorm (n : ℕ) :
    finitePlaceIntegralSubgroup n w →
      ConjClasses (GeneralLinearGroup (Fin n) (res (Place.fin v).Completion)) :=
  letI := Place.mapAlgebra (algebraMap F E) hw
  finitePlaceIntegralShintaniNorm v w n

theorem finitePlaceAboveResidueShintaniNorm_surjective (n : ℕ) :
    Function.Surjective (finitePlaceAboveResidueShintaniNorm hw n) := by
  let := Place.mapAlgebra (algebraMap F E) hw
  exact finitePlaceIntegralShintaniNorm_surjective v w n

end TruthMines.Core.NumberTheory.Automorphic.Shintani
