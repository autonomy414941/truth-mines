import CasselsFiniteBrauerCharacterReciprocityScratch
import CasselsDirectFiniteBrauerInvariantScratch
import CasselsScalarBocksteinNaturalityScratch

set_option autoImplicit false
noncomputable section

namespace CasselsFiniteBrauerPrincipalLocalizationScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Transcendence
open CasselsFiniteBrauerCharacterReciprocityScratch CasselsDirectFiniteBrauerInvariantScratch
open CasselsScalarBocksteinNaturalityScratch CasselsCanonicalBrauerKernelScratch
open CasselsFiniteTateCharacterScratch CasselsPointedUnramifiedCyclicValueScratch
open CasselsDirectPadicBrauerLocalizationScratch CasselsPointedFiniteBrauerInvariantScratch
open CasselsUnramifiedResidueLiftsScratch CasselsPadicRelativeModelInvariantScratch
open CasselsRationalHeckeReciprocityScratch CasselsRationalCircleTorsionScratch
open CasselsRelativeLocalCharacterScratch CasselsPointedCyclicBrauerKernelScratch

variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K)
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

local notation "v" => Place.fin (finPlace K ι)
local notation "B" => Place.Completion v
local notation "F" => localField K ι
local notation "T" => localField χ.H ι

private theorem directLocalization_on_scalar (a : Kˣ) :
    letI := iAlg ι χ.le_H
    letI : IsScalarTower ℚ_[p] F T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI := FiniteDimensional.right ℚ_[p] F T
    letI := pointed_isGalois ι χ.le_H
    directPadicLocalization ι χ.le_H (scalarCyclicClass K χ.H (characterOnCutout χ) a) =
      scalarCyclicClass F T (modelCutoutCharacter χ ι) (Units.map (toLocal K ι).toMonoidHom a) := by
  let aFT := iAlg ι χ.le_H
  let tFT : IsScalarTower ℚ_[p] F T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let fFT := FiniteDimensional.right ℚ_[p] F T
  let gFT := pointed_isGalois ι χ.le_H
  exact scalarCyclicClass_map (modelDecomposition ι χ.le_H) (toLocal K ι) (toLocal χ.H ι)
    (fun _ => Subtype.ext rfl) (modelDecomposition_commutes ι χ.le_H)
    (characterOnCutout χ) a

/-- The local invariant of a genuinely global cyclic scalar
class equals the actual principal Hecke value at the same finite place. -/
theorem finiteScalarInvariant_on_principal (a : Kˣ) :
    finiteScalarInvariant ι χ.le_H (scalarCyclicClass K χ.H (characterOnCutout χ) a) =
      (rationalComponent χ.hecke v (Units.map (algebraMap K B).toMonoidHom a)).toAdd := by
  let aFT := iAlg ι χ.le_H
  let tFT : IsScalarTower ℚ_[p] F T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let fFT := FiniteDimensional.right ℚ_[p] F T
  let gFT := pointed_isGalois ι χ.le_H
  let cF : CharZero F := Local.charZero p F
  let fp : Finite (res ℚ_[p]) := Nat.finite_of_card_ne_zero ((card_res_qp p).trans_ne (Fact.out : p.Prime).ne_zero)
  let fF : Finite (res F) := Module.finite_of_finite (res ℚ_[p])
  let α : Bˣ := Units.map (algebraMap K B).toMonoidHom a
  let I := finiteModelInvariant p F T (localField_monotone ι χ.le_H) gFT
  let c : Fˣ → relativeH2 F T := scalarCyclicClass F T (modelCutoutCharacter χ ι)
  have ha : Units.map (completionEquiv K ι).toRingEquiv.toRingHom.toMonoidHom α =
      Units.map (toLocal K ι).toMonoidHom a := Units.ext (completionEquiv_apply K ι a.val)
  calc
    _ = I (directPadicLocalization ι χ.le_H (scalarCyclicClass K χ.H (characterOnCutout χ) a)) := rfl
    _ = I (c (Units.map (toLocal K ι).toMonoidHom a)) := congrArg I (directLocalization_on_scalar χ ι a)
    _ = pointedCyclicScalarValue χ ι α :=
      (congrArg (fun z => I (c z)) ha.symm).trans (pointedCyclicScalarValue_on_model χ ι α).symm
    _ = _ := pointedCyclicScalarValue_eq_matched ι χ α

#print axioms finiteScalarInvariant_on_principal

end CasselsFiniteBrauerPrincipalLocalizationScratch
