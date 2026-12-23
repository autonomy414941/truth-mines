import CasselsDirectPadicBrauerLocalizationScratch
import CasselsPointedFiniteBrauerInvariantScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPointedAutRestrictionScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Transcendence
open CasselsDirectPadicBrauerLocalizationScratch CasselsPointedFiniteBrauerInvariantScratch

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) (h : K ≤ L)
variable [(GKrel K L).Normal]

local notation "F" => localField K ι
local notation "T" => localField L ι
local notation "hFT" => localField_monotone ι h
private abbrev stage : IntermediateField F (Qpbar p) := IntermediateField.extendScalars hFT

def fixingLocal (s : localGal K ι) : (F).fixingSubgroup :=
  ⟨s.val, (fixingSubgroup_localField K ι).symm ▸ s.prop⟩

def pointedLiftAction (s : localGal K ι) :
    letI := iAlg ι h
    Gal(T/F) := by
  let aFT := iAlg ι h
  let S := stage ι h
  let n : Normal F S := (pointed_isGalois ι h).to_normal
  let g := (F).fixingSubgroupEquiv (fixingLocal ι s)
  exact g.restrictNormal S

theorem pointedLiftAction_val (s : localGal K ι) (a : T) :
    ((pointedLiftAction ι h s a : T) : Qpbar p) = (s.val : GQp p) a := by
  let aFT := iAlg ι h
  let S := stage ι h
  let n : Normal F S := (pointed_isGalois ι h).to_normal
  let g := (F).fixingSubgroupEquiv (fixingLocal ι s)
  exact g.restrictNormal_commutes S a

/-- The relative restriction of an actual local automorphism through
the completion is the restriction of its image in the absolute global
decomposition group. This identifies the two Frobenius conventions
before evaluation of the invariant. -/
theorem modelDecomposition_pointedLiftAction (s : localGal K ι) :
    letI := incAlg h
    letI := iAlg ι h
    modelDecomposition ι h (pointedLiftAction ι h s) = restrictRel h (resK K ι s) := by
  let aKL := incAlg h
  let aFT := iAlg ι h
  apply AlgEquiv.ext
  intro x
  apply (toLocal L ι).injective
  rw [modelDecomposition_commutes]
  apply Subtype.ext
  rw [pointedLiftAction_val]
  change s.val (ι (inclAlg L x)) = ι (inclAlg L (restrictRel h (resK K ι s) x))
  rw [inclAlg_restrictRel]
  exact (resQ_apply ι s.val (inclAlg L x)).symm

#print axioms modelDecomposition_pointedLiftAction

end CasselsPointedAutRestrictionScratch
