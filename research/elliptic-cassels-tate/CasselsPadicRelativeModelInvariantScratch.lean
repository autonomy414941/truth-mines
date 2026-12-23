import CasselsCanonicalPadicBrauerInvariantScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPadicRelativeModelInvariantScratch

open TruthMines.Core.NumberTheory.Arith.Local
open CasselsUnramifiedResidueLiftsScratch CasselsFiniteNativeGlueScratch
open CasselsPAdicAbsoluteBrauerExistenceScratch CasselsAbsoluteH2ClosureModelScratch
open CasselsRelativeLocalCharacterScratch CasselsCanonicalPadicBrauerInvariantScratch
open CasselsRationalCircleTorsionScratch

variable (p : ℕ) [Fact p.Prime] (F E : QStage p)
variable [FiniteDimensional ℚ_[p] F] [FiniteDimensional ℚ_[p] E]
variable (h : F ≤ E)

def finiteModelStage
    (hG : letI := inclusionAlgebra h; IsGalois F E) : FiniteGaloisIntermediateField F (Qpbar p) :=
  letI := inclusionAlgebra h
  letI : IsScalarTower ℚ_[p] F E := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  letI : FiniteDimensional F E := FiniteDimensional.right ℚ_[p] F E
  { toIntermediateField := IntermediateField.extendScalars h
    finiteDimensional := inferInstanceAs (FiniteDimensional F E)
    isGalois := hG }

variable [CharZero F] [Finite (res F)]

/-- Inflation from the genuine finite local extension expressed
in the canonical algebraic closure of its lower pointed field. -/
def finiteModelInflation (hG : letI := inclusionAlgebra h; IsGalois F E) :
    letI := inclusionAlgebra h
    relativeH2 F E →ₗ[ℤ] continuousCohomology 2 (AbsoluteUnitTop F) :=
  modelStageInflation (pAdicClosureModelComparison p F) (finiteModelStage p F E h hG)

theorem finiteModelInflation_injective (hG : letI := inclusionAlgebra h; IsGalois F E) :
    letI := inclusionAlgebra h
    Function.Injective (finiteModelInflation p F E h hG) :=
  modelStageInflation_injective (pAdicClosureModelComparison p F) (finiteModelStage p F E h hG)

def finiteModelInvariant (hG : letI := inclusionAlgebra h; IsGalois F E) :
    letI := inclusionAlgebra h
    relativeH2 F E →+ rationalModIntegers :=
  letI := inclusionAlgebra h
  (canonicalPadicBrauerInvariant p F).comp (finiteModelInflation p F E h hG).toAddMonoidHom

#print axioms finiteModelInflation_injective

end CasselsPadicRelativeModelInvariantScratch
