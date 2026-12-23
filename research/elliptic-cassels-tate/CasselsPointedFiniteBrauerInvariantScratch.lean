import CasselsPadicRelativeModelInvariantScratch
import CasselsRelativeBrauerSemilinearScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPointedFiniteBrauerInvariantScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Transcendence
open CasselsRelativeBrauerSemilinearScratch CasselsRelativeLocalCharacterScratch
open CasselsFiniteNativeGlueScratch CasselsAbsoluteH2ClosureModelScratch
open CasselsPAdicAbsoluteBrauerExistenceScratch CasselsCanonicalPadicBrauerInvariantScratch
open CasselsRationalCircleTorsionScratch CasselsPadicRelativeModelInvariantScratch
open CategoryTheory groupCohomology

variable {K C : IntermediateField ℚ ℂ} [NumberField K] [NumberField C]
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) (h : K ≤ C)
variable [(GKrel K C).Normal]

local notation "F" => localField K ι
local notation "E" => localField C ι
local notation "v" => finPlace K ι
local notation "w" => finPlace C ι

set_option maxHeartbeats 35000 in
theorem pointed_isGalois :
    letI := inclusionAlgebra (localField_monotone ι h)
    IsGalois F E := by
  let B := (Place.fin v).Completion
  let T := (Place.fin w).Completion
  letI : Algebra K C := incAlg h
  letI : IsGalois K C := galoisRel h
  letI : Algebra B T := (Place.mapAlgebra (inc h) (completionsOver ι h)).toAlgebra
  have hB : IsGalois B T := Place.mapAlgebra_isGalois (K := K) (L := C) (completionsOver ι h)
  letI := inclusionAlgebra (localField_monotone ι h)
  let r : B ≃+* F := (completionEquiv K ι).toRingEquiv
  let t : T ≃+* E := (completionEquiv C ι).toRingEquiv
  have ht (x : B) : t (algebraMap B T x) = algebraMap F E (r x) :=
    completionEquiv_commutes ι h x
  exact @isGalois_of_semilinear B T F E _ _ _ _ _ _ r t ht hB

#print axioms pointed_isGalois

abbrev completionRelativeSource :=
  letI := Place.mapAlgebra (inc h) (completionsOver ι h)
  relativeH2 (Place.fin v).Completion (Place.fin w).Completion

set_option maxHeartbeats 60000 in
/-- The normalized invariant of an actual finite-completion Brauer
class, by arithmetic Frobenius and the true p-adic field model. -/
def pointedCompletionInvariant :
    completionRelativeSource ι h →+ rationalModIntegers :=
  letI := Place.mapAlgebra (inc h) (completionsOver ι h)
  letI := inclusionAlgebra (localField_monotone ι h)
  letI : CharZero F := Local.charZero p F
  letI : Finite (res ℚ_[p]) := Nat.finite_of_card_ne_zero
    ((card_res_qp p).trans_ne (Fact.out : p.Prime).ne_zero)
  letI : Finite (res F) := Module.finite_of_finite (res ℚ_[p])
  (finiteModelInvariant p F E (localField_monotone ι h) (pointed_isGalois ι h)).comp
    (pointedRelativeH2Iso ι h).hom.hom.toAddMonoidHom

#print axioms pointedCompletionInvariant

end CasselsPointedFiniteBrauerInvariantScratch
