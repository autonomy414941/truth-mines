import CasselsCanonicalBrauerKernelScratch
import CasselsUnramifiedFrobeniusGeneratorScratch
import CasselsPAdicUnramifiedClassPullbackScratch

set_option autoImplicit false
noncomputable section

namespace CasselsFiniteModelUnramifiedBocksteinScratch

open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Transcendence
open CasselsCanonicalBrauerKernelScratch CasselsPadicRelativeModelInvariantScratch
open CasselsCanonicalPadicBrauerInvariantScratch CasselsPAdicAbsoluteInvariantGlueScratch
open CasselsPAdicUnramifiedClassPullbackScratch CasselsUnramifiedFrobeniusGeneratorScratch
open CasselsPAdicBarInvariantValueScratch CasselsPAdicLiftBarOrderScratch CasselsUnramifiedTowersScratch
open CasselsUnramifiedResidueLiftsScratch CasselsRelativeLocalCharacterScratch
open CasselsBrauerBocksteinScratch CasselsFiniteTateCharacterScratch CasselsRationalCircleTorsionScratch
open CasselsFiniteCharacterBrauerScratch CasselsPAdicRelativeInflationImagesScratch

variable (p : ℕ) [Fact p.Prime] (F : QStage p) [FiniteDimensional ℚ_[p] F]
variable [CharZero F] [Finite (res F)]

def baseUnit (π : integers F) (hπ : Irreducible π) : Fˣ :=
  Units.mk0 (π : F) (fun hz => hπ.ne_zero (Subtype.ext hz))

abbrev unramifiedRawStage (n : ℕ+) : QStage p := F ⊔ residueLift p (unramifiedResidue p F n)

def rawRestrictionAut (T : QStage p) (hFT : F ≤ T)
    (hG : letI := inclusionAlgebra hFT; IsGalois F T) (s : F.fixingSubgroup) :
    letI := inclusionAlgebra hFT
    Gal(T/F) := by
  let a := inclusionAlgebra hFT
  let E : IntermediateField F (Qpbar p) := IntermediateField.extendScalars hFT
  let gE : IsGalois F E := hG
  exact (F.fixingSubgroupEquiv s).restrictNormal E

theorem rawRestrictionAut_val (T : QStage p) (hFT : F ≤ T)
    (hG : letI := inclusionAlgebra hFT; IsGalois F T) (s : F.fixingSubgroup) (x : T) :
    ((rawRestrictionAut p F T hFT hG s x : T) : Qpbar p) = s.val x := by
  let a := inclusionAlgebra hFT
  let E : IntermediateField F (Qpbar p) := IntermediateField.extendScalars hFT
  let gE : IsGalois F E := hG
  exact (F.fixingSubgroupEquiv s).restrictNormal_commutes E x

section OnChart

variable (n : ℕ+) (π : integers F) (hπ : Irreducible π) (s : F.fixingSubgroup)
variable (hs : IsGeoFrob s.val (localResCard F))

local notation "R" => unramifiedResidue p F n
local notation "U" => relativeResidueLiftStage p F (R)

include hs in
private theorem canonical_on_chart
    (ψ : Gal(U/F) →* qbarˣ) :
    let T := unramifiedRawStage p F n
    let fT : FiniteDimensional ℚ_[p] T := finiteDimensional_lift_ambient p F (R)
    let fU : FiniteDimensional F U := relativeLift_finiteDimensional p F (R)
    let gU : IsGalois F U := relativeResidueLiftStage_isGalois p F (R)
    finiteModelInvariant p F T le_sup_left gU (scalarCyclicClass F U ψ (baseUnit p F π hπ)) =
      (finiteRationalCharacter ψ (arithmeticLiftGenerator p F (R) s)).toAdd := by
  let T := unramifiedRawStage p F n
  let fT : FiniteDimensional ℚ_[p] T := finiteDimensional_lift_ambient p F (R)
  let fU : FiniteDimensional F U := relativeLift_finiteDimensional p F (R)
  let gU : IsGalois F U := relativeResidueLiftStage_isGalois p F (R)
  refine (canonicalPadicBrauerInvariant_of_uniformizer_character p F π hπ s hs n
    (finiteRationalCharacter ψ))

private theorem arithmeticLiftGenerator_eq_raw :
    arithmeticLiftGenerator p F (R) s =
      rawRestrictionAut p F (unramifiedRawStage p F n) le_sup_left
        (relativeResidueLiftStage_isGalois p F (R)) s⁻¹ := by
  change (restrictToRelativeResidueLift p F (R) (F.fixingSubgroupEquiv s))⁻¹ =
    restrictToRelativeResidueLift p F (R) (F.fixingSubgroupEquiv s⁻¹)
  rw [map_inv,map_inv]

end OnChart

/-- With the true numerical invariant, a finite unramified chart
evaluates a cyclic scalar on a uniformizer at arithmetic Frobenius.
The top field is literally the unramified chart in the same closure. -/
theorem finiteModelInvariant_uniformizer_of_eq_chart (T : QStage p) [FiniteDimensional ℚ_[p] T]
    (hFT : F ≤ T) (hG : letI := inclusionAlgebra hFT; IsGalois F T)
    (n : ℕ+) (h : T = unramifiedRawStage p F n)
    (π : integers F) (hπ : Irreducible π) (s : F.fixingSubgroup)
    (hs : IsGeoFrob s.val (localResCard F)) :
    letI := inclusionAlgebra hFT
    letI : IsScalarTower ℚ_[p] F T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI f := FiniteDimensional.right ℚ_[p] F T
    letI := hG
    ∀ ψ : Gal(T/F) →* qbarˣ,
      finiteModelInvariant p F T hFT hG (scalarCyclicClass F T ψ (baseUnit p F π hπ)) =
        (finiteRationalCharacter ψ (rawRestrictionAut p F T hFT hG s⁻¹)).toAdd := by
  subst T
  intro ψ
  rw [← arithmeticLiftGenerator_eq_raw p F n s]
  exact canonical_on_chart p F n π hπ s hs ψ

#print axioms finiteModelInvariant_uniformizer_of_eq_chart

end CasselsFiniteModelUnramifiedBocksteinScratch
