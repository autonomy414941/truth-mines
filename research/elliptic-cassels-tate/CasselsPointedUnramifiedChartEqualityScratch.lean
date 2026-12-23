import CasselsRawPadicChartRepresentativeScratch
import CasselsBrauerGlobalAuxiliaryScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPointedUnramifiedChartEqualityScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local TruthMines.Core.NumberTheory.Arith.CFT
open TruthMines.Core.NumberTheory.Transcendence
open CasselsRelativeBrauerSemilinearScratch CasselsPointedFiniteBrauerInvariantScratch
open CasselsPAdicCanonicalComparisonStageScratch CasselsUnramifiedResidueLiftsScratch
open CasselsUnramifiedTowersScratch CasselsUnramifiedStageDegreesScratch
open CasselsPAdicBarInvariantValueScratch CasselsPAdicRelativeInflationImagesScratch
open CasselsRawPadicChartRepresentativeScratch CasselsSimultaneousGlobalSplittingScratch
open MulAction

variable {K E : IntermediateField ℚ ℂ} [NumberField K] [NumberField E]
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p) (h : K ≤ E)
variable [(GKrel K E).Normal]

local notation "F" => localField K ι
local notation "T" => localField E ι
local notation "v" => Place.fin (finPlace K ι)
local notation "w" => Place.fin (finPlace E ι)
local notation "B" => Place.Completion v
local notation "H" => Place.Completion w
local notation "incLocal" => localField_monotone ι h

set_option maxHeartbeats 70000 in
/-- The pointed model has the actual local extension degree, not
only the same characteristic or residue field. -/
theorem pointedDegree_eq_relDeg :
    relativeDegree p F T incLocal = (w).relDeg (inc h) := by
  let aKE : Algebra K E := incAlg h
  let gKE : IsGalois K E := galoisRel h
  let aBH : Algebra B H := (Place.mapAlgebra (inc h) (completionsOver ι h)).toAlgebra
  let aFT : Algebra F T := (inclusionAlgebra incLocal).toAlgebra
  let gFT : IsGalois F T := pointed_isGalois ι h
  let tFT : IsScalarTower ℚ_[p] F T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let fFT : FiniteDimensional F T := FiniteDimensional.right ℚ_[p] F T
  let e : Gal(H/B) ≃* Gal(T/F) :=
    semilinearAutEquiv (completionEquiv K ι).toRingEquiv (completionEquiv E ι).toRingEquiv
      (completionEquiv_commutes ι h)
  let s : stabilizer Gal(E/K) w ≃* Gal(H/B) := Place.stabilizerEquiv (completionsOver ι h)
  change Module.finrank F T = (Place.fin (finPlace E ι)).relDeg (inc h)
  rw [← IsGalois.card_aut_eq_finrank F T,← Nat.card_congr (s.trans e).toEquiv,Place.card_stabilizer]
  rfl

/-- At an unramified upper place the pointed local field equals its
canonical degree-matched unramified chart as an intermediate field
inside the same algebraic closure. -/
theorem unramified_pointed_eq_chart (he : (finPlace E ι).relE (inc h) = 1) :
    comparisonChart F T incLocal = T := by
  let R := comparisonResidueStage p F T incLocal
  let d := relativeDegree p F T incLocal
  let U : QStage p := comparisonChart F T incLocal
  let hFU : F ≤ U := le_sup_left
  have hd : d = (finPlace E ι).relF (inc h) := by
    rw [show d = relativeDegree p F T incLocal from rfl,pointedDegree_eq_relDeg ι h,
      FinPlace.relDeg_fin (inc h) (finPlace E ι),he,one_mul]
  letI : NeZero d := ⟨(relativeDegree_pos p F T incLocal).ne'⟩
  let u : FrobPoint := ⟨⟨p,Fact.out⟩,ι⟩
  have hdu : d ∣ u.residueDegree h := hd.dvd
  have hUT : U ≤ T := unramifiedChart_le_of_residueDegree_dvd h u d hdu
  let aFU : Algebra F U := (inclusionAlgebra hFU).toAlgebra
  let aFT : Algebra F T := (inclusionAlgebra incLocal).toAlgebra
  let tFU : IsScalarTower ℚ_[p] F U := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let tFT : IsScalarTower ℚ_[p] F T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let fU : FiniteDimensional ℚ_[p] U := finiteDimensional_lift_ambient p F R
  have hu : Module.finrank F U = d :=
    lift_degree_from_residue_rank p F R d (residueStageFor_finrank p F d)
  apply IntermediateField.eq_of_le_of_finrank_eq hUT
  rw [← Module.finrank_mul_finrank ℚ_[p] F U,← Module.finrank_mul_finrank ℚ_[p] F T,hu]

#print axioms pointedDegree_eq_relDeg
#print axioms unramified_pointed_eq_chart

end CasselsPointedUnramifiedChartEqualityScratch
