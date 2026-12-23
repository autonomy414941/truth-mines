import CasselsBrauerCompletionBaseChangeScratch
import CasselsModelBrauerChartTowerScratch
import CasselsSemilinearBrauerTowersScratch
import CasselsBrauerGlobalAuxiliaryScratch

set_option autoImplicit false
noncomputable section

namespace CasselsPointedBrauerTowerScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Transcendence
open CasselsUnramifiedResidueLiftsScratch CasselsUnramifiedTowersScratch
open CasselsRelativeBrauerSemilinearScratch CasselsSemilinearBrauerTowersScratch
open CasselsBrauerCompletionBaseChangeScratch CasselsModelBrauerChartTowerScratch
open CasselsPointedFiniteBrauerInvariantScratch CasselsPAdicCanonicalComparisonStageScratch
open CasselsPAdicAbsoluteUnramifiedCoverScratch CasselsAbsoluteH2ClosureModelScratch
open CasselsSimultaneousGlobalSplittingScratch CasselsRelativeLocalCharacterScratch
open CasselsH2ActualGaloisTowerScratch
open CategoryTheory groupCohomology

variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

abbrev pointedPlace (K : IntermediateField ℚ ℂ) [NumberField K] : Place K :=
  Place.fin (finPlace K ι)

section Chart

variable {K L C : IntermediateField ℚ ℂ} [NumberField K] [NumberField L] [NumberField C]
variable (hKL : K ≤ L) (hKC : K ≤ C)

theorem canonical_pointed_chart_le (hd :
    relativeDegree p (localField K ι) (localField L ι) (localField_monotone ι hKL) ∣
      (finPlace C ι).relF (inc hKC)) :
    localField K ι ⊔ residueLift p (comparisonResidueStage p (localField K ι) (localField L ι)
       (localField_monotone ι hKL)) ≤ localField C ι := by
  let u : FrobPoint := ⟨⟨p,Fact.out⟩,ι⟩
  let F := localField K ι
  let L₀ := localField L ι
  let h := localField_monotone ι hKL
  let n := relativeDegree p F L₀ h
  letI : NeZero n := ⟨(relativeDegree_pos p F L₀ h).ne'⟩
  exact unramifiedChart_le_of_residueDegree_dvd hKC u n hd

end Chart

section Tower

variable {K L C W : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable [NumberField C] [NumberField W]
variable (hKL : K ≤ L) (hKC : K ≤ C) (hKW : K ≤ W) (hLW : L ≤ W) (hCW : C ≤ W)

local notation "F" => localField K ι
local notation "L₀" => localField L ι
local notation "C₀" => localField C ι
local notation "W₀" => localField W ι

theorem pointed_completionTowerAux
    {C' : IntermediateField ℚ ℂ} [NumberField C'] (hKC' : K ≤ C') (hC'W : C' ≤ W) :
    letI := Place.mapAlgebra (inc hKC') (completionsOver ι hKC')
    letI := Place.mapAlgebra (inc hC'W) (completionsOver ι hC'W)
    letI := Place.mapAlgebra (inc hKW) (completionsOver ι hKW)
    IsScalarTower (pointedPlace ι K).Completion (pointedPlace ι C').Completion
      (pointedPlace ι W).Completion := by
  let v := pointedPlace ι K
  let w := pointedPlace ι C'
  let u := pointedPlace ι W
  let := Place.mapAlgebra (inc hKC') (completionsOver ι hKC')
  let := Place.mapAlgebra (inc hC'W) (completionsOver ι hC'W)
  let := Place.mapAlgebra (inc hKW) (completionsOver ι hKW)
  change IsScalarTower v.Completion w.Completion u.Completion
  let f := inc hKC'
  let g := inc hC'W
  let h₁ : w.comap f = v := completionsOver ι hKC'
  let h₂ : u.comap g = w := completionsOver ι hC'W
  have he : g.comp f = inc hKW := RingHom.ext (fun _ => rfl)
  have hh : Place.map (inc hKW) (completionsOver ι hKW) =
      (Place.map g h₂).comp (Place.map f h₁) := by
    calc
      _ = Place.map (g.comp f) (Place.comap_comp_eq h₁ h₂) := by
        apply Place.continuous_ringHom_ext (Place.continuous_map ..) (Place.continuous_map ..)
        intro a
        rw [Place.map_algebraMap,Place.map_algebraMap,he]
      _ = _ := Place.map_comp f g h₁ h₂
  exact IsScalarTower.of_algebraMap_eq (RingHom.congr_fun hh)

section PointedMaps

variable {B M U : IntermediateField ℚ ℂ}
variable [NumberField B] [NumberField M] [NumberField U]

abbrev ptAlg (h : B ≤ M) : Algebra (pointedPlace ι B).Completion (pointedPlace ι M).Completion :=
  (Place.mapAlgebra (inc h) (completionsOver ι h)).toAlgebra

abbrev ptH2 (h : B ≤ M) : ModuleCat ℤ :=
  letI := ptAlg ι h
  relativeH2 (pointedPlace ι B).Completion (pointedPlace ι M).Completion

/-- Ordinary cochain restriction expressed on the actual completions
selected by one p-adic embedding. -/
def ptRestriction (hBM : B ≤ M) (hBU : B ≤ U) (hMU : M ≤ U) :
    ptH2 ι hBU ⟶ ptH2 ι hMU :=
  letI := ptAlg ι hBM
  letI := ptAlg ι hBU
  letI := ptAlg ι hMU
  letI := pointed_completionTowerAux ι hBU hBM hMU
  towerRestriction (pointedPlace ι B).Completion (pointedPlace ι M).Completion
    (pointedPlace ι U).Completion

variable [(GKrel B M).Normal]

/-- Ordinary cochain inflation expressed on the same actual
completions. -/
def ptInflation (hBM : B ≤ M) (hBU : B ≤ U) (hMU : M ≤ U) :
    ptH2 ι hBM ⟶ ptH2 ι hBU :=
  letI := ptAlg ι hBM
  letI := ptAlg ι hBU
  letI := ptAlg ι hMU
  letI := pointed_completionTowerAux ι hBU hBM hMU
  letI : Algebra B M := incAlg hBM
  letI : IsGalois B M := galoisRel hBM
  letI := Place.mapAlgebra_isGalois (completionsOver ι hBM)
  towerInflation (pointedPlace ι B).Completion (pointedPlace ι M).Completion
    (pointedPlace ι U).Completion

abbrev ptStage (h : B ≤ M) : FiniteGaloisIntermediateField (localField B ι) (Qpbar p) :=
  givenModelStage p (localField B ι) (localField M ι)
    (localField_monotone ι h) (pointed_isGalois ι h)

def ptCohomIso (h : B ≤ M) :
    ptH2 ι h ≅ relativeH2 (localField B ι) (ptStage ι h) :=
  pointedRelativeH2Iso ι h

section IntermediateTower

variable {T Ω : Type} [Field T] [Field Ω] [Algebra T Ω]
variable {E₁ E₂ E₃ : IntermediateField T Ω}

private abbrev intermediateAlg (h : E₁ ≤ E₂) : Algebra E₁ E₂ :=
  (IntermediateField.inclusion h).toRingHom.toAlgebra

private theorem intermediateAlg_tower (h₁ : E₁ ≤ E₂) (h₂ : E₂ ≤ E₃) (h₃ : E₁ ≤ E₃) :
    letI := intermediateAlg h₁
    letI := intermediateAlg h₂
    letI := intermediateAlg h₃
    IsScalarTower E₁ E₂ E₃ := by
  let := intermediateAlg h₁
  let := intermediateAlg h₂
  let := intermediateAlg h₃
  exact IsScalarTower.of_algebraMap_eq (fun x => Subtype.ext (show x.val = x.val from rfl))

end IntermediateTower

abbrev modelAlg (h : B ≤ M) : Algebra (localField B ι) (localField M ι) :=
  intermediateAlg (localField_monotone ι h)

abbrev modelH2 (h : B ≤ M) : ModuleCat ℤ :=
  letI := modelAlg ι h
  relativeH2 (localField B ι) (localField M ι)

theorem modelTower (hBM : B ≤ M) (hBU : B ≤ U) (hMU : M ≤ U) :
    letI := modelAlg ι hBM
    letI := modelAlg ι hBU
    letI := modelAlg ι hMU
    IsScalarTower (localField B ι) (localField M ι) (localField U ι) :=
  intermediateAlg_tower (localField_monotone ι hBM) (localField_monotone ι hMU)
    (localField_monotone ι hBU)

def modelCohomIso (h : B ≤ M) : ptH2 ι h ≅ modelH2 ι h := pointedRelativeH2Iso ι h

def ptModelInflation (hBM : B ≤ M) (hBU : B ≤ U) (hMU : M ≤ U) :
    modelH2 ι hBM ⟶ modelH2 ι hBU :=
  letI : Algebra (localField B ι) (localField M ι) := modelAlg ι hBM
  letI : Algebra (localField B ι) (localField U ι) := modelAlg ι hBU
  letI : Algebra (localField M ι) (localField U ι) := modelAlg ι hMU
  letI := modelTower ι hBM hBU hMU
  letI : IsGalois (localField B ι) (localField M ι) := pointed_isGalois ι hBM
  towerInflation (localField B ι) (localField M ι) (localField U ι)

def ptModelRestriction (hBM : B ≤ M) (hBU : B ≤ U) (hMU : M ≤ U) :
    modelH2 ι hBU ⟶ modelH2 ι hMU :=
  letI : Algebra (localField B ι) (localField M ι) := modelAlg ι hBM
  letI : Algebra (localField B ι) (localField U ι) := modelAlg ι hBU
  letI : Algebra (localField M ι) (localField U ι) := modelAlg ι hMU
  letI := modelTower ι hBM hBU hMU
  towerRestriction (localField B ι) (localField M ι) (localField U ι)

set_option maxHeartbeats 230000 in
theorem ptInflation_commutes (hBM : B ≤ M) (hBU : B ≤ U) (hMU : M ≤ U) :
    ptInflation ι hBM hBU hMU ≫ (modelCohomIso ι hBU).hom =
      (modelCohomIso ι hBM).hom ≫ ptModelInflation ι hBM hBU hMU := by
  let bT := (pointedPlace ι B).Completion
  let mT := (pointedPlace ι M).Completion
  let uT := (pointedPlace ι U).Completion
  let bF := localField B ι
  let mF := localField M ι
  let uF := localField U ι
  letI : Algebra bT mT := ptAlg ι hBM
  letI : Algebra bT uT := ptAlg ι hBU
  letI : Algebra mT uT := ptAlg ι hMU
  letI : IsScalarTower bT mT uT := pointed_completionTowerAux ι hBU hBM hMU
  letI : Algebra B M := incAlg hBM
  letI : IsGalois B M := galoisRel hBM
  letI : IsGalois bT mT := Place.mapAlgebra_isGalois (completionsOver ι hBM)
  letI : Algebra bF mF := modelAlg ι hBM
  letI : Algebra bF uF := modelAlg ι hBU
  letI : Algebra mF uF := modelAlg ι hMU
  letI : IsScalarTower bF mF uF := modelTower ι hBM hBU hMU
  letI : IsGalois bF mF := pointed_isGalois ι hBM
  let bE : bT ≃+* bF := (completionEquiv B ι).toRingEquiv
  let mE : mT ≃+* mF := (completionEquiv M ι).toRingEquiv
  let uE : uT ≃+* uF := (completionEquiv U ι).toRingEquiv
  have hb (z : bT) : mE (algebraMap bT mT z) = algebraMap bF mF (bE z) :=
    completionEquiv_commutes ι hBM z
  have hu (z : bT) : uE (algebraMap bT uT z) = algebraMap bF uF (bE z) :=
    completionEquiv_commutes ι hBU z
  have hm (z : mT) : uE (algebraMap mT uT z) = algebraMap mF uF (mE z) :=
    completionEquiv_commutes ι hMU z
  have e₀ : (modelCohomIso ι hBM).hom = (relativeH2SemilinearIso bE mE hb).hom := rfl
  have e₁ : (modelCohomIso ι hBU).hom = (relativeH2SemilinearIso bE uE hu).hom := rfl
  have e₂ : ptInflation ι hBM hBU hMU = towerInflation bT mT uT := rfl
  have e₃ : ptModelInflation ι hBM hBU hMU = towerInflation bF mF uF := rfl
  rw [e₀,e₁,e₂,e₃]
  exact semilinear_inflation bE mE uE hb hu hm

end PointedMaps
end Tower

#print axioms ptInflation_commutes

end CasselsPointedBrauerTowerScratch
