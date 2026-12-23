import CasselsPointedUnramifiedChartEqualityScratch
import CasselsPointedAutRestrictionScratch
import CasselsCyclicScalarSemilinearScratch
import CasselsPadicCompletionUniformizerScratch
import CasselsFiniteModelUnramifiedBocksteinScratch
import CasselsPointedCyclicBrauerKernelScratch
import CasselsRationalHeckeReciprocityScratch
import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.LFunction.ClassFieldTheory
import TruthMines.Core.NumberTheory.Arith.CFT.GalMatch
import TruthMines.Core.NumberTheory.Arith.CFT.FieldLocal

set_option autoImplicit false
noncomputable section

namespace CasselsPointedUnramifiedCyclicValueScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Transcendence
open CasselsCanonicalBrauerKernelScratch CasselsPointedCyclicBrauerKernelScratch
open CasselsRelativeBrauerSemilinearScratch CasselsPadicRelativeModelInvariantScratch
open CasselsPointedFiniteBrauerInvariantScratch CasselsPointedUnramifiedChartEqualityScratch
open CasselsDirectPadicBrauerLocalizationScratch CasselsCyclicScalarSemilinearScratch
open CasselsPadicCompletionUniformizerScratch CasselsFiniteModelUnramifiedBocksteinScratch
open CasselsPointedAutRestrictionScratch CasselsRationalHeckeReciprocityScratch
open CasselsFiniteTateCharacterScratch CasselsFiniteCharacterBrauerScratch
open CasselsRationalRootNormalizationScratch CasselsUnramifiedResidueLiftsScratch
open CasselsPAdicCanonicalComparisonStageScratch CasselsPAdicAbsoluteInvariantGlueScratch
open CasselsRationalCircleTorsionScratch

variable {K : IntermediateField ℚ ℂ} [NumberField K] (χ : GalChar K)
variable {p : ℕ} [Fact p.Prime] (ι : qbar →+* Qpbar p)

local notation "F" => localField K ι
local notation "T" => localField χ.H ι
local notation "v" => finPlace K ι
local notation "B" => Place.Completion (Place.fin v)
local notation "H" => Place.Completion (Place.fin (finPlace χ.H ι))
local notation "incFT" => localField_monotone ι χ.le_H
local notation "gFT" => pointed_isGalois ι χ.le_H

def modelCutoutCharacter :
    letI := iAlg ι χ.le_H
    Gal(T/F) →* qbarˣ :=
  letI := iAlg ι χ.le_H
  (characterOnCutout χ).comp (modelDecomposition ι χ.le_H)

private abbrev toModelUnit (a : Bˣ) : Fˣ :=
  Units.map (completionEquiv K ι).toRingEquiv.toRingHom.toMonoidHom a

/-- Express the same normalized completion invariant on the pointed
finite subfield, using the actual semilinear transport of the class. -/
theorem pointedCyclicScalarValue_on_model (a : Bˣ) :
    letI := iAlg ι χ.le_H
    letI : CharZero F := Local.charZero p F
    letI : Finite (res ℚ_[p]) := Nat.finite_of_card_ne_zero
      ((card_res_qp p).trans_ne (Fact.out : p.Prime).ne_zero)
    letI : Finite (res F) := Module.finite_of_finite (res ℚ_[p])
    letI : IsScalarTower ℚ_[p] F T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    letI : FiniteDimensional F T := FiniteDimensional.right ℚ_[p] F T
    letI : IsGalois F T := gFT
    pointedCyclicScalarValue χ ι a =
      finiteModelInvariant p F T incFT gFT
        (scalarCyclicClass F T (modelCutoutCharacter χ ι) (toModelUnit ι a)) := by
  let aFT := iAlg ι χ.le_H
  let aBH := (Place.mapAlgebra (inc χ.le_H) (completionsOver ι χ.le_H)).toAlgebra
  let fBH := Place.mapAlgebra_finite (inc χ.le_H) (completionsOver ι χ.le_H)
  let gBH := Place.mapAlgebra_isGalois (completionsOver ι χ.le_H)
  let cF : CharZero F := Local.charZero p F
  let fqp : Finite (res ℚ_[p]) := Nat.finite_of_card_ne_zero
    ((card_res_qp p).trans_ne (Fact.out : p.Prime).ne_zero)
  let fF : Finite (res F) := Module.finite_of_finite (res ℚ_[p])
  let tFT : IsScalarTower ℚ_[p] F T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let fFT : FiniteDimensional F T := FiniteDimensional.right ℚ_[p] F T
  let g := gFT
  let e : B ≃+* F := (completionEquiv K ι).toRingEquiv
  let E : H ≃+* T := (completionEquiv χ.H ι).toRingEquiv
  let b (z : B) : E (algebraMap B H z) = algebraMap F T (e z) := completionEquiv_commutes ι χ.le_H z
  let I := finiteModelInvariant p F T incFT gFT
  let x := scalarCyclicClass B H (pointedCutoutCharacter χ ι) a
  let y := scalarCyclicClass F T (modelCutoutCharacter χ ι) (toModelUnit ι a)
  have h : (relativeH2SemilinearIso e E b).hom x = y :=
    scalarCyclicClass_semilinear e E b (pointedCutoutCharacter χ ι) a
  calc
    _ = I ((relativeH2SemilinearIso e E b).hom x) := rfl
    _ = I y := congrArg I h

private theorem rawAut_eq_pointed (s : localGal K ι) :
    letI := iAlg ι χ.le_H
    rawRestrictionAut p F T incFT gFT (fixingLocal ι s)⁻¹ =
      pointedLiftAction ι χ.le_H s⁻¹ := by
  let aFT := iAlg ι χ.le_H
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  exact (rawRestrictionAut_val p F T incFT gFT _ x).trans
    (pointedLiftAction_val ι χ.le_H s⁻¹ x).symm

set_option maxHeartbeats 95000 in
/-- On every actual uniformizer, an unramified complex character's
cyclic Brauer invariant has exactly the matched arithmetic-Frobenius
value, not just the same unit kernel. -/
theorem pointedCyclicScalarValue_unramified_uniformizer
    (hu : χ.hecke.Unramified v) (a : Bˣ) (ha : (v).ord a = 1) :
    pointedCyclicScalarValue χ ι a =
      (rationalComponent χ.hecke (Place.fin v) a).toAdd := by
  let full : Full := TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.classFieldTheory
  let aKE := incAlg χ.le_H
  let aFT := iAlg ι χ.le_H
  let cF : CharZero F := Local.charZero p F
  let fqp : Finite (res ℚ_[p]) := Nat.finite_of_card_ne_zero
    ((card_res_qp p).trans_ne (Fact.out : p.Prime).ne_zero)
  let fF : Finite (res F) := Module.finite_of_finite (res ℚ_[p])
  let tFT : IsScalarTower ℚ_[p] F T := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let fFT : FiniteDimensional F T := FiniteDimensional.right ℚ_[p] F T
  let g := gFT
  let d := relativeDegree p F T incFT
  let n : ℕ+ := ⟨d,relativeDegree_pos p F T incFT⟩
  let π := localUniformizer ι a ha
  let hπ := localUniformizer_irreducible ι a ha
  letI : NeZero (Nat.card Gal(T/F)) := ⟨Nat.card_pos.ne'⟩
  let ψ := modelCutoutCharacter χ ι
  let I := finiteModelInvariant p F T incFT gFT
  have ha' : toModelUnit ι a = baseUnit p F π hπ := Units.ext rfl
  have hre : (finPlace χ.H ι).relE (inc χ.le_H) = 1 :=
    ((χ.match_hecke.isUnramified_iff v).2 hu).relE (comap_finPlace ι χ.le_H)
  have hT : T = unramifiedRawStage p F n := (unramified_pointed_eq_chart ι χ.le_H hre).symm
  obtain ⟨σ,hσ⟩ := exists_geoFrobAt K ι
  let s : localGal K ι := ⟨σ,hσ.1⟩
  let u := fixingLocal ι s
  have hu' : IsGeoFrob u.val (localResCard F) := hσ.2
  let τ := rawRestrictionAut p F T incFT gFT u⁻¹
  have hτ : τ = pointedLiftAction ι χ.le_H s⁻¹ := rawAut_eq_pointed χ ι s
  have h₁ : pointedCyclicScalarValue χ ι a =
      I (scalarCyclicClass F T ψ (baseUnit p F π hπ)) :=
    (pointedCyclicScalarValue_on_model χ ι a).trans
      (congrArg (fun z : Fˣ => I (scalarCyclicClass F T ψ z)) ha')
  have h₂ : I (scalarCyclicClass F T ψ (baseUnit p F π hπ)) =
      (finiteRationalCharacter ψ τ).toAdd :=
    finiteModelInvariant_uniformizer_of_eq_chart p F T incFT gFT n hT π hπ u hu' ψ
  refine h₁.trans (h₂.trans ?_)
  apply rationalRoot_injective
  apply Additive.toMul.injective
  apply Units.ext
  have hr := congrArg Units.val (rationalCharacter_root (Nat.card Gal(T/F)) ψ (finite_root_pow ψ) τ)
  have hψ : ψ τ = χ.toUnits (resK K ι s⁻¹) := calc
    _ = ψ (pointedLiftAction ι χ.le_H s⁻¹) := congrArg ψ hτ
    _ = _ := calc
      _ = characterOnCutout χ (restrictRel χ.le_H (resK K ι s⁻¹)) :=
        congrArg (characterOnCutout χ) (modelDecomposition_pointedLiftAction ι χ.le_H s⁻¹)
      _ = _ := characterOnCutout_apply χ _
  have hg : IsGeoFrobK K ι (resK K ι s⁻¹)⁻¹ := by
    rw [map_inv,inv_inv]
    exact ⟨s.val,hσ,rfl⟩
  have haH : χ.hecke.component (Place.fin v) a = χ (resK K ι s⁻¹) := by
    rw [hu.component_eq,ha,zpow_one]
    exact χ.match_hecke.euler ι hu hg
  exact hr.trans ((congrArg Units.val hψ).trans
    (haH.symm.trans (rationalComponent_root χ.hecke (Place.fin v) a).symm))

#print axioms pointedCyclicScalarValue_on_model
#print axioms pointedCyclicScalarValue_unramified_uniformizer

end CasselsPointedUnramifiedCyclicValueScratch
