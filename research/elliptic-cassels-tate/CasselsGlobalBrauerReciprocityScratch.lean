import CasselsGlobalBrauerCyclicPresentationScratch
import CasselsFiniteBrauerPrincipalLocalizationScratch
import CasselsArchBrauerPrincipalLocalizationScratch
import CasselsCyclicScalarSurjectiveScratch

set_option autoImplicit false
noncomputable section

namespace CasselsGlobalBrauerReciprocityScratch

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.CFT TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Arith.Place.Infinity TruthMines.Core.NumberTheory.Transcendence
open CasselsGlobalBrauerCyclicPresentationScratch CasselsRelativeLocalCharacterScratch
open CasselsCyclicScalarSurjectiveScratch CasselsFiniteTateCharacterScratch
open CasselsCanonicalBrauerKernelScratch CasselsH2ActualGaloisTowerScratch
open CasselsDirectFiniteBrauerInvariantScratch CasselsFiniteBrauerPrincipalLocalizationScratch
open CasselsArchBrauerPrincipalLocalizationScratch CasselsBrauerCompletionBaseChangeScratch
open CasselsRationalHeckeReciprocityScratch CasselsRationalCircleTorsionScratch
open scoped BigOperators

open Classical in
private theorem inf_lift {D E : Type} [Field D] [NumberField D] [Field E] [NumberField E]
    (i : D →+* E) (w : NumberField.InfinitePlace D) :
    ∃ u : NumberField.InfinitePlace E, (Place.inf u).comap i = Place.inf w := by
  obtain ⟨t,ht⟩ := Place.comap_surjective i (Place.inf w)
  cases t with
  | inf u => exact ⟨u,ht⟩
  | fin t => cases ht

variable {K L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
variable (hKL : K ≤ L)

abbrev ArchLift :=
  ∀ v : NumberField.InfinitePlace K,
    {w : NumberField.InfinitePlace L // (Place.inf w).comap (inc hKL) = Place.inf v}

def chosenArchLift : ArchLift hKL := fun v =>
  ⟨(inf_lift (inc hKL) v).choose,(inf_lift (inc hKL) v).choose_spec⟩

variable [(GKrel K L).Normal]

/-- Actual arithmetic-positive local invariants of a relative Brauer
class at all places of the base. Any lift of the infinite places is
allowed. At finite places the same pointed base embedding is used
for all stages of the tower. -/
def scalarInvariantFamily (lift : ArchLift hKL)
    (x : letI := incAlg hKL; relativeH2 K L) : Place K → rationalModIntegers :=
  let aKL := incAlg hKL
  let gKL := galoisRel hKL
  fun v => match v with
  | .fin v => finiteScalarInvariant (pointAt v) hKL x
  | .inf v => archScalarInvariantAt (lift v).prop x

set_option maxHeartbeats 160000 in
/-- The actual invariant family agrees with the local principal-idèle
values of a single matched global finite character, for every finite
Galois representative and every choice of infinite lifts. -/
theorem exists_principal_comparison_all_lifts
    (x : letI := incAlg hKL; relativeH2 K L) :
    ∃ (χ : GalChar K) (a : Kˣ), ∀ (lift : ArchLift hKL) (v : Place K),
      scalarInvariantFamily hKL lift x v = (rationalComponent χ.hecke v (Idele.diag a v)).toAdd := by
  let aKL := incAlg hKL
  let gKL := galoisRel hKL
  obtain ⟨χ,c,hC⟩ := exists_cyclic_scalar_presentation hKL x
  obtain ⟨a,ha⟩ := scalarCyclicClass_surjective K χ.H (characterOnCutout χ) (characterOnCutout_injective χ) c
  let W := L ⊔ χ.H
  let hLW : L ≤ W := le_sup_left
  let hCW : χ.H ≤ W := le_sup_right
  let hKW : K ≤ W := hKL.trans hLW
  let fW : NumberField W := inferInstanceAs (NumberField ↥(L ⊔ χ.H))
  let nW : (GKrel K W).Normal := by
    change (GKrel K (L ⊔ χ.H)).Normal
    rw [GKrel_sup]
    infer_instance
  let aKW := incAlg hKW
  let aLW := incAlg hLW
  let aCW := incAlg hCW
  let tKLW := tower_inc hKL hLW
  let tKCW := tower_inc χ.le_H hCW
  let gKW := galoisRel hKW
  let gLW := IsGalois.tower_top_of_isGalois K L W
  let gCW := IsGalois.tower_top_of_isGalois K χ.H W
  let nLW := (normal_GKrel_iff hLW).mpr gLW
  let nCW := (normal_GKrel_iff hCW).mpr gCW
  let b := scalarCyclicClass K χ.H (characterOnCutout χ) a
  let IL := towerInflation K L W
  let IC := towerInflation K χ.H W
  have hEq : IC b = IL x := (congrArg IC ha).trans hC
  refine ⟨χ,a,?_⟩
  intro lift v
  cases v with
  | fin v =>
    let ι := pointAt v
    let IV := finiteScalarInvariant ι hKW
    have hc : finiteScalarInvariant ι hKL x = finiteScalarInvariant ι χ.le_H b := calc
      _ = IV (IL x) := (finiteScalarInvariant_towerInflation ι hKL hKW hLW x).symm
      _ = IV (IC b) := congrArg IV hEq.symm
      _ = _ := finiteScalarInvariant_towerInflation ι χ.le_H hKW hCW b
    have hp := finiteScalarInvariant_on_principal χ ι a
    have hP :
        finiteScalarInvariant ι χ.le_H b =
        (rationalComponent χ.hecke (Place.fin v) (Idele.diag a (Place.fin v))).toAdd := by
      let w := finPlace K ι
      have hw : w = v := finPlace_pointAt v
      change finiteScalarInvariant ι χ.le_H b =
        (rationalComponent χ.hecke (Place.fin v) (Idele.diag a (Place.fin v))).toAdd
      exact hp.trans (congrArg
        (fun s : FinPlace K => (rationalComponent χ.hecke (Place.fin s) (Idele.diag a (Place.fin s))).toAdd) hw)
    exact hc.trans hP
  | inf v =>
    let s := (lift v).val
    let hL := (lift v).prop
    obtain ⟨u,hUL⟩ := inf_lift (inc hLW) s
    let r := u.comap (inc hCW)
    let hUR : (Place.inf u).comap (inc hCW) = Place.inf r := rfl
    have hTop : (Place.inf u).comap (inc hKW) = Place.inf v :=
      (placeCompletion_comap (K := K) (C := L) (Place.inf u)).symm.trans
        ((congrArg (Place.comap (inc hKL)) hUL).trans hL)
    have hR : (Place.inf r).comap (inc χ.le_H) = Place.inf v :=
      (placeCompletion_comap (K := K) (C := χ.H) (Place.inf u)).trans hTop
    calc
      _ = archScalarInvariantAt hL x := rfl
      _ = archScalarInvariantAt hTop (IL x) :=
        (archScalarInvariant_towerInflation_at hTop hUL hL x).symm
      _ = archScalarInvariantAt hTop (IC b) := congrArg (archScalarInvariantAt hTop) hEq.symm
      _ = archScalarInvariantAt hR b := archScalarInvariant_towerInflation_at hTop hUR hR b
      _ = _ := archScalarInvariant_on_principal χ hR a

theorem exists_principal_comparison (lift : ArchLift hKL)
    (x : letI := incAlg hKL; relativeH2 K L) :
    ∃ (χ : GalChar K) (a : Kˣ), ∀ v : Place K,
      scalarInvariantFamily hKL lift x v = (rationalComponent χ.hecke v (Idele.diag a v)).toAdd := by
  obtain ⟨χ,a,h⟩ := exists_principal_comparison_all_lifts hKL x
  exact ⟨χ,a,h lift⟩

theorem scalarInvariantFamily_independent_lift (x : letI := incAlg hKL; relativeH2 K L)
    (lift₁ lift₂ : ArchLift hKL) :
    scalarInvariantFamily hKL lift₁ x = scalarInvariantFamily hKL lift₂ x := by
  obtain ⟨χ,a,h⟩ := exists_principal_comparison_all_lifts hKL x
  exact funext (fun v => (h lift₁ v).trans (h lift₂ v).symm)

theorem scalarInvariantFamily_finite_support (lift : ArchLift hKL)
    (x : letI := incAlg hKL; relativeH2 K L) :
    (Function.support (scalarInvariantFamily hKL lift x)).Finite := by
  obtain ⟨χ,a,h⟩ := exists_principal_comparison hKL lift x
  rw [funext h]
  exact rationalComponent_finite_support χ.hecke a

/-- Global Brauer reciprocity on actual finite-stage representatives:
the normalized local invariants have finite support and sum to zero. -/
theorem scalarInvariantFamily_sum_zero (lift : ArchLift hKL)
    (x : letI := incAlg hKL; relativeH2 K L) :
    (∑ᶠ v : Place K, scalarInvariantFamily hKL lift x v) = 0 := by
  obtain ⟨χ,a,h⟩ := exists_principal_comparison hKL lift x
  rw [funext h]
  exact rationalComponent_principal_sum χ.hecke a

#print axioms scalarInvariantFamily_finite_support
#print axioms scalarInvariantFamily_sum_zero

end CasselsGlobalBrauerReciprocityScratch
