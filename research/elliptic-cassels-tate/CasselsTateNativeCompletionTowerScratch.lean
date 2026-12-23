import CasselsNativeLineScalarNaturalityScratch
import CasselsRelativeBrauerCharacterLocalizationScratch

set_option autoImplicit false
noncomputable section

namespace CasselsTateNativeCompletionTowerScratch

open TruthMines.Core.NumberTheory.Arith
open CasselsWeierstrassCompletionTwistScratch CasselsBrauerCompletionBaseChangeScratch
open CasselsRelativeBrauerCharacterLocalizationScratch
open CasselsNativeLineScalarNaturalityScratch CasselsCompletionScalarInflationScratch
open CasselsH2ActualGaloisTowerScratch
open CategoryTheory Rep groupCohomology MulAction

section Projection

variable {K C : Type} [Field K] [Field C] [NumberField K] [NumberField C]
variable [Algebra K C] [IsGalois K C]
variable (w : Place C) {v : Place K} (h : w.comap (algebraMap K C) = v)

private theorem placeAutToGlobalAt_eq_val
    (s : stabilizer Gal(C/K) w) :
    letI := Place.mapAlgebra (algebraMap K C) h
    placeAutToGlobalAt w v h (Place.stabilizerEquiv h s) = s.val := by
  subst v
  let h : w.comap (algebraMap K C) = w.comap (algebraMap K C) := rfl
  letI := Place.mapAlgebra (algebraMap K C) h
  let e := Place.stabilizerEquiv h
  change (e.symm (e s)).val = s.val
  exact congrArg Subtype.val (e.symm_apply_apply s)

end Projection

section Tower

variable {K C T : Type} [Field K] [Field C] [Field T]
variable [NumberField K] [NumberField C] [NumberField T]
variable [Algebra K C] [Algebra C T] [Algebra K T] [IsScalarTower K C T]
variable [IsGalois K C] [IsGalois K T] [IsGalois C T]
variable (u : Place T)

local notation "BPlace" => topPlaceOverBase (K := K) u
local notation "MPlace" => topPlaceOverMiddle (C := C) u
local notation "hw" => placeCompletion_comap (K := K) (C := C) u

/-- The two actual upper completions form a tower over the
original number field as well as over its lower completion. -/
def nativeCompletionInclusion :
    letI := completionAlg (K := K) MPlace
    letI := completionAlg (K := K) u
    (Place.Completion MPlace) →ₐ[K] u.Completion :=
  letI := completionAlg (K := K) MPlace
  letI := completionAlg (K := K) u
  { toRingHom := Place.map (algebraMap C T) (w := u) (v := MPlace) rfl
    commutes' a := by
      change Place.map (algebraMap C T) (w := u) (v := MPlace) rfl
        (algebraMap C (Place.Completion MPlace) (algebraMap K C a)) =
        algebraMap T u.Completion (algebraMap K T a)
      rw [Place.map_algebraMap]
      exact congrArg (algebraMap T u.Completion) (IsScalarTower.algebraMap_apply K C T a).symm }

theorem nativeCompletionInclusion_commutes :
    letI := completionAlg (K := K) MPlace
    letI := completionAlg (K := K) u
    (nativeCompletionInclusion (K := K) (C := C) u).comp (completionInclusion (K := K) MPlace) =
      (completionInclusion (K := K) u).comp (IsScalarTower.toAlgHom K C T) := by
  letI := completionAlg (K := K) MPlace
  letI := completionAlg (K := K) u
  apply AlgHom.ext
  intro a
  exact Place.map_algebraMap (algebraMap C T) (v := MPlace) (w := u) rfl a

/-- The tower quotient on native decomposition stabilizers, induced
by actual restriction on the two upper completion fields. -/
def nativeTowerProjection :
    stabilizer Gal(T/K) u →* stabilizer Gal(C/K) MPlace :=
  letI := Place.mapAlgebra (algebraMap K C) hw
  letI := Place.mapAlgebra (algebraMap C T) (w := u) (v := MPlace) rfl
  letI := Place.mapAlgebra (algebraMap K T) (w := u) (v := BPlace) rfl
  letI := placeCompletion_isScalarTower (K := K) (C := C) u
  letI := Place.mapAlgebra_isGalois hw
  (Place.stabilizerEquiv hw).symm.toMonoidHom.comp
    ((AlgEquiv.restrictNormalHom (Place.Completion MPlace) : Gal(u.Completion/(Place.Completion BPlace)) →* _).comp
      (Place.stabilizerEquiv (K := K) (L := T) (w := u) (v := BPlace) rfl).toMonoidHom)

theorem nativeTowerProjection_val :
    (stabilizer Gal(C/K) MPlace).subtype.comp (nativeTowerProjection (K := K) (C := C) u) =
      (AlgEquiv.restrictNormalHom C).comp (stabilizer Gal(T/K) u).subtype := by
  letI := Place.mapAlgebra (algebraMap K C) hw
  letI := Place.mapAlgebra (algebraMap C T) (w := u) (v := MPlace) rfl
  letI := Place.mapAlgebra (algebraMap K T) (w := u) (v := BPlace) rfl
  letI := placeCompletion_isScalarTower (K := K) (C := C) u
  letI := Place.mapAlgebra_isGalois hw
  let e := Place.stabilizerEquiv (K := K) (L := T) (w := u) (v := BPlace) rfl
  let e₀ := Place.stabilizerEquiv hw
  let r := (AlgEquiv.restrictNormalHom (Place.Completion MPlace) : Gal(u.Completion/(Place.Completion BPlace)) →* _)
  apply MonoidHom.ext
  intro s
  change (e₀.symm (r (e s))).val = (AlgEquiv.restrictNormalHom C) s.val
  have hb := placeAutToGlobalAt_eq_val MPlace (v := BPlace) hw (e₀.symm (r (e s)))
  change placeAutToGlobalAt MPlace BPlace hw (e₀ (e₀.symm (r (e s)))) = _ at hb
  rw [e₀.apply_symm_apply] at hb
  have ht := placeAutToGlobalAt_eq_val u (v := BPlace) rfl s
  have hc := DFunLike.congr_fun (localAutomorphism_inflation_square (K := K) (C := C) u) (e s)
  exact hb.symm.trans (hc.trans (congrArg (AlgEquiv.restrictNormalHom C) ht))

theorem nativeCompletionInclusion_equivariant (s : stabilizer Gal(T/K) u) :
    letI := completionAlg (K := K) MPlace
    letI := completionAlg (K := K) u
    let i := nativeCompletionInclusion (K := K) (C := C) u
    i.comp (completionAutHom (K := K) MPlace (nativeTowerProjection (K := K) (C := C) u s)).toAlgHom =
      (completionAutHom (K := K) u s).toAlgHom.comp i := by
  letI := completionAlg (K := K) MPlace
  letI := completionAlg (K := K) u
  letI := Place.mapAlgebra (algebraMap K C) hw
  letI := Place.mapAlgebra (algebraMap C T) (w := u) (v := MPlace) rfl
  letI := Place.mapAlgebra (algebraMap K T) (w := u) (v := BPlace) rfl
  letI := placeCompletion_isScalarTower (K := K) (C := C) u
  letI := Place.mapAlgebra_isGalois hw
  let e := Place.stabilizerEquiv (K := K) (L := T) (w := u) (v := BPlace) rfl
  let e₀ := Place.stabilizerEquiv hw
  let r := (AlgEquiv.restrictNormalHom (Place.Completion MPlace) : Gal(u.Completion/(Place.Completion BPlace)) →* _)
  let q := nativeTowerProjection (K := K) (C := C) u
  apply AlgHom.ext
  intro z
  change algebraMap (Place.Completion MPlace) u.Completion
      (completionAutHom (K := K) MPlace (q s) z) =
    completionAutHom (K := K) u s (algebraMap (Place.Completion MPlace) u.Completion z)
  have hL : completionAutHom (K := K) MPlace (q s) z = e₀ (q s) z :=
    (Place.stabilizerEquiv_apply hw (q s) z).symm
  have hU : completionAutHom (K := K) u s (algebraMap (Place.Completion MPlace) u.Completion z) =
      e s (algebraMap (Place.Completion MPlace) u.Completion z) :=
    (Place.stabilizerEquiv_apply rfl s (algebraMap (Place.Completion MPlace) u.Completion z)).symm
  rw [hL,hU]
  have hq : e₀ (q s) = r (e s) := e₀.apply_symm_apply _
  rw [hq]
  exact (e s).restrictNormal_commutes (Place.Completion MPlace) z

/-- Scalar inflation on the actual native decomposition cohomology. -/
def nativeTowerScalarInflation :
    placeScalarSource (K := K) (w := MPlace) ⟶ placeScalarSource (K := K) (w := u) :=
  letI := completionAlg (K := K) MPlace
  letI := completionAlg (K := K) u
  let q := nativeTowerProjection (K := K) (C := C) u
  let i := nativeCompletionInclusion (K := K) (C := C) u
  groupCohomology.map q (scalarOnCover (completionAutHom (K := K) MPlace)
    (completionAutHom (K := K) u) q i (nativeCompletionInclusion_equivariant (K := K) (C := C) u)) 2

/-- Native scalar inflation is ordinary relative Brauer inflation
after transporting along the two actual completion stabilizers. -/
theorem nativeScalarTransport_tower :
    letI := Place.mapAlgebra (algebraMap K C) hw
    letI := Place.mapAlgebra (algebraMap C T) (w := u) (v := MPlace) rfl
    letI := Place.mapAlgebra (algebraMap K T) (w := u) (v := BPlace) rfl
    letI := placeCompletion_isScalarTower (K := K) (C := C) u
    letI := Place.mapAlgebra_isGalois hw
    nativeTowerScalarInflation (K := K) (C := C) u ≫
      (completionScalarTransport (K := K) (v := BPlace) (w := u) rfl).hom =
      (completionScalarTransport hw).hom ≫
        towerInflation (Place.Completion BPlace) (Place.Completion MPlace) u.Completion := by
  letI := Place.mapAlgebra (algebraMap K C) hw
  letI := Place.mapAlgebra (algebraMap C T) (w := u) (v := MPlace) rfl
  letI := Place.mapAlgebra (algebraMap K T) (w := u) (v := BPlace) rfl
  letI := placeCompletion_isScalarTower (K := K) (C := C) u
  letI := Place.mapAlgebra_isGalois hw
  unfold nativeTowerScalarInflation completionScalarTransport
  change groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2 =
    groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2
  rw [← groupCohomology.map_comp,← groupCohomology.map_comp]
  apply groupCohomology.map_congr
  · apply MonoidHom.ext
    intro s
    let e := Place.stabilizerEquiv (K := K) (L := T) (w := u) (v := BPlace) rfl
    let e₀ := Place.stabilizerEquiv hw
    let r := (AlgEquiv.restrictNormalHom (Place.Completion MPlace) : Gal(u.Completion/(Place.Completion BPlace)) →* _)
    change e₀.symm (r (e (e.symm s))) = e₀.symm (r s)
    rw [e.apply_symm_apply]
  · apply LinearMap.ext
    intro a
    rfl

#print axioms nativeCompletionInclusion_commutes
#print axioms nativeTowerProjection_val
#print axioms nativeCompletionInclusion_equivariant
#print axioms nativeScalarTransport_tower

end Tower

end CasselsTateNativeCompletionTowerScratch
