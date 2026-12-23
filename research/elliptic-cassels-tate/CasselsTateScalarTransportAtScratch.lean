import CasselsTateNativeCompletionTowerScratch

set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section

namespace CasselsTateScalarTransportAtScratch

open TruthMines.Core.NumberTheory.Arith
open CasselsBrauerCompletionBaseChangeScratch CasselsTateNativeCompletionTowerScratch
open CasselsCompletionScalarInflationScratch CasselsRelativeLocalCharacterScratch
open CasselsH2ActualGaloisTowerScratch CategoryTheory

variable {K C T : Type} [Field K] [Field C] [Field T] [NumberField K] [NumberField C] [NumberField T]
variable [Algebra K C] [Algebra C T] [Algebra K T] [IsScalarTower K C T]
variable [IsGalois K C] [IsGalois K T] [IsGalois C T]

variable {v : Place K} {w : Place C} {u : Place T}

/-- Native cohomological inflation for any names of the places above
one another, along the original actual completion inclusion. -/
def nativeTowerInflationAt (h : u.comap (algebraMap C T) = w) :
    placeScalarSource (K := K) (w := w) ⟶ placeScalarSource (K := K) (w := u) :=
  eqToHom (congrArg (fun u₀ => placeScalarSource (K := K) (w := u₀)) h.symm) ≫
    nativeTowerScalarInflation (K := K) (C := C) (T := T) u


set_option maxHeartbeats 230000 in
set_option backward.isDefEq.respectTransparency false in
/-- The two transports identify native inflation with ordinary
relative inflation on the actual named completion tower. -/
theorem nativeTowerTransportAt (hvu : u.comap (algebraMap K T) = v)
    (hwu : u.comap (algebraMap C T) = w)
    (hvw : w.comap (algebraMap K C) = v) :
    letI := Place.mapAlgebra (algebraMap K C) hvw
    letI := Place.mapAlgebra (algebraMap C T) hwu
    letI := Place.mapAlgebra (algebraMap K T) hvu
    letI := placeCompletion_isScalarTowerAt (K := K) (C := C) u v w hvu hwu hvw
    letI := Place.mapAlgebra_isGalois hvw
    nativeTowerInflationAt (K := K) hwu ≫ (completionScalarTransport hvu).hom =
      (completionScalarTransport hvw).hom ≫ towerInflation v.Completion w.Completion u.Completion := by
  cases hvu
  cases hwu
  simp only [nativeTowerInflationAt,eqToHom_refl,Category.id_comp]
  let B := topPlaceOverBase (K := K) u
  let M := topPlaceOverMiddle (C := C) u
  have h : M.comap (algebraMap K C) = B := placeCompletion_comap (K := K) (C := C) u
  letI := Place.mapAlgebra (algebraMap K C) h
  letI := Place.mapAlgebra (algebraMap C T) (w := u) (v := M) rfl
  letI := Place.mapAlgebra (algebraMap K T) (w := u) (v := B) rfl
  letI := placeCompletion_isScalarTower (K := K) (C := C) u
  letI := Place.mapAlgebra_isGalois h
  unfold nativeTowerScalarInflation completionScalarTransport
  change groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2 =
    groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2
  rw [← groupCohomology.map_comp,← groupCohomology.map_comp]
  apply groupCohomology.map_congr
  · apply MonoidHom.ext
    intro s
    let e := Place.stabilizerEquiv (K := K) (L := T) (w := u) (v := B) rfl
    let e₀ := Place.stabilizerEquiv h
    let r := (AlgEquiv.restrictNormalHom (Place.Completion M) : Gal(u.Completion/(Place.Completion B)) →* _)
    change e₀.symm (r (e (e.symm s))) = e₀.symm (r s)
    rw [e.apply_symm_apply]
  · apply LinearMap.ext
    intro a
    rfl

#print axioms nativeTowerTransportAt

end CasselsTateScalarTransportAtScratch
