import CasselsRelativeBrauerCharacterLocalizationScratch
import CasselsH2ActualGaloisTowerScratch

set_option autoImplicit false
noncomputable section

namespace CasselsBrauerCompletionBaseChangeScratch

open TruthMines.Core.NumberTheory.Arith
open CasselsRelativeBrauerCharacterLocalizationScratch CasselsRelativeBrauerDetectionScratch
open CasselsH2ActualGaloisTowerScratch CasselsRelativeLocalCharacterScratch
open CategoryTheory Rep groupCohomology MulAction

section LocalAction

variable {K W : Type} [Field K] [NumberField K] [Field W] [NumberField W]
variable [Algebra K W] [IsGalois K W]

theorem localAutomorphism_commutes (u : Place W) :
    let v := u.comap (algebraMap K W)
    letI := Place.mapAlgebra (algebraMap K W) (w := u) (v := v) rfl
    ∀ (g : Gal(u.Completion/v.Completion)) (x : W),
      algebraMap W u.Completion (placeAutToGlobal (K := K) u g x) =
        g (algebraMap W u.Completion x) := by
  let v := u.comap (algebraMap K W)
  letI := Place.mapAlgebra (algebraMap K W) (w := u) (v := v) rfl
  let e := Place.stabilizerEquiv (K := K) (L := W) (w := u) (v := v) rfl
  change ∀ (g : Gal(u.Completion/v.Completion)) (x : W), _
  intro g x
  let s := e.symm g
  change algebraMap W u.Completion (s.val x) = _
  calc
    _ = Place.map (s.val : W →+* W) (Place.stabilizer_comap s) (algebraMap W u.Completion x) :=
      (Place.map_algebraMap ..).symm
    _ = e s (algebraMap W u.Completion x) := rfl
    _ = _ := congrArg (fun b : Gal(u.Completion/v.Completion) => b (algebraMap W u.Completion x))
      (e.apply_symm_apply g)

/-- The decomposition map, transported only along the stated
equality of places, keeps the actual completion algebra. -/
def placeAutToGlobalAt (u : Place W) (v : Place K) (h : u.comap (algebraMap K W) = v) :
    letI := Place.mapAlgebra (algebraMap K W) h
    Gal(u.Completion/v.Completion) →* Gal(W/K) := by
  subst v
  exact placeAutToGlobal (K := K) u

def completionUnitCoeffAt (u : Place W) (v : Place K) (h : u.comap (algebraMap K W) = v) :
    letI := Place.mapAlgebra (algebraMap K W) h
    Rep.res (placeAutToGlobalAt u v h) (Rep.ofAlgebraAutOnUnits K W) ⟶
      Rep.ofAlgebraAutOnUnits v.Completion u.Completion := by
  subst v
  exact completionUnitCoeff (K := K) u

theorem localAutomorphismAt_commutes
    (u : Place W) (v : Place K) (h : u.comap (algebraMap K W) = v) :
    letI := Place.mapAlgebra (algebraMap K W) h
    ∀ (g : Gal(u.Completion/v.Completion)) (x : W),
      algebraMap W u.Completion (placeAutToGlobalAt u v h g x) =
        g (algebraMap W u.Completion x) := by
  subst v
  exact localAutomorphism_commutes (K := K) u

theorem completionUnitCoeffAt_val
    (u : Place W) (v : Place K) (h : u.comap (algebraMap K W) = v) :
    letI := Place.mapAlgebra (algebraMap K W) h
    ∀ (x : Additive Wˣ),
      (show Additive u.Completionˣ from (completionUnitCoeffAt u v h).hom x).toMul.val =
      algebraMap W u.Completion x.toMul.val := by
  subst v
  dsimp only
  intro x
  rfl

def relativeLocalizationAt (u : Place W) (v : Place K) (h : u.comap (algebraMap K W) = v) :
    letI := Place.mapAlgebra (algebraMap K W) h
    relativeH2 K W ⟶ relativeH2 v.Completion u.Completion :=
  letI := Place.mapAlgebra (algebraMap K W) h
  groupCohomology.map (placeAutToGlobalAt u v h) (completionUnitCoeffAt u v h) 2

theorem relativeLocalizationAt_self (u : Place W) :
    relativeLocalizationAt (K := K) u (u.comap (algebraMap K W)) rfl =
      relativeBrauerLocalization (K := K) u :=
  (relativeLocalization_eq_native_map (K := K) u).symm

end LocalAction

variable {K C W : Type} [Field K] [NumberField K] [Field C] [NumberField C]
variable [Field W] [NumberField W] [Algebra K C] [Algebra C W] [Algebra K W] [IsScalarTower K C W]
variable (u : Place W)

abbrev topPlaceOverBase := u.comap (algebraMap K W)
abbrev topPlaceOverMiddle := u.comap (algebraMap C W)

theorem placeCompletion_comap :
    (topPlaceOverMiddle (C := C) u).comap (algebraMap K C) = topPlaceOverBase (K := K) u := by
  change (u.comap (algebraMap C W)).comap (algebraMap K C) = u.comap (algebraMap K W)
  have h : (algebraMap C W).comp (algebraMap K C) = algebraMap K W :=
    RingHom.ext (fun x => (IsScalarTower.algebraMap_apply K C W x).symm)
  rw [← h,Place.comap_comp]

theorem placeCompletion_isScalarTower :
    let v := topPlaceOverBase (K := K) u
    let w := topPlaceOverMiddle (C := C) u
    letI := Place.mapAlgebra (algebraMap K C) (placeCompletion_comap (K := K) (C := C) u)
    letI := Place.mapAlgebra (algebraMap C W) (w := u) (v := w) rfl
    letI := Place.mapAlgebra (algebraMap K W) (w := u) (v := v) rfl
    IsScalarTower v.Completion w.Completion u.Completion := by
  let v := topPlaceOverBase (K := K) u
  let w := topPlaceOverMiddle (C := C) u
  let h := placeCompletion_comap (K := K) (C := C) u
  let := Place.mapAlgebra (algebraMap K C) h
  let := Place.mapAlgebra (algebraMap C W) (w := u) (v := w) rfl
  let := Place.mapAlgebra (algebraMap K W) (w := u) (v := v) rfl
  change IsScalarTower v.Completion w.Completion u.Completion
  let i := algebraMap K C
  let j := algebraMap C W
  let t : w.comap i = v := h
  have hcomp : j.comp i = algebraMap K W :=
    RingHom.ext (fun x => (IsScalarTower.algebraMap_apply K C W x).symm)
  have hh : Place.map (algebraMap K W) (w := u) (v := v) rfl =
      (Place.map j (w := u) (v := w) rfl).comp (Place.map i t) := by
    calc
      _ = Place.map (j.comp i) (Place.comap_comp_eq t (u := u) rfl) := by
        apply Place.continuous_ringHom_ext (Place.continuous_map ..) (Place.continuous_map ..)
        intro x
        rw [Place.map_algebraMap, Place.map_algebraMap, hcomp]
      _ = _ := Place.map_comp i j t rfl
  exact IsScalarTower.of_algebraMap_eq (RingHom.congr_fun hh)

variable [IsGalois K W] [IsGalois C W]

/-- Global restriction commutes with the ordinary completion
localization on actual field-unit H². -/
theorem relativeLocalization_towerRestriction :
    let v := topPlaceOverBase (K := K) u
    let w := topPlaceOverMiddle (C := C) u
    letI := Place.mapAlgebra (algebraMap K C) (placeCompletion_comap (K := K) (C := C) u)
    letI := Place.mapAlgebra (algebraMap C W) (w := u) (v := w) rfl
    letI := Place.mapAlgebra (algebraMap K W) (w := u) (v := v) rfl
    letI := placeCompletion_isScalarTower (K := K) (C := C) u
    towerRestriction K C W ≫ relativeBrauerLocalization (K := C) u =
      relativeBrauerLocalization (K := K) u ≫
        towerRestriction v.Completion w.Completion u.Completion := by
  let v := topPlaceOverBase (K := K) u
  let w := topPlaceOverMiddle (C := C) u
  letI := Place.mapAlgebra (algebraMap K C) (placeCompletion_comap (K := K) (C := C) u)
  letI := Place.mapAlgebra (algebraMap C W) (w := u) (v := w) rfl
  letI := Place.mapAlgebra (algebraMap K W) (w := u) (v := v) rfl
  letI := placeCompletion_isScalarTower (K := K) (C := C) u
  rw [relativeLocalization_eq_native_map (K := C) u,relativeLocalization_eq_native_map (K := K) u]
  change groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2 =
    groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2
  rw [← groupCohomology.map_comp,← groupCohomology.map_comp]
  apply groupCohomology.map_congr
  · ext s x
    apply (algebraMap W u.Completion).injective
    exact (localAutomorphism_commutes (K := C) u s x).trans
      (localAutomorphism_commutes (K := K) u (s.restrictScalars v.Completion) x).symm
  · apply LinearMap.ext
    intro x
    rfl

section Inflation

variable [IsGalois K C]

set_option maxHeartbeats 140000 in
/-- The decomposition-to-global morphisms commute with both
restrictions of automorphisms across the actual completion tower. -/
theorem localAutomorphism_inflation_square :
    let v := topPlaceOverBase (K := K) u
    let w := topPlaceOverMiddle (C := C) u
    let h := placeCompletion_comap (K := K) (C := C) u
    letI := Place.mapAlgebra (algebraMap K C) h
    letI := Place.mapAlgebra (algebraMap C W) (w := u) (v := w) rfl
    letI := Place.mapAlgebra (algebraMap K W) (w := u) (v := v) rfl
    letI := placeCompletion_isScalarTower (K := K) (C := C) u
    letI := Place.mapAlgebra_isGalois h
    (placeAutToGlobalAt w v h).comp
        (AlgEquiv.restrictNormalHom w.Completion : Gal(u.Completion/v.Completion) →* _) =
      (AlgEquiv.restrictNormalHom C).comp (placeAutToGlobal (K := K) u) := by
  let v := topPlaceOverBase (K := K) u
  let w := topPlaceOverMiddle (C := C) u
  let h := placeCompletion_comap (K := K) (C := C) u
  let := Place.mapAlgebra (algebraMap K C) h
  let := Place.mapAlgebra (algebraMap C W) (w := u) (v := w) rfl
  let := Place.mapAlgebra (algebraMap K W) (w := u) (v := v) rfl
  let := placeCompletion_isScalarTower (K := K) (C := C) u
  let := Place.mapAlgebra_isGalois h
  change MonoidHom.comp (placeAutToGlobalAt w v h)
      (AlgEquiv.restrictNormalHom w.Completion : Gal(u.Completion/v.Completion) →* _) =
    (AlgEquiv.restrictNormalHom C).comp (placeAutToGlobal (K := K) u)
  ext s x
  change (placeAutToGlobalAt w v h (s.restrictNormal w.Completion)) x =
    ((placeAutToGlobal (K := K) u s).restrictNormal C) x
  let j := algebraMap C W
  let b := algebraMap C w.Completion
  let c := algebraMap W u.Completion
  let d := algebraMap w.Completion u.Completion
  have hmap (a : C) : d (b a) = c (j a) := Place.map_algebraMap _ _ a
  apply j.injective
  apply c.injective
  let l := placeAutToGlobalAt w v h (s.restrictNormal w.Completion)
  let g := placeAutToGlobal (K := K) u s
  calc
    c (j (l x)) = d (b (l x)) := (hmap _).symm
    _ = d ((s.restrictNormal w.Completion) (b x)) :=
      congrArg d (localAutomorphismAt_commutes w v h (s.restrictNormal w.Completion) x)
    _ = s (d (b x)) := s.restrictNormal_commutes w.Completion (b x)
    _ = s (c (j x)) := congrArg s (hmap x)
    _ = c (g (j x)) := (localAutomorphism_commutes (K := K) u s (j x)).symm
    _ = c (j ((g.restrictNormal C) x)) :=
      congrArg c (g.restrictNormal_commutes C x).symm

set_option maxHeartbeats 160000 in
/-- Localization and genuine finite-stage inflation commute on the
actual fields, including the inclusion of their unit coefficients. -/
theorem relativeLocalization_towerInflation :
    let v := topPlaceOverBase (K := K) u
    let w := topPlaceOverMiddle (C := C) u
    let h := placeCompletion_comap (K := K) (C := C) u
    letI := Place.mapAlgebra (algebraMap K C) h
    letI := Place.mapAlgebra (algebraMap C W) (w := u) (v := w) rfl
    letI := Place.mapAlgebra (algebraMap K W) (w := u) (v := v) rfl
    letI := placeCompletion_isScalarTower (K := K) (C := C) u
    letI := Place.mapAlgebra_isGalois h
    towerInflation K C W ≫ relativeBrauerLocalization (K := K) u =
      relativeLocalizationAt w v h ≫ towerInflation v.Completion w.Completion u.Completion := by
  let v := topPlaceOverBase (K := K) u
  let w := topPlaceOverMiddle (C := C) u
  let h := placeCompletion_comap (K := K) (C := C) u
  let := Place.mapAlgebra (algebraMap K C) h
  let := Place.mapAlgebra (algebraMap C W) (w := u) (v := w) rfl
  let := Place.mapAlgebra (algebraMap K W) (w := u) (v := v) rfl
  let := placeCompletion_isScalarTower (K := K) (C := C) u
  let := Place.mapAlgebra_isGalois h
  rw [relativeLocalization_eq_native_map (K := K) u]
  change groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2 =
    groupCohomology.map _ _ 2 ≫ groupCohomology.map _ _ 2
  rw [← groupCohomology.map_comp,← groupCohomology.map_comp]
  apply groupCohomology.map_congr
  · exact (localAutomorphism_inflation_square (K := K) (C := C) u).symm
  · apply LinearMap.ext
    intro x
    apply Additive.toMul.injective
    apply Units.ext
    let y : Additive Cˣ := x
    let z : Additive w.Completionˣ := (completionUnitCoeffAt w v h).hom y
    change algebraMap W u.Completion (algebraMap C W y.toMul.val) =
      algebraMap w.Completion u.Completion z.toMul.val
    calc
      _ = algebraMap w.Completion u.Completion (algebraMap C w.Completion y.toMul.val) :=
        (Place.map_algebraMap _ _ _).symm
      _ = _ := congrArg (algebraMap w.Completion u.Completion)
        (completionUnitCoeffAt_val w v h y).symm

end Inflation

section At

variable (v : Place K) (w : Place C)
variable (hKW : u.comap (algebraMap K W) = v)
variable (hCW : u.comap (algebraMap C W) = w)
variable (hKC : w.comap (algebraMap K C) = v)

include hKC in
theorem placeCompletion_isScalarTowerAt :
    letI := Place.mapAlgebra (algebraMap K C) hKC
    letI := Place.mapAlgebra (algebraMap C W) hCW
    letI := Place.mapAlgebra (algebraMap K W) hKW
    IsScalarTower v.Completion w.Completion u.Completion := by
  subst w
  subst v
  exact placeCompletion_isScalarTower (K := K) (C := C) u

/-- Restriction compatibility with non-definitional bottom place
names; the three places are still those in the same actual tower. -/
theorem relativeLocalizationAt_towerRestriction :
    letI := Place.mapAlgebra (algebraMap K C) hKC
    letI := Place.mapAlgebra (algebraMap C W) hCW
    letI := Place.mapAlgebra (algebraMap K W) hKW
    letI := placeCompletion_isScalarTowerAt u v w hKW hCW hKC
    towerRestriction K C W ≫ relativeLocalizationAt u w hCW =
      relativeLocalizationAt u v hKW ≫ towerRestriction v.Completion w.Completion u.Completion := by
  subst w
  subst v
  rw [relativeLocalizationAt_self,relativeLocalizationAt_self]
  exact relativeLocalization_towerRestriction (K := K) (C := C) u

variable [IsGalois K C]

/-- Inflation compatibility in the same completion tower. -/
theorem relativeLocalizationAt_towerInflation :
    letI := Place.mapAlgebra (algebraMap K C) hKC
    letI := Place.mapAlgebra (algebraMap C W) hCW
    letI := Place.mapAlgebra (algebraMap K W) hKW
    letI := placeCompletion_isScalarTowerAt u v w hKW hCW hKC
    letI := Place.mapAlgebra_isGalois hKC
    towerInflation K C W ≫ relativeLocalizationAt u v hKW =
      relativeLocalizationAt w v hKC ≫ towerInflation v.Completion w.Completion u.Completion := by
  subst w
  subst v
  rw [relativeLocalizationAt_self]
  exact relativeLocalization_towerInflation (K := K) (C := C) u

end At

#print axioms localAutomorphism_inflation_square
#print axioms relativeLocalization_towerInflation
#print axioms relativeLocalization_towerRestriction
#print axioms relativeLocalizationAt_towerRestriction
#print axioms relativeLocalizationAt_towerInflation

end CasselsBrauerCompletionBaseChangeScratch
