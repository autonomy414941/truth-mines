import CasselsCoinducedTraceScratch
import CasselsNativeSubgroupRestrictionScratch

open CategoryTheory Rep groupCohomology HomologicalComplex Finsupp
open CasselsCoinducedTraceScratch CasselsNativeSubgroupRestrictionScratch
open CasselsBarRestrictionScratch CasselsYonedaRestrictionScratch
open CasselsProjectiveResolutionPrecompScratch CasselsRestrictionYonedaNaturalityScratch

set_option autoImplicit false
noncomputable section

namespace CasselsShapiroNativeRestrictionScratch

variable {k G : Type} [CommRing k] [Group G]

theorem barComparison_id :
    barComparison (k := k) (MonoidHom.id G) = 𝟙 (barComplex k G) := by
  ext n : 1
  apply Rep.free_ext
  intro t
  change (barComponent (MonoidHom.id G) n).hom (Finsupp.single t (MonoidAlgebra.single 1 1)) =
    Finsupp.single t (MonoidAlgebra.single 1 1)
  rw [barComponent_single]
  rfl

/-- Under the adjunction defining Shapiro, the coinduction unit
agrees on the bar complex with ordinary subgroup restriction. -/
theorem coindUnit_bar_cochains (S : Subgroup G) (A : Rep.{0} k G) :
    yonedaRestrict (MonoidHom.id G) (coindUnit S A) (barComparison (MonoidHom.id G)) ≫
      (linearYonedaObjResProjectiveResolutionIso (barResolution k G) (res S.subtype A)).inv =
    yonedaRestrict S.subtype (𝟙 (res S.subtype A))
      (𝟙 (resResolution S (barResolution k G)).complex) := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro v
  apply Rep.hom_ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  let P := barResolution k G
  let v₀ : P.complex.X n ⟶ A := v
  change ((resCoindHomEquiv.{0} S.subtype (P.complex.X n) (res S.subtype A)).symm
      ((barComparison (MonoidHom.id G)).f n ≫ (resFunctor (MonoidHom.id G)).map v₀ ≫
        coindUnit S A)).hom x =
    ((𝟙 (res S.subtype (P.complex.X n))) ≫ (resFunctor S.subtype).map v₀ ≫
      (𝟙 (res S.subtype A))).hom x
  let B := res S.subtype A
  let a₀ : P.complex.X n ⟶ A := (resFunctor (MonoidHom.id G)).map v₀
  have h0 : (barComparison (k := k) (MonoidHom.id G)).f n = 𝟙 (P.complex.X n) :=
    congrArg (fun z : P.complex ⟶ P.complex => z.f n) (barComparison_id (k := k) (G := G))
  have hL : (barComparison (MonoidHom.id G)).f n ≫ a₀ ≫ coindUnit S A =
      v₀ ≫ coindUnit S A :=
    (congrArg (fun z : P.complex.X n ⟶ P.complex.X n => z ≫ a₀ ≫ coindUnit S A) h0).trans
      (Category.id_comp _)
  let b₀ : res S.subtype (P.complex.X n) ⟶ B := (resFunctor S.subtype).map v₀
  have hR : (𝟙 (res S.subtype (P.complex.X n))) ≫ b₀ ≫ 𝟙 B = b₀ :=
    (Category.id_comp _).trans (Category.comp_id _)
  have he : ((coindUnit S A).hom (v₀.hom x)).val 1 = v₀.hom x := by
    rw [resCoindToHom_hom_apply_coe,map_one]
    rfl
  exact (congrArg (fun z =>
    ((resCoindHomEquiv.{0} S.subtype (P.complex.X n) B).symm z).hom x) hL).trans
      (he.trans (congrArg (fun z : res S.subtype (P.complex.X n) ⟶ B => z.hom x) hR).symm)

theorem groupCohomologyIso_bar_hom (A : Rep.{0} k G) (n : ℕ) :
    (groupCohomologyIso A n (barResolution k G)).hom =
      homologyMap (inhomogeneousCochainsIso A).hom n := by
  let P := barResolution k G
  have hi : yonedaPrecomp k A (𝟙 P.complex) =
      𝟙 (P.complex.linearYonedaObj k A) := by
    ext i : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro v
    change (𝟙 (P.complex.X i)) ≫ (show P.complex.X i ⟶ A from v) = v
    exact Category.id_comp _
  have hAug : HomologicalComplex.Hom.f (𝟙 P.complex) 0 ≫ P.π.f 0 = P.π.f 0 := Category.id_comp _
  let Y := P.complex.linearYonedaObj k A
  let I : groupCohomology A n ⟶ Y.homology n := homologyMap (inhomogeneousCochainsIso A).hom n
  let D : Y ⟶ Y := yonedaPrecomp k A (𝟙 P.complex)
  have hm : (groupCohomologyIso A n P).hom = I ≫ homologyMap D n :=
    groupCohomologyIso_via_bar_lift A n P (𝟙 P.complex) hAug
  have hD : D = 𝟙 Y := hi
  have hH : homologyMap D n = 𝟙 (Y.homology n) :=
    (congrArg (fun z : Y ⟶ Y => homologyMap z n) hD).trans (homologyMap_id Y n)
  have hcomp : I ≫ homologyMap D n = I :=
    (congrArg (fun z : Y.homology n ⟶ Y.homology n => I ≫ z) hH).trans (Category.comp_id I)
  exact hm.trans hcomp

/-- For the existing Shapiro isomorphism and the actual coinduction unit,
the induced map is the native Mathlib group-cohomology restriction. -/
theorem shapiro_unit_is_native_restriction (S : Subgroup G) (A : Rep.{0} k G) (n : ℕ) :
    groupCohomology.map (MonoidHom.id G) (coindUnit S A) n ≫
      (groupCohomology.coindIso (res S.subtype A) n).hom =
    groupCohomology.map S.subtype (𝟙 (res S.subtype A)) n := by
  let P := barResolution k G
  let Q := resResolution S P
  let B := res S.subtype A
  let U := V S A
  let e := groupCohomologyIso B n Q
  let iA := (inhomogeneousCochainsIso A).hom
  let iU := (inhomogeneousCochainsIso U).hom
  let j := (linearYonedaObjResProjectiveResolutionIso P B).inv
  let t := cochainsMap (MonoidHom.id G) (coindUnit S A)
  let y := yonedaRestrict (MonoidHom.id G) (coindUnit S A) (barComparison (MonoidHom.id G))
  let yS := yonedaRestrict S.subtype (𝟙 B) (𝟙 Q.complex)
  have hAugQ : HomologicalComplex.Hom.f (𝟙 Q.complex) 0 ≫ Q.π.f 0 = Q.π.f 0 := Category.id_comp _
  have hm := native_map_via_projective_restriction S (𝟙 B) n P Q (𝟙 Q.complex) hAugQ
  have hi : (groupCohomologyIso A n P).hom = homologyMap iA n :=
    groupCohomologyIso_bar_hom A n
  have hcomp : homologyMap iA n ≫ homologyMap yS n =
      (groupCohomologyIso A n P).hom ≫ homologyMap yS n :=
    congrArg (fun z : groupCohomology A n ⟶ (P.complex.linearYonedaObj k A).homology n =>
      z ≫ homologyMap yS n) hi.symm
  apply (cancel_mono e.hom).1
  let L : groupCohomology A n ⟶ (Q.complex.linearYonedaObj k B).homology n :=
    (groupCohomology.map (MonoidHom.id G) (coindUnit S A) n ≫
      (groupCohomology.coindIso B n).hom) ≫ e.hom
  let R : groupCohomology A n ⟶ (Q.complex.linearYonedaObj k B).homology n :=
    groupCohomology.map S.subtype (𝟙 B) n ≫ e.hom
  have hpre : L = homologyMap (iA ≫ yS) n := by
    calc
      _ = homologyMap t n ≫ homologyMap (iU ≫ j) n := by
        change (homologyMap t n ≫ (homologyMap (iU ≫ j) n ≫ e.inv)) ≫ e.hom = _
        simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
      _ = homologyMap ((t ≫ iU) ≫ j) n := by
        exact (homologyMap_comp t (iU ≫ j) n).symm.trans
          (congrArg (fun z => homologyMap z n) (Category.assoc t iU j).symm)
      _ = homologyMap ((iA ≫ y) ≫ j) n :=
        congrArg (fun z => homologyMap (z ≫ j) n)
          (cochainsMap_via_bar (MonoidHom.id G) (coindUnit S A))
      _ = homologyMap (iA ≫ yS) n := by
        exact congrArg (fun z => homologyMap z n) ((Category.assoc iA y j).trans
          (congrArg (fun z => iA ≫ z) (coindUnit_bar_cochains S A)))
  have hend : homologyMap iA n ≫ homologyMap yS n = R := hcomp.trans hm.symm
  exact hpre.trans ((homologyMap_comp iA yS n).trans hend)

#print axioms coindUnit_bar_cochains
#print axioms shapiro_unit_is_native_restriction

end CasselsShapiroNativeRestrictionScratch
