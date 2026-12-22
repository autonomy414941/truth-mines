import CasselsBarAugmentationScratch
import CasselsRestrictionYonedaNaturalityScratch

open CategoryTheory Rep groupCohomology HomologicalComplex
open CasselsBarRestrictionScratch CasselsBarAugmentationScratch
open CasselsYonedaRestrictionScratch CasselsProjectiveResolutionPrecompScratch
open CasselsRestrictionYonedaNaturalityScratch

set_option autoImplicit false
noncomputable section

namespace CasselsNativeSubgroupRestrictionScratch

variable {k G : Type} [CommRing k] [Group G]

abbrev resResolution (S : Subgroup G) {X : Rep k G} (P : ProjectiveResolution X) :=
  (resFunctor S.subtype).mapProjectiveResolution P

theorem resResolution_augmentation₀ (S : Subgroup G) {X : Rep k G}
    (P : ProjectiveResolution X) :
    (resResolution S P).π.f 0 = (resFunctor S.subtype).map (P.π.f 0) := by
  rw [Functor.mapProjectiveResolution_π, HomologicalComplex.comp_f,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
  change (resFunctor S.subtype).map (P.π.f 0) ≫
      ((resFunctor S.subtype).map (𝟙 X) ≫ 𝟙 _) = _
  have hOne : (resFunctor S.subtype).map (𝟙 X) = 𝟙 _ := (resFunctor S.subtype).map_id X
  exact (congrArg (fun z => (resFunctor S.subtype).map (P.π.f 0) ≫ (z ≫ 𝟙 _)) hOne).trans (by simp)

/-- For actual subgroup restriction the native cohomology map agrees with
the cochain transport from any augmentation-compatible projective
replacement, including the periodic cyclic comparison. -/
theorem native_map_via_projective_restriction (S : Subgroup G)
    {A : Rep k G} {B : Rep k S} (φ : res S.subtype A ⟶ B) (n : ℕ)
    (P : ProjectiveResolution (trivial k G k)) (Q : ProjectiveResolution (trivial k S k))
    (l : Q.complex ⟶ (resResolution S P).complex)
    (hl : l.f 0 ≫ (resResolution S P).π.f 0 = Q.π.f 0) :
    groupCohomology.map S.subtype φ n ≫ (groupCohomologyIso B n Q).hom =
      (groupCohomologyIso A n P).hom ≫ homologyMap (yonedaRestrict S.subtype φ l) n := by
  let f := S.subtype
  let F := (resFunctor (k := k) f).mapHomologicalComplex (ComplexShape.down ℕ)
  let PG := barResolution k G
  let QH := barResolution k S
  let a := ProjectiveResolution.lift (𝟙 (trivial k G k)) P PG
  let b := ProjectiveResolution.lift (𝟙 (trivial k S k)) Q QH
  let β := barComparison (k := k) f
  have ha : a.f 0 ≫ PG.π.f 0 = P.π.f 0 :=
    (ProjectiveResolution.lift_commutes_zero (𝟙 _) P PG).trans (Category.comp_id _)
  have hb : b.f 0 ≫ QH.π.f 0 = Q.π.f 0 :=
    (ProjectiveResolution.lift_commutes_zero (𝟙 _) Q QH).trans (Category.comp_id _)
  have hβ : β.f 0 ≫ (resResolution S PG).π.f 0 = QH.π.f 0 :=
    (congrArg (fun x => β.f 0 ≫ x) (resResolution_augmentation₀ S PG)).trans
      (barComparison_augmentation₀ f)
  let u := b ≫ β
  let v := l ≫ F.map a
  have hu : u.f 0 ≫ (resResolution S PG).π.f 0 = Q.π.f 0 := by
    change (b.f 0 ≫ β.f 0) ≫ (resResolution S PG).π.f 0 = _
    exact (Category.assoc _ _ _).trans ((congrArg (fun z => b.f 0 ≫ z) hβ).trans hb)
  have hv : v.f 0 ≫ (resResolution S PG).π.f 0 = Q.π.f 0 := by
    let r : Rep k G ⥤ Rep k S := resFunctor S.subtype
    let a₀ : r.obj (P.complex.X 0) ⟶ r.obj (PG.complex.X 0) := r.map (a.f 0)
    let l₀ : Q.complex.X 0 ⟶ r.obj (P.complex.X 0) := l.f 0
    have hr : a₀ ≫ r.map (PG.π.f 0) = r.map (P.π.f 0) :=
      ((r.map_comp (a.f 0) (PG.π.f 0)).symm).trans (congrArg (fun z => r.map z) ha)
    have hR : a₀ ≫ (resResolution S PG).π.f 0 = (resResolution S P).π.f 0 :=
      (congrArg (fun z => a₀ ≫ z) (resResolution_augmentation₀ S PG)).trans
        (hr.trans (resResolution_augmentation₀ S P).symm)
    change (l₀ ≫ a₀) ≫ (resResolution S PG).π.f 0 = _
    exact (Category.assoc _ _ _).trans ((congrArg (fun z => l₀ ≫ z) hR).trans hl)
  have hC := homology_yonedaRestrict_congr S PG Q φ u v hu hv n
  rw [groupCohomologyIso_via_bar_lift B n Q b hb,
    groupCohomologyIso_via_bar_lift A n P a ha]
  let iA := (inhomogeneousCochainsIso A).hom
  let iB := (inhomogeneousCochainsIso B).hom
  let pH := yonedaPrecomp k B b
  let pG := yonedaPrecomp k A a
  let q := yonedaRestrict f φ β
  let p := yonedaRestrict f φ l
  change homologyMap (cochainsMap f φ) n ≫ homologyMap iB n ≫ homologyMap pH n =
    (homologyMap iA n ≫ homologyMap pG n) ≫ homologyMap p n
  calc
    _ = homologyMap (cochainsMap f φ ≫ iB) n ≫ homologyMap pH n :=
      (Category.assoc _ _ _).symm.trans
        (congrArg (fun z => z ≫ homologyMap pH n) (homologyMap_comp (cochainsMap f φ) iB n).symm)
    _ = homologyMap (iA ≫ q) n ≫ homologyMap pH n :=
      congrArg (fun z => homologyMap z n ≫ homologyMap pH n) (cochainsMap_via_bar f φ)
    _ = homologyMap iA n ≫ homologyMap (q ≫ pH) n :=
      (congrArg (fun z => z ≫ homologyMap pH n) (homologyMap_comp iA q n)).trans
        ((Category.assoc _ _ _).trans
          (congrArg (fun z => homologyMap iA n ≫ z) (homologyMap_comp q pH n).symm))
    _ = homologyMap iA n ≫ homologyMap (yonedaRestrict f φ u) n :=
      congrArg (fun z => homologyMap iA n ≫ homologyMap z n) (yonedaRestrict_precomp_right f φ β b)
    _ = homologyMap iA n ≫ homologyMap (yonedaRestrict f φ v) n :=
      congrArg (fun z => homologyMap iA n ≫ z) hC
    _ = homologyMap iA n ≫ homologyMap (pG ≫ p) n :=
      congrArg (fun z => homologyMap iA n ≫ homologyMap z n) (yonedaRestrict_precomp_left f φ l a).symm
    _ = _ := (congrArg (fun z => homologyMap iA n ≫ z) (homologyMap_comp pG p n)).trans
      (Category.assoc _ _ _).symm

#print axioms native_map_via_projective_restriction

end CasselsNativeSubgroupRestrictionScratch
