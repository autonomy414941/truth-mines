/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.ConormalSheaf
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.AffineIdealPullback
public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DenseModuleSite
public import Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski

/-! # Restricting the intrinsic conormal sheaf
The comparison comes from the ideal inclusion inside the structure sheaf on
the actual pullback of the closed subscheme along any open immersion. -/

open CategoryTheory _root_.AlgebraicGeometry Limits Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
open TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild
open TruthMines.Core.AlgebraicGeometry.SchemeModuleSections
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}} (I : X.IdealSheafData) (j : Y ⟶ X) [IsOpenImmersion j]

def restrictedIdealι : (ambientIdealModule I).restrict j ⟶ SheafOfModules.unit Y.ringCatSheaf :=
  (Scheme.Modules.restrictFunctor j).map (kernel.ι (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom)) ≫
  (Scheme.Modules.restrictUnitIso j).hom

private abbrev imageAffine (U : Y.affineOpens) : X.affineOpens :=
  ⟨j ''ᵁ U.val, U.2.image_of_isOpenImmersion j⟩

private theorem restrictedIdealι_value (U : Y.affineOpens) (x : Γ((ambientIdealModule I).restrict j,U.val)) :
    ((sectionEval Y U.val).map (restrictedIdealι I j)) x =
      (j.appIso U.val).hom (((idealModuleOnAffine I (imageAffine j U)).hom
        (((ambientIdealModule I).restrictAppIso j U.val).hom x)).val) := by
  change (j.appIso U.val).hom (((sectionEval X (j ''ᵁ U.val)).map
      (kernel.ι (SheafOfModules.unitToPushforwardObjUnit I.subschemeι.toRingCatSheafHom))) _) = _
  congr 1
  exact (congr($(idealModuleOnAffine_ι I (imageAffine j U)).hom
    (((ambientIdealModule I).restrictAppIso j U.val).hom x))).symm

theorem restrictedIdealι_mem (U : Y.affineOpens) (x : Γ((ambientIdealModule I).restrict j,U.val)) :
    ((sectionEval Y U.val).map (restrictedIdealι I j)) x ∈ (I.comap j).ideal U := by
  rw [restrictedIdealι_value, Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion]
  change (j.appIso U.val).inv ((j.appIso U.val).hom _) ∈ I.ideal (imageAffine j U)
  simp only [← ConcreteCategory.comp_apply, Iso.hom_inv_id, ConcreteCategory.id_apply]
  exact ((idealModuleOnAffine I (imageAffine j U)).hom _).property

theorem restrictedIdealι_condition :
    restrictedIdealι I j ≫ SheafOfModules.unitToPushforwardObjUnit (I.comap j).subschemeι.toRingCatSheafHom = 0 := by
  apply (ZariskiHKR.DenseModuleSite.restrictionFullyFaithful
    (J := Scheme.AffineZariskiSite.grothendieckTopology Y)
    (Scheme.AffineZariskiSite.toOpensFunctor Y) Y.ringCatSheaf).map_injective
  apply SheafOfModules.Hom.ext
  ext U x
  let V : Y.affineOpens := ⟨U.unop.toOpens,U.unop.2⟩
  have h := restrictedIdealι_mem I j V x
  rw [← (I.comap j).ker_subschemeι_app V] at h
  exact h

def restrictedIdealMap : (ambientIdealModule I).restrict j ⟶ ambientIdealModule (I.comap j) :=
  kernel.lift _ (restrictedIdealι I j) (restrictedIdealι_condition I j)

theorem restrictedIdealMap_value (U : Y.affineOpens) (x : Γ((ambientIdealModule I).restrict j,U.val)) :
    ((idealModuleOnAffine (I.comap j) U).hom (((sectionEval Y U.val).map (restrictedIdealMap I j)) x)).val =
      ((sectionEval Y U.val).map (restrictedIdealι I j)) x := by
  let e := idealModuleOnAffine (I.comap j) U
  let y := ((sectionEval Y U.val).map (restrictedIdealMap I j)) x
  change (e.hom y).val = _
  calc (e.hom y).val = ((sectionEval Y U.val).map
          (kernel.ι (SheafOfModules.unitToPushforwardObjUnit (I.comap j).subschemeι.toRingCatSheafHom))) y :=
         congr($(idealModuleOnAffine_ι (I.comap j) U).hom y)
       _ = _ := by
         have h := congrArg (fun k ↦ (sectionEval Y U.val).map k)
           (kernel.lift_ι (SheafOfModules.unitToPushforwardObjUnit (I.comap j).subschemeι.toRingCatSheafHom) (restrictedIdealι I j)
             (restrictedIdealι_condition I j))
         rw [Functor.map_comp] at h
         exact congrArg (fun l ↦ l.hom x) h

theorem restrictedIdealMap_bijective (U : Y.affineOpens) :
    Function.Bijective ((sectionEval Y U.val).map (restrictedIdealMap I j)) := by
  let e := idealModuleOnAffine (I.comap j) U
  let d := idealModuleOnAffine I (imageAffine j U)
  let b := (ambientIdealModule I).restrictAppIso j U.val
  let ρ := (j.appIso U.val).commRingCatIsoToRingEquiv
  let g := (sectionEval Y U.val).map (restrictedIdealMap I j)
  have calc' (x) : (e.hom (g x)).val = ρ ((d.hom (b.hom x)).val) :=
    (restrictedIdealMap_value I j U x).trans (restrictedIdealι_value I j U x)
  constructor
  · intro a c h
    apply (ConcreteCategory.bijective_of_isIso b.hom).1
    apply d.toLinearEquiv.injective
    apply Subtype.ext
    apply ρ.injective
    exact ((calc' a).symm.trans (congrArg (fun q ↦ (e.hom q).val) h)).trans (calc' c)
  · intro y
    have hy : ρ.symm (e.hom y).val ∈ I.ideal (imageAffine j U) := by
      have t := (e.hom y).property
      exact (congrArg (fun (a : Ideal Γ(Y,U.val)) ↦ (e.hom y).val ∈ a)
        (Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion I j U)).mp t
    let z : I.ideal (imageAffine j U) := ⟨_,hy⟩
    let x := b.inv (d.inv z)
    refine ⟨x,e.toLinearEquiv.injective (Subtype.ext ?_)⟩
    change (e.hom (g x)).val = _
    rw [calc']
    change ρ ((d.hom (b.hom x)).val) = (e.hom y).val
    simp [x, z, ← ConcreteCategory.comp_apply]

instance restrictedIdealMap_isIso : IsIso (restrictedIdealMap I j) := by
  let g := restrictedIdealMap I j
  let α := (SheafOfModules.toSheaf Y.ringCatSheaf).map g
  have ha : IsIso α := by
    apply TopCat.Sheaf.isIso_iff_isIso_basis (B := fun U : Y.affineOpens ↦ U.val)
    · rw [show Set.range (fun U : Y.affineOpens ↦ U.val) = Y.affineOpens by
        ext V
        exact ⟨fun ⟨U,e⟩ ↦ e ▸ U.property, fun h ↦ ⟨⟨V,h⟩,rfl⟩⟩]
      exact Y.isBasis_affineOpens
    · intro U
      exact (ConcreteCategory.isIso_iff_bijective _).mpr (restrictedIdealMap_bijective I j U)
  apply Scheme.Modules.Hom.isIso_iff_isIso_app.mpr
  intro V
  have hα : IsIso α.hom := by rwa [ObjectProperty.isIso_hom_iff]
  exact (NatTrans.isIso_iff_isIso_app α.hom).mp hα (op V)

def openPulledIdealIso : (Scheme.Modules.pullback j).obj (ambientIdealModule I) ≅
    ambientIdealModule (I.comap j) :=
  ((Scheme.Modules.restrictFunctorIsoPullback j).app _).symm ≪≫ asIso (restrictedIdealMap I j)

def conormalOpenIso : (Scheme.Modules.pullback (ChangeAmbient.centerMap j I)).obj (conormalModule I) ≅
    conormalModule (I.comap j) :=
  (Scheme.Modules.pullbackComp (ChangeAmbient.centerMap j I) I.subschemeι).app _ ≪≫
    (Scheme.Modules.pullbackCongr (ChangeAmbient.centerCartesian j I).w.symm).app _ ≪≫
    ((Scheme.Modules.pullbackComp (I.comap j).subschemeι j).app _).symm ≪≫
    (Scheme.Modules.pullback (I.comap j).subschemeι).mapIso (openPulledIdealIso I j)

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation