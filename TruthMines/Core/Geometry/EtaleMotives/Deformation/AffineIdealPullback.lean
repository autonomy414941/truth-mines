/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.GlobalSectionIdealPullback
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ClosedConeBaseChange

/-! # Pullback of quasi-coherent ideals on nested affine charts
The calculation holds for an arbitrary morphism without a flatness hypothesis. -/

open CategoryTheory AlgebraicGeometry Opposite
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X Y : Scheme.{u}}

private theorem ideal_comap_affine_top [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (J : Y.IdealSheafData) :
    Scheme.IdealSheafData.equivOfIsAffine (J.comap f) =
      (Scheme.IdealSheafData.equivOfIsAffine J).map f.appTop.hom := by
  let A := Scheme.IdealSheafData.equivOfIsAffine J
  have e : J = Scheme.IdealSheafData.ofIdealTop A :=
    (Scheme.IdealSheafData.equivOfIsAffine.symm_apply_apply J).symm
  conv_lhs => rw [e,globalIdeal_comap]
  exact Scheme.IdealSheafData.equivOfIsAffine.apply_symm_apply _

private theorem ideal_comap_top_open (J : X.IdealSheafData) (U : X.affineOpens) :
    (J.comap U.val.ι).ideal ⟨⊤, isAffineOpen_top U.val.toScheme⟩ =
      (J.ideal U).map U.val.topIso.inv.hom := by
  rw [Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion,Scheme.Opens.ι_appIso]
  change J.ideal ⟨U.val.ι ''ᵁ ⊤,_⟩ = (J.ideal U).map U.val.topIso.inv.hom
  rw [← J.map_ideal (U := ⟨U.val.ι ''ᵁ ⊤,(isAffineOpen_top U.val.toScheme).image_of_isOpenImmersion U.val.ι⟩)
    (V := U) U.val.ι_image_top.le]
  congr 2

theorem ideal_comap_affine_pair (I : X.IdealSheafData) (f : Y ⟶ X)
    (U : X.affineOpens) (V : Y.affineOpens) (h : V.val ≤ f ⁻¹ᵁ U.val) :
    (I.comap f).ideal V = (I.ideal U).map (f.appLE U.val V.val h).hom := by
  let g := f.resLE U.val V.val h
  have sq : (I.comap f).comap V.val.ι = (I.comap U.val.ι).comap g := by
    rw [← Scheme.IdealSheafData.comap_comp,← Scheme.IdealSheafData.comap_comp,Scheme.Hom.resLE_comp_ι]
  have e := congrArg (fun J : V.val.toScheme.IdealSheafData ↦
    Scheme.IdealSheafData.equivOfIsAffine J) sq
  rw [ideal_comap_affine_top g (I.comap U.val.ι)] at e
  simp only [Scheme.IdealSheafData.equivOfIsAffine_apply,ideal_comap_top_open] at e
  have hg : g.appTop = U.val.topIso.hom ≫ f.appLE U.val V.val h ≫ V.val.topIso.inv :=
    Scheme.Hom.resLE_app_top f h
  have ee := congrArg (Ideal.map V.val.topIso.hom.hom) e
  simpa only [hg,Ideal.map_map,←CommRingCat.hom_comp,Category.assoc,Iso.inv_hom_id_assoc,Iso.inv_hom_id,
    Category.comp_id, Category.id_comp,CommRingCat.hom_id,Ideal.map_id] using ee
namespace ChangeAmbient
open CategoryTheory.Limits
variable (f : Y ⟶ X) (I : X.IdealSheafData)

/-- The single projection of centres, for arbitrary morphisms, including open immersions. -/
abbrev centerMap := (I.comapIso f).hom ≫ pullback.snd f I.subschemeι

theorem centerCartesian :
    IsPullback ((I.comap f).subschemeι) (centerMap f I) f I.subschemeι := by
  apply IsPullback.of_iso_pullback _ (I.comapIso f)
  · exact I.comapIso_hom_fst f
  · rfl
  · constructor
    rw [← I.comapIso_hom_fst f,Category.assoc,pullback.condition]
    rfl

end ChangeAmbient

end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
