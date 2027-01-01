/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GlobalSectionIdealPullback
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleChowFlatNaturality
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundleZeroScheme

/-! # Base change for the true zero scheme of a section
The pullback of a section is Mathlib's scheme-module pullback. Its local
equation is the pulled scalar equation times the unit comparing the frames. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X Y : Scheme.{u}} {M : Y.Modules}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem openSectionIdeal_resLE (f : X ⟶ Y) (U : Y.Opens) (W : X.Opens) (he : W ≤ f ⁻¹ᵁ U)
    [QuasiCompact (f.resLE U W he)] (a : Γ(Y,U)) :
    (openSectionIdeal U a).comap (f.resLE U W he) =
      openSectionIdeal W (f.appLE U W he a) := by
  rw [openSectionIdeal,globalIdeal_comap,Ideal.map_span,Set.image_singleton]
  unfold openSectionIdeal
  congr 2
  apply congrArg (fun t : Γ(W.toScheme,⊤) ↦ ({t} : Set Γ(W.toScheme,⊤)))
  change (f.resLE U W he).app ⊤ (U.topIso.inv a) = W.topIso.inv (f.appLE U W he a)
  simp only [Scheme.Hom.resLE_app_top,ConcreteCategory.comp_apply,Iso.inv_hom_id_apply]
  rfl

theorem pullSection_on_frame (f : X ⟶ Y) (e : RationalFrame M) (s : Γ(M,⊤))
    (W : X.Opens) (he : W ≤ f ⁻¹ᵁ e.U) :
    ((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op (pullModuleSection f M ⊤ s) =
      (f.appLE e.U W he (sectionFrameCoordinate e s e.U le_rfl)) • restrictedPullGenerator f e.frame W he := by
  let t := M.presheaf.map (homOfLE (show e.U ≤ ⊤ from le_top)).op s
  have ht : t = sectionFrameCoordinate e s e.U le_rfl • openFrameEquiv e.frame le_rfl (1 : Γ(Y,e.U)) := by
    rw [← map_smul,smul_eq_mul,mul_one]
    exact ((openFrameEquiv e.frame le_rfl).apply_symm_apply t).symm
  let N := (Scheme.Modules.pullback f).obj M
  have hres : N.presheaf.map (homOfLE he).op (pullModuleSection f M e.U t) =
      N.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op (pullModuleSection f M ⊤ s) := by
    unfold t
    rw [pullModuleSection_restrict,← ConcreteCategory.comp_apply,← Functor.map_comp]
    rfl
  rw [← hres,ht,pullModuleSection_smul,Scheme.Modules.map_smul]
  rfl

theorem pulledSection_frameCoordinate (f : X ⟶ Y) (e : RationalFrame M) (b : RationalFrame ((Scheme.Modules.pullback f).obj M))
    (s : Γ(M,⊤)) (W : X.Opens) (he : W ≤ f ⁻¹ᵁ e.U) (hb : W ≤ b.U) :
    sectionFrameCoordinate b (pullModuleSection f M ⊤ s) W hb =
      f.appLE e.U W he (sectionFrameCoordinate e s e.U le_rfl) * (pulledFrameUnit f e.frame b.frame W he hb : Γ(X,W)) := by
  unfold sectionFrameCoordinate
  rw [pullSection_on_frame f e s W he,map_smul,smul_eq_mul,pulledFrameUnit_val]
  rfl

variable [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]

theorem sectionZeroIdeal_restrict_frame (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤))
    (e : RationalFrame M) {W : Y.Opens} (h : W ≤ e.U) :
    (sectionZeroIdeal hM s).comap W.ι = openSectionIdeal W (sectionFrameCoordinate e s W h) := by
  calc
    _ = ((sectionZeroIdeal hM s).comap e.U.ι).comap (Y.homOfLE h) := by
      rw [← Scheme.IdealSheafData.comap_comp,Scheme.homOfLE_ι]
    _ = _ := by
      rw [show (sectionZeroIdeal hM s).comap e.U.ι = frameSectionIdeal s e from
        sectionIdealOfAtlas_frame (finiteFrameAtlas hM) s e,frameSectionIdeal_restrict]

/-- Scheme-theoretic inverse image of the zero scheme of an invertible
sheaf section. No generic dominance, flatness or nonvanishing is assumed. -/
theorem sectionZeroIdeal_comap (f : X ⟶ Y) (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤)) :
    (sectionZeroIdeal hM s).comap f =
      sectionZeroIdeal (isRankOneSchemeModule_pullback f hM) (pullModuleSection f M ⊤ s) := by
  let hN := isRankOneSchemeModule_pullback f hM
  let e (x : X) := pointFrame hM (f x)
  let b (x : X) := pointFrame hN x
  let W (x : X) := (b x).U ⊓ f ⁻¹ᵁ (e x).U
  apply idealSheaf_eq_of_comap_cover W (fun x ↦ ⟨x,mem_pointFrame hN x,mem_pointFrame hM (f x)⟩)
  intro x
  let U := (e x).U
  have he : W x ≤ f ⁻¹ᵁ U := inf_le_right
  have hb : W x ≤ (b x).U := inf_le_left
  have : NoetherianSpace (W x).toScheme := (W x).ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact (f.resLE U (W x) he) := quasiCompact_of_noetherianSpace_source _
  have hh : ((sectionZeroIdeal hM s).comap f).comap (W x).ι =
      ((sectionZeroIdeal hM s).comap U.ι).comap (f.resLE U (W x) he) := by
    rw [← Scheme.IdealSheafData.comap_comp,← Scheme.IdealSheafData.comap_comp,
      Scheme.Hom.resLE_comp_ι]
  rw [hh,show (sectionZeroIdeal hM s).comap U.ι = frameSectionIdeal s (e x) from
      sectionIdealOfAtlas_frame (finiteFrameAtlas hM) s (e x),frameSectionIdeal,
      openSectionIdeal_resLE f U (W x) he,sectionZeroIdeal_restrict_frame hN _ (b x) hb,
      pulledSection_frameCoordinate f (e x) (b x) s (W x) he hb]
  unfold openSectionIdeal
  rw [map_mul,Ideal.span_singleton_mul_right_unit ((pulledFrameUnit f (e x).frame (b x).frame (W x) he hb).isUnit.map (W x).topIso.inv.hom)]

/-- The base change is an actual fibre product of schemes, not only an equality of supports. -/
def sectionZeroBaseChangeIso (f : X ⟶ Y) (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤)) :
    sectionZeroScheme (isRankOneSchemeModule_pullback f hM) (pullModuleSection f M ⊤ s) ≅
      Limits.pullback f (sectionZeroImmersion hM s) :=
  eqToIso (congrArg Scheme.IdealSheafData.subscheme (sectionZeroIdeal_comap f hM s).symm) ≪≫
    (sectionZeroIdeal hM s).comapIso f

@[reassoc] theorem sectionZeroBaseChangeIso_over (f : X ⟶ Y) (hM : IsRankOneSchemeModule M)
    (s : Γ(M,⊤)) :
    (sectionZeroBaseChangeIso f hM s).hom ≫ Limits.pullback.fst _ _ =
      sectionZeroImmersion (isRankOneSchemeModule_pullback f hM) (pullModuleSection f M ⊤ s) := by
  let I := (sectionZeroIdeal hM s).comap f
  let J := sectionZeroIdeal (isRankOneSchemeModule_pullback f hM) (pullModuleSection f M ⊤ s)
  have h : J = I := (sectionZeroIdeal_comap f hM s).symm
  have ht {A B : X.IdealSheafData} (e : A = B) :
      eqToHom (congrArg Scheme.IdealSheafData.subscheme e) ≫ B.subschemeι = A.subschemeι := by
    subst B
    simp
  change (eqToHom (congrArg Scheme.IdealSheafData.subscheme h) ≫ ((sectionZeroIdeal hM s).comapIso f).hom) ≫ _ = _
  rw [Category.assoc,Scheme.IdealSheafData.comapIso_hom_fst]
  exact ht h

theorem globalSectionIdeal_eq_bot_iff {Z : Scheme.{u}} (a : Γ(Z,⊤)) :
    Scheme.IdealSheafData.ofIdealTop (Ideal.span {a}) = ⊥ ↔ a = 0 := by
  have h := globalIdeal_le_ker (Ideal.span {a}) (𝟙 Z)
  simpa [Ideal.span_le] using h

/-- The actual scheme-theoretic zero locus is the whole scheme precisely
when the given section vanishes. This remains true without reducedness. -/
theorem sectionZeroIdeal_eq_bot_iff (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤)) :
    sectionZeroIdeal hM s = ⊥ ↔ s = 0 := by
  constructor
  · intro h
    apply TopCat.Presheaf.IsSheaf.section_ext M.isSheaf
    intro x _
    let e := pointFrame hM x
    refine ⟨e.U,le_top,mem_pointFrame hM x,?_⟩
    have hu := sectionZeroIdeal_restrict_frame hM s e le_rfl
    rw [h,Scheme.IdealSheafData.comap_bot] at hu
    have hz := (globalSectionIdeal_eq_bot_iff _).mp hu.symm
    have hc : sectionFrameCoordinate e s e.U le_rfl = 0 :=
      (ConcreteCategory.bijective_of_isIso e.U.topIso.inv).1 (hz.trans (map_zero _).symm)
    apply (openFrameEquiv e.frame le_rfl).symm.injective
    simpa [sectionFrameCoordinate] using hc
  · rintro rfl
    let e (x : Y) := pointFrame hM x
    apply idealSheaf_eq_of_comap_cover (fun x ↦ (e x).U) (fun x ↦ ⟨x,mem_pointFrame hM x⟩)
    intro x
    rw [sectionZeroIdeal_restrict_frame hM 0 (e x) le_rfl,Scheme.IdealSheafData.comap_bot]
    apply (globalSectionIdeal_eq_bot_iff _).mpr
    simp [sectionFrameCoordinate]

/-- A test morphism annihilates the defining ideal precisely when the
pulled-back section is zero, the universal property of the zero subscheme. -/
theorem sectionZeroIdeal_le_ker (f : X ⟶ Y) (hM : IsRankOneSchemeModule M) (s : Γ(M,⊤)) :
    sectionZeroIdeal hM s ≤ f.ker ↔ pullModuleSection f M ⊤ s = 0 := by
  rw [← Scheme.IdealSheafData.map_bot f,Scheme.IdealSheafData.le_map_iff_comap_le,
    le_bot_iff,sectionZeroIdeal_comap,sectionZeroIdeal_eq_bot_iff]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
