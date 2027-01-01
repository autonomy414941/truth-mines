/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineMapZeroCoordinates
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ComposedModuleSectionPullback

/-! # Inverse image of the intrinsic zero ideal of a map of lines

The construction is independent of the chosen tensor inverse. On a pair
of corresponding charts, the coefficient of the pulled map is the image
of the old coefficient up to the two invertible changes of generator. -/
@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SchemeLineInverse
open Projectivization
universe u
variable {X Y : Scheme.{u}} {A B : Y.Modules}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem frame_multiple {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (e : R ≃ₗ[R] M) (m : M) : m = e.symm m • e 1 := by
  rw [← e.map_smul,smul_eq_mul,mul_one,e.apply_symm_apply]

private theorem pull_generator_in_frame (f : X ⟶ Y) {M : Y.Modules} {U : Y.Opens} {W : X.Opens}
    (a : OpenModuleFrame M U) (a' : OpenModuleFrame ((Scheme.Modules.pullback f).obj M) W)
    (h : W ≤ f ⁻¹ᵁ U) :
    pullSections f U W h (openFrameEquiv a le_rfl 1) =
      (pulledFrameUnit f a a' W h le_rfl : Γ(X,W)) • openFrameEquiv a' le_rfl 1 := by
  rw [pulledFrameUnit_val]
  exact frame_multiple _ _

private abbrev coefficient (b : A ⟶ B) {U : Y.Opens} (a : OpenModuleFrame A U)
    (c : OpenModuleFrame B U) : Γ(Y,U) :=
  (openFrameEquiv c le_rfl).symm (b.app U (openFrameEquiv a le_rfl 1))

private theorem pull_coefficient (f : X ⟶ Y) (b : A ⟶ B) {U : Y.Opens} {W : X.Opens}
    (h : W ≤ f ⁻¹ᵁ U) (a : OpenModuleFrame A U) (c : OpenModuleFrame B U)
    (a' : OpenModuleFrame ((Scheme.Modules.pullback f).obj A) W)
    (c' : OpenModuleFrame ((Scheme.Modules.pullback f).obj B) W) :
    (pulledFrameUnit f a a' W h le_rfl : Γ(X,W)) * coefficient ((Scheme.Modules.pullback f).map b) a' c' =
      f.appLE U W h (coefficient b a c) * (pulledFrameUnit f c c' W h le_rfl : Γ(X,W)) := by
  let β := (Scheme.Modules.pullback f).map b
  have H := pullSections_natural f b U W h (openFrameEquiv a le_rfl 1)
  have he : b.app U (openFrameEquiv a le_rfl 1) = coefficient b a c • openFrameEquiv c le_rfl 1 :=
    frame_multiple _ _
  rw [he,LinearMap.map_smulₛₗ,pull_generator_in_frame f a a' h,pull_generator_in_frame f c c' h] at H
  change (β.val.app (op W)).hom (_ • _) = _ at H
  rw [map_smul] at H
  have hh := congrArg (fun m ↦ (openFrameEquiv c' (le_refl W)).symm m) H
  rw [map_smul,map_smul,map_smul,LinearEquiv.symm_apply_apply,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_one] at hh
  exact hh

private theorem openIdeal_mul_unit {W : X.Opens} (a : Γ(X,W)) (b : Γ(X,W)ˣ) :
    openSectionIdeal W (a * b.val) = openSectionIdeal W a := by
  unfold openSectionIdeal
  rw [map_mul,Ideal.span_singleton_mul_right_unit (b.isUnit.map W.topIso.inv.hom)]

/-- Under corresponding local frames, the principal ideals of the old
and new coefficients agree even for an arbitrary nonflat base change. -/
theorem coefficientIdeal_pull (f : X ⟶ Y) (b : A ⟶ B) {U : Y.Opens} {W : X.Opens}
    (h : W ≤ f ⁻¹ᵁ U) (a : OpenModuleFrame A U) (c : OpenModuleFrame B U)
    (a' : OpenModuleFrame ((Scheme.Modules.pullback f).obj A) W)
    (c' : OpenModuleFrame ((Scheme.Modules.pullback f).obj B) W) :
    openSectionIdeal W (f.appLE U W h ((openFrameEquiv c le_rfl).symm (b.app U (openFrameEquiv a le_rfl 1)))) =
      openSectionIdeal W ((openFrameEquiv c' le_rfl).symm (((Scheme.Modules.pullback f).map b).app W (openFrameEquiv a' le_rfl 1))) := by
  let p := coefficient b a c
  let p' := coefficient ((Scheme.Modules.pullback f).map b) a' c'
  have eqn := pull_coefficient f b h a c a' c'
  calc
    _ = openSectionIdeal W (f.appLE U W h p * (pulledFrameUnit f c c' W h le_rfl).val) := (openIdeal_mul_unit _ _).symm
    _ = openSectionIdeal W ((pulledFrameUnit f a a' W h le_rfl).val * p') := congrArg (openSectionIdeal W) eqn.symm
    _ = _ := by rw [mul_comm,openIdeal_mul_unit]

private theorem framesAt {Z : Scheme.{u}} {L M N : Z.Modules}
    (hL : IsRankOneSchemeModule L) (hM : IsRankOneSchemeModule M) (hN : IsRankOneSchemeModule N) (z : Z) :
    ∃ U : Z.Opens, z ∈ U ∧ Nonempty (OpenModuleFrame L U) ∧
      Nonempty (OpenModuleFrame M U) ∧ Nonempty (OpenModuleFrame N U) := by
  obtain ⟨V,hv,⟨a⟩⟩ := hL z
  obtain ⟨W,hw,⟨c⟩⟩ := hM z
  obtain ⟨T,ht,⟨d⟩⟩ := hN z
  exact ⟨V ⊓ W ⊓ T,⟨⟨hv,hw⟩,ht⟩,⟨restrictOpenModuleFrame a (inf_le_left.trans inf_le_left)⟩,
    ⟨restrictOpenModuleFrame c (inf_le_left.trans inf_le_right)⟩,⟨restrictOpenModuleFrame d inf_le_right⟩⟩

/-- Formation of the actual zero ideal of a map between two line bundles
commutes with every base change between Noetherian schemes. No compatibility
is required between the two tensor inverses. -/
theorem mapSection_zero_comap [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
    (f : X ⟶ Y) (D : SchemeLineInverse A) (D' : SchemeLineInverse ((Scheme.Modules.pullback f).obj A))
    (b : A ⟶ B) (hA : IsRankOneSchemeModule A) (hB : IsRankOneSchemeModule B) :
    (sectionZeroIdeal (isRankOneSchemeModule_tensor hB D.line) (D.mapSection b)).comap f =
      sectionZeroIdeal (isRankOneSchemeModule_tensor (isRankOneSchemeModule_pullback f hB) D'.line)
        (D'.mapSection ((Scheme.Modules.pullback f).map b)) := by
  let hA' := isRankOneSchemeModule_pullback f hA
  let hB' := isRankOneSchemeModule_pullback f hB
  let U (x : X) := (framesAt hA hB D.line (f x)).choose
  have hu (x : X) := (framesAt hA hB D.line (f x)).choose_spec
  let V (x : X) := (framesAt hA' hB' D'.line x).choose
  have hv (x : X) := (framesAt hA' hB' D'.line x).choose_spec
  let W (x : X) := V x ⊓ f ⁻¹ᵁ U x
  have hw (x : X) : x ∈ W x := ⟨(hv x).1,(hu x).1⟩
  apply idealSheaf_eq_of_comap_cover W (fun x ↦ ⟨x,hw x⟩)
  intro x
  let h : W x ≤ f ⁻¹ᵁ U x := inf_le_right
  let a := (hu x).2.1.some
  let c := (hu x).2.2.1.some
  let d := (hu x).2.2.2.some
  let hV : W x ≤ V x := inf_le_left
  let a' := restrictOpenModuleFrame (hv x).2.1.some hV
  let c' := restrictOpenModuleFrame (hv x).2.2.1.some hV
  let d' := restrictOpenModuleFrame (hv x).2.2.2.some hV
  let I := sectionZeroIdeal (isRankOneSchemeModule_tensor hB D.line) (D.mapSection b)
  have : NoetherianSpace (W x).toScheme := (W x).ι.isOpenEmbedding.isInducing.noetherianSpace
  have : QuasiCompact (f.resLE (U x) (W x) h) := quasiCompact_of_noetherianSpace_source _
  have eqn : (I.comap f).comap (W x).ι = (I.comap (U x).ι).comap (f.resLE (U x) (W x) h) := by
    rw [← Scheme.IdealSheafData.comap_comp,← Scheme.IdealSheafData.comap_comp,Scheme.Hom.resLE_comp_ι]
  change (I.comap f).comap (W x).ι = _
  rw [eqn]
  dsimp only [I]
  rw [D.mapSection_zero_on_frame b hB ⟨⟨f x,(hu x).1⟩⟩ a c d,openSectionIdeal_resLE,
    D'.mapSection_zero_on_frame _ hB' ⟨⟨x,hw x⟩⟩ a' c' d']
  exact coefficientIdeal_pull f b h a c a' c'

/-- A global generator of a line sheaf has an invertible coordinate in
every local trivialization; this does not refer to residue-field values. -/
def GeneratesLine {L : Y.Modules} (v : Γ(L,⊤)) : Prop :=
  ∀ (U : Y.Opens) (a : OpenModuleFrame L U),
    IsUnit ((openFrameEquiv a le_rfl).symm (L.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op v))

/-- For an everywhere generating section of the source, the zero ideal of
a line morphism is exactly the zero ideal of its value on that section. -/
theorem mapSection_zero_of_generator [_root_.AlgebraicGeometry.IsNoetherian Y]
    (D : SchemeLineInverse A) (b : A ⟶ B) (hA : IsRankOneSchemeModule A) (hB : IsRankOneSchemeModule B)
    (v : Γ(A,⊤)) (hv : GeneratesLine v) :
    sectionZeroIdeal (isRankOneSchemeModule_tensor hB D.line) (D.mapSection b) =
      sectionZeroIdeal hB (b.app ⊤ v) := by
  let U (x : Y) := (framesAt hA hB D.line x).choose
  have hh (x : Y) := (framesAt hA hB D.line x).choose_spec
  apply idealSheaf_eq_of_comap_cover U (fun x ↦ ⟨x,(hh x).1⟩)
  intro x
  let a := (hh x).2.1.some
  let c := (hh x).2.2.1.some
  let d := (hh x).2.2.2.some
  let hc : Nonempty (U x) := ⟨⟨x,(hh x).1⟩⟩
  let v' := A.presheaf.map (homOfLE (show U x ≤ ⊤ from le_top)).op v
  let r := (openFrameEquiv a (le_refl (U x))).symm v'
  rw [D.mapSection_zero_on_frame b hB hc a c d,
    sectionZeroIdeal_restrict_frame hB _ (⟨U x,hc,c⟩ : RationalFrame B) le_rfl]
  have eqn : sectionFrameCoordinate (⟨U x,hc,c⟩ : RationalFrame B) (b.app ⊤ v) (U x) le_rfl =
      r * coefficient b a c := by
    unfold sectionFrameCoordinate
    rw [← hom_on_restricted_section]
    change (openFrameEquiv c le_rfl).symm ((b.val.app (op (U x))).hom v') = _
    conv_lhs => rw [frame_multiple (openFrameEquiv a (le_refl (U x))) v']
    rw [map_smul,map_smul,smul_eq_mul]
    rfl
  rw [eqn]
  unfold openSectionIdeal
  rw [map_mul,Ideal.span_singleton_mul_left_unit ((hv (U x) a).map (U x).topIso.inv.hom)]

/-- Transporting a section by a line isomorphism does not change its
scheme-theoretic vanishing ideal. -/
theorem sectionIdeal_iso [_root_.AlgebraicGeometry.IsNoetherian Y] {L N : Y.Modules}
    (e : L ≅ N) (hL : IsRankOneSchemeModule L) (hN : IsRankOneSchemeModule N) (v : Γ(L,⊤)) :
    sectionZeroIdeal hL v = sectionZeroIdeal hN (e.hom.app ⊤ v) := by
  let d (x : Y) := pointFrame hL x
  apply idealSheaf_eq_of_comap_cover (fun x ↦ (d x).U) (fun x ↦ ⟨x,mem_pointFrame hL x⟩)
  intro x
  let c : RationalFrame N := ⟨(d x).U,(d x).nonempty,openFramePostcompose e (d x).frame⟩
  rw [sectionZeroIdeal_restrict_frame hL _ (d x) le_rfl,sectionZeroIdeal_restrict_frame hN _ c (le_refl (d x).U)]
  apply congrArg (openSectionIdeal _)
  unfold sectionFrameCoordinate
  change _ = (openFrameEquiv (openFramePostcompose e (d x).frame) le_rfl).symm _
  rw [openFrameEquiv_postcompose,←hom_on_restricted_section]
  let w := L.presheaf.map (homOfLE (show (d x).U ≤ ⊤ from le_top)).op v
  change _ = (openFrameEquiv (d x).frame le_rfl).symm ((schemeModuleIsoEquiv e (d x).U).symm ((schemeModuleIsoEquiv e (d x).U) w))
  rw [LinearEquiv.symm_apply_apply]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SchemeLineInverse
