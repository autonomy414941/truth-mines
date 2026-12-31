module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.DenseModuleSite
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective

/-!
# The tensor of sheaves of modules on a dense subsite

The tensor of sheaves is the associated module sheaf of the pointwise
presheaf tensor. It is not defined as the tensor of sections over an
arbitrary open set. The canonical map from the restricted presheaf tensor
to the restriction of the sheaf tensor is locally bijective: this follows by
cocontinuity from the sheafification unit on the large site.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor Opposite
open scoped MonoidalCategory TensorProduct

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite

universe u

variable {C D : Type u} [Category.{u} C] [Category.{u} D]
variable {J : GrothendieckTopology C} {K : GrothendieckTopology D}

abbrev underlyingRing (R : Sheaf K CommRingCat.{u}) : Sheaf K RingCat.{u} :=
  (sheafCompose K (forget₂ CommRingCat RingCat)).obj R

/-- The standard pointwise tensor applied to the underlying presheaves. -/
abbrev sectionTensor (R : Sheaf K CommRingCat.{u})
    (M N : SheafOfModules.{u} (underlyingRing R)) :
    PresheafOfModules.{u} (underlyingRing R).obj :=
  PresheafOfModulesOfCommRing.Monoidal.tensorObj (R := R.obj) M.val N.val

/-- The pointwise tensor of arbitrary module-sheaf morphisms. -/
abbrev sectionTensorMap (R : Sheaf K CommRingCat.{u})
    {M N M' N' : SheafOfModules.{u} (underlyingRing R)} (e : M ⟶ M') (g : N ⟶ N') :
    sectionTensor R M N ⟶ sectionTensor R M' N' :=
  MonoidalCategory.tensorHom (C := PresheafOfModulesOfCommRing.{u} R.obj) e.val g.val

/-- The tensor of the underlying presheaf isomorphisms. -/
abbrev sectionTensorIso (R : Sheaf K CommRingCat.{u})
    {M N M' N' : SheafOfModules.{u} (underlyingRing R)}
    (e : M ≅ M') (g : N ≅ N') : sectionTensor R M N ≅ sectionTensor R M' N' :=
  MonoidalCategory.tensorIso (C := PresheafOfModulesOfCommRing.{u} R.obj)
    ((SheafOfModules.forget (underlyingRing R)).mapIso e)
    ((SheafOfModules.forget (underlyingRing R)).mapIso g)

/-- A pointwise tensor which already satisfies descent, with no sheafification. -/
def pointwiseTensorSheaf (R : Sheaf K CommRingCat.{u})
    (M N : SheafOfModules.{u} (underlyingRing R))
    (h : Presheaf.IsSheaf K (sectionTensor R M N).presheaf) :
    SheafOfModules.{u} (underlyingRing R) :=
  ⟨sectionTensor R M N, h⟩

/-- The pointwise map when both tensor presheaves already satisfy descent. -/
def pointwiseTensorSheafMap (R : Sheaf K CommRingCat.{u})
    {M N M' N' : SheafOfModules.{u} (underlyingRing R)} (e : M ⟶ M') (g : N ⟶ N')
    (h : Presheaf.IsSheaf K (sectionTensor R M N).presheaf)
    (h' : Presheaf.IsSheaf K (sectionTensor R M' N').presheaf) :
    pointwiseTensorSheaf R M N h ⟶ pointwiseTensorSheaf R M' N' h' :=
  ⟨sectionTensorMap R e g⟩

/-- The isomorphism on two pointwise tensors known to be sheaves. -/
def pointwiseTensorSheafIso (R : Sheaf K CommRingCat.{u})
    {M N M' N' : SheafOfModules.{u} (underlyingRing R)}
    (e : M ≅ M') (g : N ≅ N')
    (h : Presheaf.IsSheaf K (sectionTensor R M N).presheaf)
    (h' : Presheaf.IsSheaf K (sectionTensor R M' N').presheaf) :
    pointwiseTensorSheaf R M N h ≅ pointwiseTensorSheaf R M' N' h' :=
  (SheafOfModules.fullyFaithfulForget (underlyingRing R)).preimageIso (sectionTensorIso R e g)

section Tensor

variable (R : Sheaf K CommRingCat.{u})
variable [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The actual sheafification functor over a fixed ring sheaf. -/
abbrev moduleSheafification :
    PresheafOfModules.{u} (underlyingRing R).obj ⥤ SheafOfModules.{u} (underlyingRing R) :=
  PresheafOfModules.sheafification (R := underlyingRing R) (𝟙 (underlyingRing R).obj)

/-- The actual module sheafification adjunction over the given ring sheaf. -/
abbrev moduleSheafifyAdj :=
  PresheafOfModules.sheafificationAdjunction (R := underlyingRing R) (𝟙 (underlyingRing R).obj)

instance moduleSheafification_isLeftAdjoint : (moduleSheafification R).IsLeftAdjoint :=
  (moduleSheafifyAdj R).isLeftAdjoint

instance moduleSheafification_preservesFiniteLimits [HasSheafify K AddCommGrpCat.{u}] :
    Limits.PreservesFiniteLimits (moduleSheafification R) :=
  inferInstanceAs (Limits.PreservesFiniteLimits
    (PresheafOfModules.sheafification (R := underlyingRing R) (𝟙 (underlyingRing R).obj)))

/-- The sheaf tensor, sectionwise tensor followed by module sheafification. -/
def sheafTensor (M N : SheafOfModules.{u} (underlyingRing R)) :
    SheafOfModules.{u} (underlyingRing R) :=
  (moduleSheafification R).obj (sectionTensor R M N)

/-- The action of the genuine sheaf tensor on module-sheaf morphisms. -/
def sheafTensorMap {M N M' N' : SheafOfModules.{u} (underlyingRing R)}
    (e : M ⟶ M') (g : N ⟶ N') : sheafTensor R M N ⟶ sheafTensor R M' N' :=
  (moduleSheafification R).map (sectionTensorMap R e g)

/-- The tensor isomorphism obtained by sheafifying the actual presheaf tensor of
module isomorphisms. -/
def sheafTensorIso {M N M' N' : SheafOfModules.{u} (underlyingRing R)}
    (e : M ≅ M') (g : N ≅ N') :
    sheafTensor R M N ≅ sheafTensor R M' N' :=
  (PresheafOfModules.sheafification (𝟙 (underlyingRing R).obj)).mapIso
    (sectionTensorIso R e g)

end Tensor

section Comparison

variable (G : C ⥤ D) [G.IsContinuous J K] [G.IsCocontinuous J K]
variable (R : Sheaf K CommRingCat.{u})

abbrev smallCommRing : Sheaf J CommRingCat.{u} :=
  (G.sheafPushforwardContinuous CommRingCat J K).obj R

abbrev commModuleRestriction : SheafOfModules.{u} (underlyingRing R) ⥤
    SheafOfModules.{u} (underlyingRing (smallCommRing (J := J) G R)) :=
  restriction (J := J) G (underlyingRing R)

abbrev presheafRestriction : PresheafOfModules.{u} (underlyingRing R).obj ⥤
    PresheafOfModules.{u} (underlyingRing (smallCommRing (J := J) G R)).obj :=
  PresheafOfModules.pushforward (F := G) (𝟙 (smallRing (J := J) G (underlyingRing R)).obj)

set_option backward.isDefEq.respectTransparency false in
/-- The sectionwise tensor commutes with precomposition and identity restriction of scalars.
This is the identity-scalar variant of the monoidal structure on
`PresheafOfModules.pushforward₀OfCommRingCat` in Mathlib's
`ModuleCat.Presheaf.PushforwardZeroMonoidal`. -/
def presheafTensorRestriction (M N : SheafOfModules.{u} (underlyingRing R)) :
    sectionTensor (smallCommRing (J := J) G R)
      ((commModuleRestriction (J := J) G R).obj M)
      ((commModuleRestriction (J := J) G R).obj N) ≅
    (presheafRestriction (J := J) G R).obj
      (sectionTensor R M N) :=
  PresheafOfModules.isoMk (fun _ => Iso.refl _) (fun _ _ _ => rfl)

variable [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

set_option backward.isDefEq.respectTransparency false in
/-- On the basis, the canonical presheaf map into the restriction of the sheaf
tensor: identity on tensors before the sheafification unit. -/
def tensorUnitOnBasis (M N : SheafOfModules.{u} (underlyingRing R)) :
    sectionTensor (smallCommRing (J := J) G R)
      ((commModuleRestriction (J := J) G R).obj M)
      ((commModuleRestriction (J := J) G R).obj N) ⟶
    ((commModuleRestriction (J := J) G R).obj (sheafTensor R M N)).val :=
  (presheafTensorRestriction (J := J) G R M N).hom ≫
    (presheafRestriction (J := J) G R).map ((moduleSheafifyAdj R).unit.app
      (sectionTensor R M N))

set_option backward.isDefEq.respectTransparency false in
/-- The canonical presheaf tensor comparison is a local isomorphism. -/
theorem tensorUnitOnBasis_local (M N : SheafOfModules.{u} (underlyingRing R)) :
    J.W ((PresheafOfModules.toPresheaf _).map (tensorUnitOnBasis (J := J) G R M N)) := by
  let P := sectionTensor R M N
  let f := (moduleSheafifyAdj R).unit.app P
  let α := CategoryTheory.toSheafify K P.presheaf
  let W := PresheafOfModules.toPresheaf (underlyingRing (smallCommRing (J := J) G R)).obj
  let a := (presheafTensorRestriction (J := J) G R M N).hom
  have heq : W.map ((presheafRestriction (J := J) G R).map f) = whiskerLeft G.op α := rfl
  let := Presheaf.isLocallyInjective_whisker J K G α
  let := Presheaf.isLocallySurjective_whisker J K G α
  let : Presheaf.IsLocallyInjective J (W.map ((presheafRestriction (J := J) G R).map f)) :=
    by rw [heq]; infer_instance
  let : Presheaf.IsLocallySurjective J (W.map ((presheafRestriction (J := J) G R).map f)) := by
    rw [heq]
    infer_instance
  change J.W (W.map (a ≫ (presheafRestriction (J := J) G R).map f))
  rw [Functor.map_comp]
  exact J.W_of_isLocallyBijective _

set_option backward.isDefEq.respectTransparency false in
/-- When the chart tensor itself satisfies descent, it is the restriction of
the actual sheaf tensor. The comparison is induced by the sheafification unit. -/
def pointwiseRestrictTensorIso (M N : SheafOfModules.{u} (underlyingRing R))
    (h : Presheaf.IsSheaf J (sectionTensor (smallCommRing (J := J) G R)
      ((commModuleRestriction (J := J) G R).obj M)
      ((commModuleRestriction (J := J) G R).obj N)).presheaf) :
    pointwiseTensorSheaf (smallCommRing (J := J) G R)
      ((commModuleRestriction (J := J) G R).obj M)
      ((commModuleRestriction (J := J) G R).obj N) h ≅
    (commModuleRestriction (J := J) G R).obj (sheafTensor R M N) := by
  let S := underlyingRing (smallCommRing (J := J) G R)
  let F := SheafOfModules.toSheaf S
  let Y := (commModuleRestriction (J := J) G R).obj (sheafTensor R M N)
  let U := pointwiseTensorSheaf (smallCommRing (J := J) G R)
    ((commModuleRestriction (J := J) G R).obj M)
    ((commModuleRestriction (J := J) G R).obj N) h
  let φ : U ⟶ Y :=
    ⟨tensorUnitOnBasis (J := J) G R M N⟩
  have w := tensorUnitOnBasis_local (J := J) G R M N
  haveI : IsIso (F.map φ) := by
    apply (Sheaf.isLocallyBijective_iff_isIso (F.map φ)).mp
    exact (J.W_iff_isLocallyBijective _).mp w
  letI : IsIso φ := isIso_of_reflects_iso φ F
  exact asIso φ

set_option backward.isDefEq.respectTransparency false in
omit [G.IsCocontinuous J K] [HasWeakSheafify K AddCommGrpCat.{u}]
  [K.WEqualsLocallyBijective AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
theorem tensorRestriction_natural {M N M' N' : SheafOfModules.{u} (underlyingRing R)}
    (e : M ⟶ M') (g : N ⟶ N') :
    (sectionTensorMap (smallCommRing (J := J) G R)
      ((commModuleRestriction (J := J) G R).map e)
      ((commModuleRestriction (J := J) G R).map g)) ≫
        (presheafTensorRestriction (J := J) G R M' N').hom =
    (presheafTensorRestriction (J := J) G R M N).hom ≫
      (presheafRestriction (J := J) G R).map (sectionTensorMap R e g) := by
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [G.IsCocontinuous J K] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
/-- Naturality of the comparison with respect to morphisms of the tensor
factors. This is naturality of the existing module sheafification unit. -/
theorem tensorUnitOnBasis_natural {M N M' N' : SheafOfModules.{u} (underlyingRing R)}
    (e : M ⟶ M') (g : N ⟶ N') :
    (sectionTensorMap (smallCommRing (J := J) G R)
      ((commModuleRestriction (J := J) G R).map e)
      ((commModuleRestriction (J := J) G R).map g)) ≫
        tensorUnitOnBasis (J := J) G R M' N' =
    tensorUnitOnBasis (J := J) G R M N ≫
      ((commModuleRestriction (J := J) G R).map (sheafTensorMap R e g)).val := by
  let F := presheafRestriction (J := J) G R
  let ad := moduleSheafifyAdj R
  let L := PresheafOfModules.sheafification (R := underlyingRing R) (𝟙 (underlyingRing R).obj)
  let H := SheafOfModules.forget (underlyingRing R) ⋙
    PresheafOfModules.restrictScalars (𝟙 (underlyingRing R).obj)
  let t := (sectionTensorMap R e g)
  let a := (presheafTensorRestriction (J := J) G R M N).hom
  let a' := (presheafTensorRestriction (J := J) G R M' N').hom
  let s := (sectionTensorMap (smallCommRing (J := J) G R)
    ((commModuleRestriction (J := J) G R).map e)
    ((commModuleRestriction (J := J) G R).map g))
  change s ≫ a' ≫ F.map (ad.unit.app _) = (a ≫ F.map (ad.unit.app _)) ≫
    F.map (H.map (L.map t))
  have hw : t ≫ ad.unit.app (sectionTensor R M' N') =
      ad.unit.app (sectionTensor R M N) ≫ H.map (L.map t) := by
    have hn := ad.unit.naturality t
    change t ≫ ad.unit.app _ = ad.unit.app _ ≫ H.map (L.map t) at hn
    exact hn
  rw [← Category.assoc, tensorRestriction_natural (J := J) G R e g, Category.assoc,
    Category.assoc]
  change a ≫ F.map t ≫ F.map (ad.unit.app (sectionTensor R M' N')) =
    a ≫ F.map (ad.unit.app (sectionTensor R M N)) ≫ F.map (H.map (L.map t))
  rw [← F.map_comp, ← F.map_comp]
  exact congrArg (fun z => a ≫ F.map z) hw

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the basis tensor presentation with respect to morphisms of the factors. -/
theorem pointwiseRestrictTensorIso_natural
    {M N M' N' : SheafOfModules.{u} (underlyingRing R)}
    (e : M ⟶ M') (g : N ⟶ N')
    (h : Presheaf.IsSheaf J (sectionTensor (smallCommRing (J := J) G R)
      ((commModuleRestriction (J := J) G R).obj M)
      ((commModuleRestriction (J := J) G R).obj N)).presheaf)
    (h' : Presheaf.IsSheaf J (sectionTensor (smallCommRing (J := J) G R)
      ((commModuleRestriction (J := J) G R).obj M')
      ((commModuleRestriction (J := J) G R).obj N')).presheaf) :
    (pointwiseTensorSheafMap (smallCommRing (J := J) G R)
        ((commModuleRestriction (J := J) G R).map e)
        ((commModuleRestriction (J := J) G R).map g) h h') ≫
      (pointwiseRestrictTensorIso (J := J) G R M' N' h').hom =
    (pointwiseRestrictTensorIso (J := J) G R M N h).hom ≫
      (commModuleRestriction (J := J) G R).map (sheafTensorMap R e g) := by
  apply SheafOfModules.Hom.ext
  exact tensorUnitOnBasis_natural (J := J) G R e g


end Comparison

section Presentation

variable (G : C ⥤ D) [G.IsLocallyFull K] [G.IsCoverDense K] [G.IsDenseSubsite J K]
variable (R : Sheaf K CommRingCat.{u})
variable [HasWeakSheafify K AddCommGrpCat.{u}] [K.WEqualsLocallyBijective AddCommGrpCat.{u}]
variable [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

local notation "S₀" => smallCommRing (J := J) G R
local notation "E₀" => denseModuleSheafEquiv (J := J) G (underlyingRing R)
local notation "Mod₀" => SheafOfModules (underlyingRing S₀)

set_option backward.isDefEq.respectTransparency false in
/-- Canonical basis comparison for factors transported by dense descent. -/
def denseTensorAtBasis (M N : Mod₀)
    (h : Presheaf.IsSheaf J (sectionTensor S₀ M N).presheaf) :
    pointwiseTensorSheaf S₀ M N h ≅
      (E₀).inverse.obj (sheafTensor R ((E₀).functor.obj M) ((E₀).functor.obj N)) := by
  let e := (E₀).unitIso.app M
  let g := (E₀).unitIso.app N
  let h' := (Presheaf.isSheaf_of_iso_iff ((PresheafOfModules.toPresheaf _).mapIso
    (sectionTensorIso S₀ e g))).mp h
  exact pointwiseTensorSheafIso S₀ e g h h' ≪≫
    pointwiseRestrictTensorIso (J := J) G R ((E₀).functor.obj M) ((E₀).functor.obj N) h'

set_option backward.isDefEq.respectTransparency false in
/-- The descended tensor of chart modules is the actual sheaf tensor when
the chart tensor presheaf is already a sheaf. -/
def denseTensorPresentation (M N : Mod₀)
    (h : Presheaf.IsSheaf J (sectionTensor S₀ M N).presheaf) :
    (E₀).functor.obj (pointwiseTensorSheaf S₀ M N h) ≅
      sheafTensor R ((E₀).functor.obj M) ((E₀).functor.obj N) :=
  (E₀).functor.mapIso (denseTensorAtBasis G R M N h) ≪≫ (E₀).counitIso.app _

set_option backward.isDefEq.respectTransparency false in
omit [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
theorem sectionTensorMap_comp (T : Sheaf J CommRingCat.{u})
    {M N M' N' M'' N'' : SheafOfModules.{u} (underlyingRing T)}
    (e : M ⟶ M') (g : N ⟶ N') (e' : M' ⟶ M'') (g' : N' ⟶ N'') :
    sectionTensorMap T e g ≫ sectionTensorMap T e' g' = sectionTensorMap T (e ≫ e') (g ≫ g') :=
  MonoidalCategory.tensorHom_comp_tensorHom (C := PresheafOfModulesOfCommRing.{u} T.obj)
    e.val g.val e'.val g'.val

set_option backward.isDefEq.respectTransparency false in
theorem denseTensorAtBasis_natural {M N M' N' : Mod₀} (e : M ⟶ M') (g : N ⟶ N')
    (h : Presheaf.IsSheaf J (sectionTensor S₀ M N).presheaf)
    (h' : Presheaf.IsSheaf J (sectionTensor S₀ M' N').presheaf) :
    pointwiseTensorSheafMap S₀ e g h h' ≫ (denseTensorAtBasis G R M' N' h').hom =
    (denseTensorAtBasis G R M N h).hom ≫
      (E₀).inverse.map (sheafTensorMap R ((E₀).functor.map e) ((E₀).functor.map g)) := by
  let a := (E₀).unitIso.app M
  let b := (E₀).unitIso.app N
  let a' := (E₀).unitIso.app M'
  let b' := (E₀).unitIso.app N'
  let eL := (E₀).functor.map e
  let gL := (E₀).functor.map g
  let eR := (E₀).inverse.map eL
  let gR := (E₀).inverse.map gL
  let h0 := (Presheaf.isSheaf_of_iso_iff ((PresheafOfModules.toPresheaf _).mapIso
    (sectionTensorIso S₀ a b))).mp h
  let h1 := (Presheaf.isSheaf_of_iso_iff ((PresheafOfModules.toPresheaf _).mapIso
    (sectionTensorIso S₀ a' b'))).mp h'
  have ha : e ≫ a'.hom = a.hom ≫ eR := (E₀).unitIso.hom.naturality e
  have hb : g ≫ b'.hom = b.hom ≫ gR := (E₀).unitIso.hom.naturality g
  have hTensor :
      pointwiseTensorSheafMap S₀ e g h h' ≫
        (pointwiseTensorSheafIso S₀ a' b' h' h1).hom =
      (pointwiseTensorSheafIso S₀ a b h h0).hom ≫
        pointwiseTensorSheafMap S₀ eR gR h0 h1 := by
    apply SheafOfModules.Hom.ext
    change sectionTensorMap S₀ e g ≫ sectionTensorMap S₀ a'.hom b'.hom =
      sectionTensorMap S₀ a.hom b.hom ≫ sectionTensorMap S₀ eR gR
    rw [sectionTensorMap_comp, sectionTensorMap_comp, ha, hb]
  let c := (pointwiseRestrictTensorIso (J := J) G R ((E₀).functor.obj M) ((E₀).functor.obj N) h0).hom
  let c' :=
    (pointwiseRestrictTensorIso (J := J) G R ((E₀).functor.obj M') ((E₀).functor.obj N') h1).hom
  let k := sheafTensorMap R eL gL
  have hn : pointwiseTensorSheafMap S₀ eR gR h0 h1 ≫ c' =
      c ≫ (E₀).inverse.map k :=
    pointwiseRestrictTensorIso_natural (J := J) G R eL gL h0 h1
  change _ ≫ (pointwiseTensorSheafIso S₀ a' b' h' h1).hom ≫ c' =
    ((pointwiseTensorSheafIso S₀ a b h h0).hom ≫ c) ≫ (E₀).inverse.map k
  rw [← Category.assoc, hTensor, Category.assoc, hn, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the sheaf tensor presentation with respect to arbitrary morphisms of the factors. -/
theorem denseTensorPresentation_map {M N M' N' : Mod₀} (e : M ⟶ M') (g : N ⟶ N')
    (h : Presheaf.IsSheaf J (sectionTensor S₀ M N).presheaf)
    (h' : Presheaf.IsSheaf J (sectionTensor S₀ M' N').presheaf) :
    (E₀).functor.map (pointwiseTensorSheafMap S₀ e g h h') ≫
      (denseTensorPresentation G R M' N' h').hom =
    (denseTensorPresentation G R M N h).hom ≫
      (sheafTensorMap R ((E₀).functor.map e) ((E₀).functor.map g)) := by
  let k := (sheafTensorMap R ((E₀).functor.map e) ((E₀).functor.map g))
  change _ ≫ (E₀).functor.map (denseTensorAtBasis G R M' N' h').hom ≫
        (E₀).counitIso.hom.app _ =
    ((E₀).functor.map (denseTensorAtBasis G R M N h).hom ≫ (E₀).counitIso.hom.app _) ≫ k
  have hn : (E₀).functor.map ((E₀).inverse.map k) ≫ (E₀).counitIso.hom.app _ =
      (E₀).counitIso.hom.app _ ≫ k := (E₀).counitIso.hom.naturality k
  rw [← Category.assoc, ← Functor.map_comp, denseTensorAtBasis_natural G R e g h h',
    Functor.map_comp, Category.assoc, hn, Category.assoc]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of the sheaf tensor presentation with respect to isomorphisms of the factors. -/
theorem denseTensorPresentation_natural {M N M' N' : Mod₀} (e : M ≅ M') (g : N ≅ N')
    (h : Presheaf.IsSheaf J (sectionTensor S₀ M N).presheaf)
    (h' : Presheaf.IsSheaf J (sectionTensor S₀ M' N').presheaf) :
    (E₀).functor.map (pointwiseTensorSheafIso S₀ e g h h').hom ≫
      (denseTensorPresentation G R M' N' h').hom =
    (denseTensorPresentation G R M N h).hom ≫
      (sheafTensorIso R ((E₀).functor.mapIso e) ((E₀).functor.mapIso g)).hom :=
  denseTensorPresentation_map G R e.hom g.hom h h'

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the comparison recovers the basis map via the equivalence unit. -/
theorem denseTensorPresentation_unit (M N : Mod₀)
    (h : Presheaf.IsSheaf J (sectionTensor S₀ M N).presheaf) :
    (E₀).unit.app (pointwiseTensorSheaf S₀ M N h) ≫
        (E₀).inverse.map (denseTensorPresentation G R M N h).hom =
      (denseTensorAtBasis G R M N h).hom := by
  let E := E₀
  let T := pointwiseTensorSheaf S₀ M N h
  let Y := sheafTensor R (E.functor.obj M) (E.functor.obj N)
  let t := (denseTensorAtBasis G R M N h).hom
  change E.unit.app T ≫ E.inverse.map (E.functor.map t ≫ E.counit.app Y) = t
  rw [Functor.map_comp, ← Category.assoc, E.unit_naturality t, Category.assoc,
    E.unit_inverse_comp Y, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- After restriction, the transported pairing recovers the original pairing,
under the canonical tensor comparison and the target comparison. -/
theorem denseTensorPresentation_pairing (M N Q : Mod₀)
    (h : Presheaf.IsSheaf J (sectionTensor S₀ M N).presheaf)
    (p : pointwiseTensorSheaf S₀ M N h ⟶ Q) :
    (denseTensorAtBasis G R M N h).hom ≫
        (E₀).inverse.map ((denseTensorPresentation G R M N h).inv ≫ (E₀).functor.map p) ≫
        (E₀).unitInv.app Q = p := by
  let E := E₀
  let T := pointwiseTensorSheaf S₀ M N h
  let t := (denseTensorAtBasis G R M N h).hom
  let c := denseTensorPresentation G R M N h
  let p' := c.inv ≫ E.functor.map p
  change t ≫ E.inverse.map p' ≫ E.unitInv.app Q = p
  have hmap : E.inverse.map c.hom ≫ E.inverse.map p' = E.inverse.map (E.functor.map p) := by
    rw [← Functor.map_comp, show c.hom ≫ p' = E.functor.map p from c.hom_inv_id_assoc _]
  have ht : t = E.unit.app T ≫ E.inverse.map c.hom := (denseTensorPresentation_unit G R M N h).symm
  rw [ht]
  change (E.unit.app T ≫ E.inverse.map c.hom) ≫ E.inverse.map p' ≫ E.unitInv.app Q = p
  rw [Category.assoc, ← Category.assoc (E.inverse.map c.hom), hmap,
    ← Category.assoc, E.unit_naturality p, Category.assoc]
  simp only [Equivalence.unit, Equivalence.unitInv, Iso.hom_inv_id_app]
  change p ≫ 𝟙 Q = p
  exact Category.comp_id p

set_option backward.isDefEq.respectTransparency false in
/-- The basis comparison sends a pure tensor to the actual sheafification unit
on the two lifted chart sections. -/
theorem denseTensorAtBasis_tmul (M N : Mod₀)
    (h : Presheaf.IsSheaf J (sectionTensor S₀ M N).presheaf)
    (U : Cᵒᵖ) (x : M.val.obj U) (y : N.val.obj U) :
    (denseTensorAtBasis G R M N h).hom.val.app U
      (x ⊗ₜ[(smallCommRing (J := J) G R).obj.obj U] y) =
    ((moduleSheafifyAdj R).unit.app
      (sectionTensor R ((E₀).functor.obj M) ((E₀).functor.obj N))).app (G.op.obj U)
        (((E₀).unit.app M).val.app U x ⊗ₜ[R.obj.obj (G.op.obj U)] ((E₀).unit.app N).val.app U y) := by
  let E := E₀
  let a := E.unitIso.app M
  let b := E.unitIso.app N
  let u := ((moduleSheafifyAdj R).unit.app (sectionTensor R (E.functor.obj M) (E.functor.obj N))).app
    (G.op.obj U)
  have ht : (sectionTensorIso S₀ a b).hom.app U
        (x ⊗ₜ[(smallCommRing (J := J) G R).obj.obj U] y) =
      (a.hom.val.app U x ⊗ₜ[R.obj.obj (G.op.obj U)] b.hom.val.app U y) := by
    let A := (smallCommRing (J := J) G R).obj.obj U
    change (MonoidalCategory.tensorHom (C := ModuleCat A) (a.hom.val.app U) (b.hom.val.app U))
      (x ⊗ₜ[A] y) = _
    exact ModuleCat.MonoidalCategory.tensorHom_tmul (R := A) (a.hom.val.app U) (b.hom.val.app U) x y
  change u ((sectionTensorIso S₀ a b).hom.app U
    (x ⊗ₜ[(smallCommRing (J := J) G R).obj.obj U] y)) = _
  exact congrArg (fun z => u z) ht


end Presentation


end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR.DenseModuleSite
