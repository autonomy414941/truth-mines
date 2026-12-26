module
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Adjunction.Mates

/-! # Affine quasi-coherent module comparisons

The full functorial comparison of the Stacks Project, Lemma 26.7.3
(tag 01I9), between pullback and extension of scalars and between direct
image and restriction of scalars. It is stated both on actual module
sheaves and on Mathlib's native full subcategory of quasi-coherent ones.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace AlgebraicGeometry
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- Global sections commute with affine pushforward, with restriction of scalars. -/
def gammaPushforwardIso :
    Scheme.Modules.pushforward (Spec.map φ) ⋙ AlgebraicGeometry.moduleSpecΓFunctor (R := R) ≅
      AlgebraicGeometry.moduleSpecΓFunctor (R := S) ⋙ ModuleCat.restrictScalars φ.hom :=
  NatIso.ofComponents (fun M ↦ by
    let E := TopCat.Sheaf.forget (ModuleCat R) (Spec R) ⋙
      (evaluation _ _).obj (.op ⊤)
    refine E.mapIso ((AlgebraicGeometry.pushforwardCompModulesSpecToSheafIso φ).app M) ≪≫
      eqToIso ?_
    rfl)
    (fun {M N} g ↦ by
      ext m
      rfl)

end TruthMines.Core.AlgebraicGeometry.AffineModuleDescent

namespace TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- Derived from the actual right-adjoint comparison by the native mates
correspondence, not by choosing a new pullback of a module. -/
def tildePullbackIso :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ) ≅
      ModuleCat.extendScalars φ.hom ⋙ tilde.functor S :=
  ((conjugateIsoEquiv
    ((tilde.adjunction (R := R)).comp (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ)))
    ((ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := S)))).symm
      (gammaPushforwardIso φ)).symm

/-- Pushforward of an associated module has the actual global sections
obtained by restricting scalars on the original module. -/
def tildePushforwardGammaIso :
    (tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map φ)) ⋙
      moduleSpecΓFunctor (R := R) ≅ ModuleCat.restrictScalars φ.hom :=
  Functor.associator (tilde.functor S) (Scheme.Modules.pushforward (Spec.map φ))
    (moduleSpecΓFunctor (R := R)) ≪≫
  Functor.isoWhiskerLeft (tilde.functor S) (gammaPushforwardIso φ) ≪≫
  (Functor.associator (tilde.functor S) (moduleSpecΓFunctor (R := S))
    (ModuleCat.restrictScalars φ.hom)).symm ≪≫
  Functor.isoWhiskerRight (tilde.toTildeΓNatIso (R := S)).symm
    (ModuleCat.restrictScalars φ.hom) ≪≫ Functor.leftUnitor _

/-- The usual tilde counit is an isomorphism on the pushforward along an
affine morphism of an associated module. -/
def tildePushforwardCounitIso :
    (tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map φ)) ⋙
      (moduleSpecΓFunctor (R := R) ⋙ tilde.functor R) ≅
      tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map φ) := by
  let T := tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map φ)
  let c : T ⋙ (moduleSpecΓFunctor (R := R) ⋙ tilde.functor R) ⟶ T :=
    Functor.whiskerLeft T (tilde.adjunction (R := R)).counit ≫ T.rightUnitor.hom
  letI : ∀ M, IsIso (c.app M) := fun M ↦ by
    change IsIso ((tilde.adjunction (R := R)).counit.app (T.obj M) ≫ 𝟙 _)
    rw [Category.comp_id]
    exact isIso_fromTildeΓ_pushforward φ (tilde M)
  letI : IsIso c := (NatTrans.isIso_iff_isIso_app c).2 inferInstance
  exact asIso c

/-- Direct image of associated modules is associated to the actual
restriction-of-scalars functor. -/
def tildePushforwardIso :
    tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map φ) ≅
      ModuleCat.restrictScalars φ.hom ⋙ tilde.functor R :=
  (tildePushforwardCounitIso φ).symm ≪≫
    (Functor.associator (tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map φ))
      (moduleSpecΓFunctor (R := R)) (tilde.functor R)).symm ≪≫
      Functor.isoWhiskerRight (tildePushforwardGammaIso φ) (tilde.functor R)

/-- Pullback along a morphism of affine schemes preserves quasi-coherence. -/
theorem pullback_isQuasicoherent (M : (Spec R).Modules) [M.IsQuasicoherent] :
    ((Scheme.Modules.pullback (Spec.map φ)).obj M).IsQuasicoherent := by
  let e := (Scheme.Modules.pullback (Spec.map φ)).mapIso (asIso M.fromTildeΓ).symm ≪≫
    (tildePullbackIso φ).app ((moduleSpecΓFunctor (R := R)).obj M)
  have h : ((tilde.functor S).obj ((ModuleCat.extendScalars φ.hom).obj
    ((moduleSpecΓFunctor (R := R)).obj M))).IsQuasicoherent := inferInstance
  exact (SheafOfModules.isQuasicoherent (Spec S).ringCatSheaf).prop_of_iso e.symm h

/-- Direct image along a morphism of affine schemes preserves quasi-coherence. -/
theorem pushforward_isQuasicoherent (M : (Spec S).Modules) [M.IsQuasicoherent] :
    ((Scheme.Modules.pushforward (Spec.map φ)).obj M).IsQuasicoherent :=
  (isQuasicoherent_iff_isIso_fromTildeΓ _).2 (isIso_fromTildeΓ_pushforward φ M)

end TruthMines.Core.AlgebraicGeometry.AffineModuleDescent

namespace TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
open CategoryTheory CategoryTheory.Limits Opposite TopCat TopologicalSpace AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

abbrev affineQCProperty (R : CommRingCat.{u}) :=
  SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf

abbrev affineQC (R : CommRingCat.{u}) := (affineQCProperty R).FullSubcategory

variable {R S : CommRingCat.{u}} (φ : R ⟶ S)

/-- The actual pullback on the native full subcategory of quasi-coherent
module sheaves on affine schemes. -/
def qcPullback : affineQC R ⥤ affineQC S :=
  (affineQCProperty S).lift ((affineQCProperty R).ι ⋙ Scheme.Modules.pullback (Spec.map φ))
    (fun M ↦ by
      let : M.obj.IsQuasicoherent := M.property
      exact pullback_isQuasicoherent φ M.obj)

/-- The actual direct image on the native full subcategory of
quasi-coherent module sheaves on affine schemes. -/
def qcPushforward : affineQC S ⥤ affineQC R :=
  (affineQCProperty R).lift ((affineQCProperty S).ι ⋙ Scheme.Modules.pushforward (Spec.map φ))
    (fun M ↦ by
      let : M.obj.IsQuasicoherent := M.property
      exact pushforward_isQuasicoherent φ M.obj)

/-- Stacks 01I9 (1) at the level of the actual affine quasi-coherent
categories and the canonical tilde equivalences. -/
def qcPullbackTildeIso :
    (tildeEquiv (R := R)).functor ⋙ qcPullback φ ≅
      ModuleCat.extendScalars φ.hom ⋙ (tildeEquiv (R := S)).functor :=
  NatIso.ofComponents
    (fun M ↦ (affineQCProperty S).isoMk ((tildePullbackIso φ).app M))
    (fun a ↦ (affineQCProperty S).hom_ext ((tildePullbackIso φ).hom.naturality a))

/-- The inverse canonical equivalences, global sections, identify
pullback with extension of scalars, not merely on chosen trivializations. -/
def qcPullbackGammaIso :
    qcPullback φ ⋙ (tildeEquiv (R := S)).inverse ≅
      (tildeEquiv (R := R)).inverse ⋙ ModuleCat.extendScalars φ.hom :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (tildeEquiv (R := R)).counitIso.symm _ ≪≫
      Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (qcPullbackTildeIso φ) _ ≪≫
            Functor.associator _ _ _ ≪≫
              Functor.isoWhiskerLeft _ (tildeEquiv (R := S)).unitIso.symm ≪≫
                Functor.rightUnitor _)

end TruthMines.Core.AlgebraicGeometry.AffineModuleDescent
