/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ModuleSectionPullback
public import Mathlib.CategoryTheory.Adjunction.Mates
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorPullbackBasis

/-! # Functorial computation of pulled module sections -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- The inverse composition isomorphism carries a once-pulled section
to its iterated inverse image, without choosing any presentation of the module. -/
theorem pullModuleSection_comp_inv (U : Z.Opens) (m : Γ(M,U)) :
    ((Scheme.Modules.pullbackComp f g).inv.app M).app ((f ≫ g) ⁻¹ᵁ U)
        (pullModuleSection (f ≫ g) M U m) =
      pullModuleSection f ((Scheme.Modules.pullback g).obj M) (g ⁻¹ᵁ U) (pullModuleSection g M U m) := by
  have H := unit_conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction g).comp (Scheme.Modules.pullbackPushforwardAdjunction f))
    (Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)) (Scheme.Modules.pullbackComp f g).inv M
  rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv] at H
  have h := congrArg (fun t : M ⟶ (Scheme.Modules.pushforward (f ≫ g)).obj
      ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M)) ↦ t.app U) H
  simp only [Adjunction.comp_unit_app, Scheme.Modules.Hom.comp_app, Scheme.Modules.pushforward_map_app,
    Scheme.Modules.pushforwardComp_hom_app_app] at h
  exact congrArg (fun t : Γ(M,U) ⟶ Γ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M),
    (f ≫ g) ⁻¹ᵁ U) ↦ t m) h.symm

open TopologicalSpace
namespace Projectivization

private theorem restriction_twice {T : Scheme.{u}} (N : T.Modules) {U V W : T.Opens}
    (a : W ≤ V) (b : V ≤ U) (m : Γ(N,U)) :
    N.presheaf.map (homOfLE a).op (N.presheaf.map (homOfLE b).op m) =
      N.presheaf.map (homOfLE (a.trans b)).op m := by
  rw [← ConcreteCategory.comp_apply,← Functor.map_comp]
  rfl

theorem hom_on_restricted_section {T : Scheme.{u}} {M N : T.Modules} (k : M ⟶ N)
    {U V : T.Opens} (e : V ≤ U) (m : Γ(M,U)) :
    k.app V (M.presheaf.map (homOfLE e).op m) = N.presheaf.map (homOfLE e).op (k.app U m) :=
  congrArg (fun t : Γ(M,U) ⟶ Γ(N,V) ↦ t m) (k.mapPresheaf.naturality (homOfLE e).op)

/-- A sheaf map commutes with the pulled section on every subordinate open. -/
theorem pullSections_natural {T S : Scheme.{u}} (a : T ⟶ S) {M N : S.Modules} (k : M ⟶ N)
    (U : S.Opens) (W : T.Opens) (e : W ≤ a ⁻¹ᵁ U) (m : Γ(M,U)) :
    ((Scheme.Modules.pullback a).map k).app W (pullSections a U W e m) = pullSections a U W e (k.app U m) := by
  change ((Scheme.Modules.pullback a).map k).app W (((Scheme.Modules.pullback a).obj M).presheaf.map _ _) = ((Scheme.Modules.pullback a).obj N).presheaf.map _ _
  rw [hom_on_restricted_section,← pullModuleSection_natural]

/-- Composition on sections over arbitrary restricted opens. -/
theorem pullSections_comp_inv (U : Z.Opens) (V : Y.Opens) (W : X.Opens)
    (hv : V ≤ g ⁻¹ᵁ U) (hw : W ≤ f ⁻¹ᵁ V) (m : Γ(M,U)) :
    ((Scheme.Modules.pullbackComp f g).inv.app M).app W
      (pullSections (f ≫ g) U W (hw.trans ((Opens.map f.base).monotone hv)) m) =
    pullSections f V W hw (pullSections g U V hv m) := by
  change ((Scheme.Modules.pullbackComp f g).inv.app M).app W (((Scheme.Modules.pullback (f ≫ g)).obj M).presheaf.map _ _) =
    ((Scheme.Modules.pullback f).obj ((Scheme.Modules.pullback g).obj M)).presheaf.map _ (pullModuleSection f _ V (((Scheme.Modules.pullback g).obj M).presheaf.map _ _))
  rw [hom_on_restricted_section,pullModuleSection_comp_inv,pullModuleSection_restrict]
  exact (restriction_twice _ hw ((Opens.map f.base).monotone hv) _).symm

/-- Transport along an equality of scheme arrows preserves the pulled generator. -/
theorem pullSections_congr {T S : Scheme.{u}} {a b : T ⟶ S} (e : a = b) (M : S.Modules)
    (U : S.Opens) (W : T.Opens) (ha : W ≤ a ⁻¹ᵁ U) (hb : W ≤ b ⁻¹ᵁ U) (m : Γ(M,U)) :
    ((Scheme.Modules.pullbackCongr e).hom.app M).app W (pullSections a U W ha m) =
      pullSections b U W hb m := by
  subst b
  rfl

/-- The forward composition comparison sends two successive pulls back to one. -/
theorem pullSections_comp_hom (U : Z.Opens) (V : Y.Opens) (W : X.Opens)
    (hv : V ≤ g ⁻¹ᵁ U) (hw : W ≤ f ⁻¹ᵁ V) (m : Γ(M,U)) :
    ((Scheme.Modules.pullbackComp f g).hom.app M).app W
      (pullSections f V W hw (pullSections g U V hv m)) =
      pullSections (f ≫ g) U W (hw.trans ((Opens.map f.base).monotone hv)) m := by
  rw [← pullSections_comp_inv f g M U V W hv hw m,← ConcreteCategory.comp_apply,← Scheme.Modules.Hom.comp_app]
  simp

/-- The actual change-of-path isomorphism in a commuting square carries
iterated restrictions of each original section to the same section on the other path. -/
theorem pullSections_square {T A B S : Scheme.{u}} (j : T ⟶ A) (k : A ⟶ S)
    (a : T ⟶ B) (b : B ⟶ S) (e : j ≫ k = a ≫ b) (M : S.Modules)
    (U : S.Opens) (V : A.Opens) (V' : B.Opens) (W : T.Opens)
    (v : V ≤ k ⁻¹ᵁ U) (v' : V' ≤ b ⁻¹ᵁ U) (w : W ≤ j ⁻¹ᵁ V) (w' : W ≤ a ⁻¹ᵁ V') (m : Γ(M,U)) :
    ((Scheme.Modules.pullbackComp j k ≪≫ Scheme.Modules.pullbackCongr e ≪≫
      (Scheme.Modules.pullbackComp a b).symm).hom.app M).app W
      (pullSections j V W w (pullSections k U V v m)) =
    pullSections a V' W w' (pullSections b U V' v' m) := by
  simp only [Iso.trans_hom,NatTrans.comp_app,Scheme.Modules.Hom.comp_app,ConcreteCategory.comp_apply,Iso.symm_hom]
  rw [pullSections_comp_hom,pullSections_congr _ M U W _ (w'.trans ((Opens.map a.base).monotone v')),
    pullSections_comp_inv a b M U V' W v' w']

@[simp] theorem pullSections_full {S T : Scheme.{u}} (a : S ⟶ T) (N : T.Modules) (U : T.Opens) (m : Γ(N,U)) :
    pullSections a U (a ⁻¹ᵁ U) le_rfl m = pullModuleSection a N U m := by
  change ((Scheme.Modules.pullback a).obj N).presheaf.map (𝟙 _) _ = _
  simp

end Projectivization
end TruthMines.Core.AlgebraicGeometry.EtaleMotives
