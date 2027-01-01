module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ComposedModuleSectionPullback
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.LineBundlePullbackFrames
public import TruthMines.Core.CategoryTheory.DescentComparison
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime

/-! # Units in actual scheme-module descent
Compute the pullback of the actual structure-sheaf generator and the native
Čech change-of-path maps on it. A transition given by a structure-ring scalar
therefore pulls back and composes exactly as that scalar. -/
@[expose] public section

open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite TopologicalSpace
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open TruthMines.Core.AlgebraicGeometry.EtaleMotives.Projectivization
open TruthMines.Core.CategoryTheory.DescentComparison
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
noncomputable section
universe u
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev unit (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

variable {X Y Z W : Scheme.{u}}

theorem unitHom_ext {M : X.Modules} {f g : unit X ⟶ M}
    (h : f.app ⊤ (1 : Γ(X,⊤)) = g.app ⊤ (1 : Γ(X,⊤))) : f = g := by
  apply M.unitHomEquiv.injective
  apply PresheafOfModules.sections_ext
  intro U
  have hf := (M.unitHomEquiv f).property ((homOfLE (le_top : U.unop ≤ ⊤)).op)
  have hg := (M.unitHomEquiv g).property ((homOfLE (le_top : U.unop ≤ ⊤)).op)
  rw [← hf, ← hg]
  exact congrArg _ h

def scalarHom (X : Scheme.{u}) (r : Γ(X,⊤)) : unit X ⟶ unit X :=
  (unit X).unitHomEquiv.symm <|
    PresheafOfModules.sectionsMk
      (fun U => X.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op r)
      (fun {U V} g => by
        change X.presheaf.map g (X.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op r) =
          X.presheaf.map (homOfLE (le_top : V.unop ≤ ⊤)).op r
        rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
        rfl)

theorem scalarHom_one (X : Scheme.{u}) (r : Γ(X,⊤)) :
    (scalarHom X r).app ⊤ (1 : Γ(X,⊤)) = r := by
  change (scalarHom X r).val.app (op ⊤) (1 : X.ringCatSheaf.obj.obj (op ⊤)) = _
  rw [← SheafOfModules.unitHomEquiv_apply_coe]
  simp [scalarHom]

theorem scalarHom_apply (X : Scheme.{u}) (r s : Γ(X,⊤)) :
    (scalarHom X r).app ⊤ s = s * r := by
  calc
    _ = (scalarHom X r).app ⊤ (s • (1 : Γ(X,⊤))) := by
      congr 1
      change s = s * 1
      exact (mul_one s).symm
    _ = s * r := by rw [Scheme.Modules.Hom.app_smul, scalarHom_one]; rfl

def scalarIso (X : Scheme.{u}) (r : Γ(X,⊤)ˣ) : unit X ≅ unit X where
  hom := scalarHom X r
  inv := scalarHom X r.inv
  hom_inv_id := by
    apply unitHom_ext
    change (scalarHom X r.inv).app ⊤ ((scalarHom X r).app ⊤ (1 : Γ(X,⊤))) = (1 : Γ(X,⊤))
    rw [scalarHom_one, scalarHom_apply, r.val_inv]
  inv_hom_id := by
    apply unitHom_ext
    change (scalarHom X r).app ⊤ ((scalarHom X r.inv).app ⊤ (1 : Γ(X,⊤))) = (1 : Γ(X,⊤))
    rw [scalarHom_one, scalarHom_apply, r.inv_val]

def pullTop (f : X ⟶ Y) (M : Y.Modules) (m : Γ(M,⊤)) :
    Γ((Scheme.Modules.pullback f).obj M,⊤) :=
  pullSections f ⊤ ⊤ (by simp) m

theorem pullTop_smul (f : X ⟶ Y) (M : Y.Modules) (r : Γ(Y,⊤)) (m : Γ(M,⊤)) :
    pullTop f M (r • m) = f.appTop r • pullTop f M m := by
  have h := (pullSections (E := M) f ⊤ ⊤ (by simp)).map_smulₛₗ r m
  have he : f.appLE ⊤ ⊤ (by simp) = f.appTop := by
    change f.appTop ≫ X.presheaf.map (𝟙 (op (⊤ : X.Opens))) = f.appTop
    simp
  exact h.trans (congrArg (fun q : Γ(X,⊤) => q • pullTop f M m)
    (congrArg (fun k : Γ(Y,⊤) ⟶ Γ(X,⊤) => k r) he))

theorem pullTop_natural (f : X ⟶ Y) {M N : Y.Modules} (k : M ⟶ N) (m : Γ(M,⊤)) :
    ((Scheme.Modules.pullback f).map k).app ⊤ (pullTop f M m) = pullTop f N (k.app ⊤ m) :=
  pullSections_natural f k ⊤ ⊤ _ m

theorem pullTop_comp_inv (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) (m : Γ(M,⊤)) :
    ((Scheme.Modules.pullbackComp f g).inv.app M).app ⊤ (pullTop (f ≫ g) M m) =
      pullTop f ((Scheme.Modules.pullback g).obj M) (pullTop g M m) :=
  pullSections_comp_inv f g M ⊤ ⊤ ⊤ _ _ m

theorem pullTop_comp_hom (f : X ⟶ Y) (g : Y ⟶ Z) (M : Z.Modules) (m : Γ(M,⊤)) :
    ((Scheme.Modules.pullbackComp f g).hom.app M).app ⊤
      (pullTop f ((Scheme.Modules.pullback g).obj M) (pullTop g M m)) =
        pullTop (f ≫ g) M m :=
  pullSections_comp_hom f g M ⊤ ⊤ ⊤ _ _ m

theorem schemeUnitPullback_top (f : X ⟶ Y) (r : Γ(Y,⊤)) :
    (schemeUnitPullback f).hom.app ⊤ (pullTop f (unit Y) r) = f.appTop r := by
  let η := Scheme.Modules.pullbackPushforwardAdjunction f
  have h := η.homEquiv _ _ (schemeUnitPullback f).hom
  have h' : η.homEquiv _ _ (schemeUnitPullback f).hom =
      SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom := by
    change (SheafOfModules.pullbackPushforwardAdjunction f.toRingCatSheafHom).homEquiv _ _
      (SheafOfModules.pullbackObjUnitToUnit f.toRingCatSheafHom) = _
    exact SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit _
  rw [Adjunction.homEquiv_unit] at h'
  have H := congrArg (fun k : unit Y ⟶ (Scheme.Modules.pushforward f).obj (unit X) =>
    k.app ⊤ r) h'
  change (schemeUnitPullback f).hom.app ⊤ (pullModuleSection f (unit Y) ⊤ r) = f.appTop r at H
  unfold pullTop
  simpa [pullSections] using H

theorem unitPull_generator (f : X ⟶ Y) :
    (schemeUnitPullback f).hom.app ⊤ (pullTop f (unit Y) (1 : Γ(Y,⊤))) = (1 : Γ(X,⊤)) := by
  rw [schemeUnitPullback_top, map_one]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent

namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
open CategoryTheory.Pseudofunctor
open Bicategory
variable {X Y Z W : Scheme.{u}}

abbrev schemeF := leftF Scheme.Modules.pseudofunctor

theorem nativeComp_hom_top (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (e : f ≫ g = h) (M : Z.Modules) (m : Γ(M,⊤)) :
    (((schemeF.{u}).mapComp' g.op.toLoc f.op.toLoc h.op.toLoc
      (congrArg (fun a => a.op.toLoc) e)).hom.toNatTrans.app M).app ⊤
        (pullTop h M m) = pullTop f ((Scheme.Modules.pullback g).obj M) (pullTop g M m) := by
  subst h
  erw [Pseudofunctor.mapComp'_eq_mapComp]
  exact pullTop_comp_inv f g M m

theorem nativeComp_inv_top (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (e : f ≫ g = h) (M : Z.Modules) (m : Γ(M,⊤)) :
    (((schemeF.{u}).mapComp' g.op.toLoc f.op.toLoc h.op.toLoc
      (congrArg (fun a => a.op.toLoc) e)).inv.toNatTrans.app M).app ⊤
        (pullTop f ((Scheme.Modules.pullback g).obj M) (pullTop g M m)) = pullTop h M m := by
  subst h
  erw [Pseudofunctor.mapComp'_eq_mapComp]
  exact pullTop_comp_hom f g M m

set_option maxHeartbeats 1000000 in
theorem pullHom_top_smul {A B V V' : Scheme.{u}} {a : V ⟶ A} {b : V ⟶ B}
    {M : A.Modules} {N : B.Modules}
    (k : (Scheme.Modules.pullback a).obj M ⟶ (Scheme.Modules.pullback b).obj N)
    (m : Γ(M,⊤)) (n : Γ(N,⊤)) (r : Γ(V,⊤))
    (hk : k.app ⊤ (pullTop a M m) = r • pullTop b N n)
    (g : V' ⟶ V) (a' : V' ⟶ A) (b' : V' ⟶ B)
    (ha : g ≫ a = a') (hb : g ≫ b = b') :
    (pullHom (F := schemeF.{u}) k g a' b' ha hb).app ⊤ (pullTop a' M m) =
      g.appTop r • pullTop b' N n := by
  let c1 : (Scheme.Modules.pullback a').obj M ⟶
      (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback a).obj M) :=
    ((schemeF.{u}).mapComp' a.op.toLoc g.op.toLoc a'.op.toLoc
      (congrArg (fun z => z.op.toLoc) ha)).hom.toNatTrans.app M
  let c2 : (Scheme.Modules.pullback g).obj ((Scheme.Modules.pullback b).obj N) ⟶
      (Scheme.Modules.pullback b').obj N :=
    ((schemeF.{u}).mapComp' b.op.toLoc g.op.toLoc b'.op.toLoc
      (congrArg (fun z => z.op.toLoc) hb)).inv.toNatTrans.app N
  change c2.app ⊤ (((Scheme.Modules.pullback g).map k).app ⊤ (c1.app ⊤ (pullTop a' M m))) = _
  have h1 : c1.app ⊤ (pullTop a' M m) = _ := nativeComp_hom_top g a a' ha M m
  have h2 : c2.app ⊤ (pullTop g ((Scheme.Modules.pullback b).obj N) (pullTop b N n)) = _ :=
    nativeComp_inv_top g b b' hb N n
  rw [h1]
  have h3 := pullTop_natural g k (pullTop a M m)
  have h4 := pullTop_smul g ((Scheme.Modules.pullback b).obj N) r (pullTop b N n)
  rw [hk] at h3
  rw [h4] at h3
  rw [h3]
  exact (c2.app_smul (U := ⊤) _ _).trans (congrArg (fun z => g.appTop r • z) h2)

def unitTransition (a : X ⟶ Y) (b : X ⟶ Z) (r : Γ(X,⊤)) :
    (Scheme.Modules.pullback a).obj (unit Y) ⟶ (Scheme.Modules.pullback b).obj (unit Z) :=
  (schemeUnitPullback a).hom ≫ scalarHom X r ≫ (schemeUnitPullback b).inv

theorem unitTransition_gen (a : X ⟶ Y) (b : X ⟶ Z) (r : Γ(X,⊤)) :
    (unitTransition a b r).app ⊤ (pullTop a (unit Y) (1 : Γ(Y,⊤))) =
      r • pullTop b (unit Z) (1 : Γ(Z,⊤)) := by
  let e := schemeUnitPullback b
  have h : e.inv.app ⊤ (1 : Γ(X,⊤)) = pullTop b (unit Z) (1 : Γ(Z,⊤)) := by
    rw [← unitPull_generator b]
    change (e.hom ≫ e.inv).app ⊤ _ = _
    rw [e.hom_inv_id]
    rfl
  have hr : e.inv.app ⊤ r = r • e.inv.app ⊤ (1 : Γ(X,⊤)) := by
    calc
      _ = e.inv.app ⊤ (r • (1 : Γ(X,⊤))) := by
        congr 1
        change r = r * 1
        exact (mul_one r).symm
      _ = _ := e.inv.app_smul r (1 : Γ(X,⊤))
  change e.inv.app ⊤ ((scalarHom X r).app ⊤ ((schemeUnitPullback a).hom.app ⊤
    (pullTop a (unit Y) (1 : Γ(Y,⊤))))) = _
  rw [unitPull_generator, scalarHom_one]
  exact hr.trans (congrArg _ h)

theorem pullUnitHom_ext (a : X ⟶ Y) {M : X.Modules}
    {f g : (Scheme.Modules.pullback a).obj (unit Y) ⟶ M}
    (h : f.app ⊤ (pullTop a (unit Y) (1 : Γ(Y,⊤))) =
      g.app ⊤ (pullTop a (unit Y) (1 : Γ(Y,⊤)))) : f = g := by
  let e := schemeUnitPullback a
  have h' : e.inv.app ⊤ (1 : Γ(X,⊤)) = pullTop a (unit Y) (1 : Γ(Y,⊤)) := by
    rw [← unitPull_generator a]
    change (e.hom ≫ e.inv).app ⊤ _ = _
    rw [e.hom_inv_id]
    rfl
  have H : e.inv ≫ f = e.inv ≫ g := by
    apply unitHom_ext
    change f.app ⊤ (e.inv.app ⊤ (1 : Γ(X,⊤))) =
      g.app ⊤ (e.inv.app ⊤ (1 : Γ(X,⊤)))
    rw [h']
    exact h
  exact (Iso.cancel_iso_hom_left e.symm f g).1 H

theorem unitTransition_self (a : X ⟶ Y) :
    unitTransition a a 1 = 𝟙 _ := by
  apply pullUnitHom_ext a
  rw [unitTransition_gen,one_smul]
  rfl

theorem unitTransition_comp (a : X ⟶ Y) (b : X ⟶ Z) (c : X ⟶ W)
    (r s : Γ(X,⊤)) : unitTransition a b r ≫ unitTransition b c s =
      unitTransition a c (r*s) := by
  apply pullUnitHom_ext a
  rw [unitTransition_gen]
  change (unitTransition b c s).app ⊤ ((unitTransition a b r).app ⊤
    (pullTop a (unit Y) (1 : Γ(Y,⊤)))) = _
  rw [unitTransition_gen, Scheme.Modules.Hom.app_smul, unitTransition_gen, mul_smul]

theorem pullHom_unitTransition {A B V V' : Scheme.{u}} (a : V ⟶ A) (b : V ⟶ B)
    (r : Γ(V,⊤)) (g : V' ⟶ V) (a' : V' ⟶ A) (b' : V' ⟶ B)
    (ha : g ≫ a = a') (hb : g ≫ b = b') :
    pullHom (F := schemeF.{u}) (unitTransition a b r) g a' b' ha hb =
      unitTransition a' b' (g.appTop r) := by
  apply pullUnitHom_ext a'
  exact (pullHom_top_smul (unitTransition a b r) _ _ r (unitTransition_gen a b r) g a' b' ha hb).trans
    (unitTransition_gen a' b' (g.appTop r)).symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.PicardDescent
