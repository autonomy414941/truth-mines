module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Sites.Point.Over
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory

/-!
# Extension by zero along localization of a site

For the actual Mathlib slice site `J.over T`, construct the presheaf
left extension by coproducts over arrows to `T`. Sheafification gives
the left adjoint of the existing restriction of abelian sheaves.
Exact discrete coproducts show preservation of finite limits. For
an arbitrary point of the site, the stalk of the extended presheaf
is canonically the coproduct of its stalks at the localization points.
The maps are defined by the same germ inclusions on both sides.

References: the Stacks Project, Section 18.19 (tag 03DH) and
Lemma 18.38.1 (tag 0710), in the abelian-sheaf case.
-/

@[expose] public section

open CategoryTheory Opposite Limits
open scoped ZeroObject
noncomputable section
universe u v
namespace TruthMines.Core.CategoryTheory.LocalizationShriek
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type v} [Category.{u} C] (T : C)

/-- The canonical map in the slice from a composite arrow into its second factor. -/
def overPrecomp {Y Z : C} (g : Y ⟶ Z) (f : Z ⟶ T) :
    (Over.mk (g ≫ f) : Over T) ⟶ Over.mk f :=
  Over.homMk g

private lemma transportι (F : (Over T)ᵒᵖ ⥤ Ab.{u}) {Y : C}
    {f k : Y ⟶ T} (h : f = k) :
    F.map (eqToHom (congrArg (fun z => (Over.mk z : Over T)) h.symm)).op ≫
      Sigma.ι (fun z : Y ⟶ T => F.obj (op (Over.mk z))) k =
    Sigma.ι (fun z : Y ⟶ T => F.obj (op (Over.mk z))) f := by
  subst k
  simp

/-- Extension of a presheaf along localization: the coproduct over all arrows from the argument to the localizing object. -/
abbrev presheafExtension (F : (Over T)ᵒᵖ ⥤ Ab.{u}) : Cᵒᵖ ⥤ Ab.{u} where
  obj Y := ∐ fun f : Y.unop ⟶ T => F.obj (op (Over.mk f))
  map {Y Z} g := Sigma.desc fun f =>
    F.map (overPrecomp T g.unop f).op ≫ Sigma.ι (fun k : Z.unop ⟶ T => F.obj (op (Over.mk k))) (g.unop ≫ f)
  map_id Y := by
    apply Sigma.hom_ext
    intro f
    simp only [Sigma.ι_comp_desc, Category.comp_id, unop_id]
    have h : overPrecomp T (𝟙 Y.unop) f = eqToHom (by simp) := by
      apply Over.OverMorphism.ext
      simp [overPrecomp]
    rw [h]
    exact transportι T F (Category.id_comp f).symm
  map_comp {X Y Z} g h := by
    apply Sigma.hom_ext
    intro f
    simp only [Sigma.ι_comp_desc, Category.assoc, Sigma.ι_comp_desc_assoc]
    rw [← F.map_comp_assoc]
    simp only [unop_comp]
    have e : overPrecomp T (h.unop ≫ g.unop) f =
        eqToHom (by simp [Category.assoc]) ≫
          overPrecomp T h.unop (g.unop ≫ f) ≫ overPrecomp T g.unop f := by
      apply Over.OverMorphism.ext
      simp [overPrecomp]
    rw [e]
    simp only [op_comp, F.map_comp, Category.assoc]
    rw [transportι T F (Category.assoc h.unop g.unop f).symm]

/-- The functorial coproduct formula for presheaves of abelian groups. -/
abbrev presheafExtensionFunctor : ((Over T)ᵒᵖ ⥤ Ab.{u}) ⥤ (Cᵒᵖ ⥤ Ab.{u}) where
  obj := presheafExtension T
  map {F G} a :=
    { app Y := Sigma.desc fun f => a.app (op (Over.mk f)) ≫
        Sigma.ι (fun k : Y.unop ⟶ T => G.obj (op (Over.mk k))) f
      naturality {Y Z} g := by
        apply Sigma.hom_ext
        intro f
        simp only [presheafExtension, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, Category.assoc]
        rw [← a.naturality_assoc] }
  map_id F := by
    apply NatTrans.ext
    funext Y
    apply Sigma.hom_ext
    intro f
    simp
  map_comp {F G H} a b := by
    apply NatTrans.ext
    funext Y
    apply Sigma.hom_ext
    intro f
    simp [Category.assoc]

/-- Restriction of a presheaf along the existing slice forgetful functor. -/
abbrev presheafRestriction : (Cᵒᵖ ⥤ Ab.{u}) ⥤ ((Over T)ᵒᵖ ⥤ Ab.{u}) :=
  (Functor.whiskeringLeft _ _ _).obj (Over.forget T).op

/-- At an object of the slice the unit includes the summand indexed by its structure arrow. -/
def presheafExtensionUnit :
    𝟭 ((Over T)ᵒᵖ ⥤ Ab.{u}) ⟶ presheafExtensionFunctor T ⋙ presheafRestriction T where
  app F :=
    { app U := Sigma.ι (fun f : U.unop.left ⟶ T => F.obj (op (Over.mk f))) U.unop.hom
      naturality {U V} g := by
        dsimp [presheafExtensionFunctor, presheafRestriction, presheafExtension]
        rw [Sigma.ι_comp_desc]
        have e : g.unop.left ≫ U.unop.hom = V.unop.hom := Over.w g.unop
        have h : overPrecomp T g.unop.left U.unop.hom = eqToHom (congrArg Over.mk e) ≫ g.unop := by
          apply Over.OverMorphism.ext
          simp [overPrecomp]
        rw [h]
        simp only [op_comp, F.map_comp, Category.assoc]
        rw [transportι T F e.symm]
        rfl }
  naturality {F G} a := by
    apply NatTrans.ext
    funext U
    dsimp [presheafExtensionFunctor, presheafRestriction]
    rw [Sigma.ι_comp_desc]
    rfl

/-- The counit folds the coproduct of copies of the same value by the identity on each summand. -/
def presheafExtensionCounit :
    presheafRestriction T ⋙ presheafExtensionFunctor T ⟶ 𝟭 (Cᵒᵖ ⥤ Ab.{u}) where
  app G :=
    { app Y := Sigma.desc fun f => 𝟙 (G.obj Y)
      naturality {Y Z} g := by
        apply Sigma.hom_ext
        intro f
        dsimp [presheafExtensionFunctor, presheafRestriction, presheafExtension, overPrecomp]
        simp only [Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, Category.comp_id, Category.id_comp] }
  naturality {F G} a := by
    apply NatTrans.ext
    funext Y
    apply Sigma.hom_ext
    intro f
    dsimp [presheafExtensionFunctor, presheafRestriction]
    simp only [Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, Category.comp_id, Category.id_comp]

/-- The coproduct construction is left adjoint to actual slice restriction. -/
def presheafExtensionAdjunction : presheafExtensionFunctor T ⊣ presheafRestriction T where
  unit := presheafExtensionUnit T
  counit := presheafExtensionCounit T
  left_triangle_components F := by
    apply NatTrans.ext
    funext Y
    apply Sigma.hom_ext
    intro f
    dsimp [presheafExtensionFunctor, presheafExtensionUnit, presheafExtensionCounit, presheafRestriction]
    simp only [Category.assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, Category.comp_id]
  right_triangle_components F := by
    apply NatTrans.ext
    funext U
    dsimp [presheafExtensionUnit, presheafExtensionCounit, presheafRestriction]
    rw [Sigma.ι_comp_desc]

/-- The family of evaluation functors indexed by arrows from a fixed object to the localizing object. -/
def liftEvaluations (Y : Cᵒᵖ) :
    ((Over T)ᵒᵖ ⥤ Ab.{u}) ⥤ (Discrete (Y.unop ⟶ T) ⥤ Ab.{u}) :=
  (Functor.whiskeringLeft _ _ _).obj
    (Discrete.functor (fun f : Y.unop ⟶ T => op (Over.mk f : Over T)))

/-- Evaluation after extension is a discrete colimit of evaluations. This identifies the exact coproduct rather than choosing a different functor. -/
def extensionEvaluationIso (Y : Cᵒᵖ) :
    liftEvaluations T Y ⋙ colim ≅ presheafExtensionFunctor T ⋙ (evaluation _ _).obj Y :=
  NatIso.ofComponents (fun F =>
    HasColimit.isoOfNatIso (Discrete.natIso (fun f => Iso.refl _))) (fun {F G} a => by
    apply colimit.hom_ext
    intro f
    simp only [Functor.comp_map, liftEvaluations, Functor.whiskeringLeft_obj_map, colimit.ι_map_assoc,
      HasColimit.ι_isoOfNatIso_hom, HasColimit.ι_isoOfNatIso_hom_assoc,
      Discrete.natIso_hom_app, Iso.refl_hom, Category.id_comp]
    change a.app (op (Over.mk f.as)) ≫ Sigma.ι (fun k : Y.unop ⟶ T => G.obj (op (Over.mk k))) f.as =
      Sigma.ι (fun k : Y.unop ⟶ T => F.obj (op (Over.mk k))) f.as ≫ Sigma.desc (fun k => a.app (op (Over.mk k)) ≫
        Sigma.ι (fun k : Y.unop ⟶ T => G.obj (op (Over.mk k))) k)
    rw [Sigma.ι_comp_desc])

/-- Exactness of discrete coproducts of abelian groups gives left exactness before sheafification. -/
instance presheafExtensionFiniteLimits : PreservesFiniteLimits (presheafExtensionFunctor T) where
  preservesFiniteLimits J _ _ :=
    preservesLimitsOfShape_of_evaluation _ _ fun Y => by
      have : PreservesFiniteLimits (liftEvaluations T Y) := inferInstanceAs (PreservesFiniteLimits
        ((Functor.whiskeringLeft _ _ _).obj (Discrete.functor (fun f : Y.unop ⟶ T =>
          op (Over.mk f : Over T)))))
      have : PreservesFiniteLimits (colim (J := Discrete (Y.unop ⟶ T)) (C := Ab.{u})) :=
        inferInstance
      exact preservesLimitsOfShape_of_natIso (extensionEvaluationIso T Y)

variable (J : GrothendieckTopology C) [HasSheafify J Ab.{u}]

/-- The extension-by-zero functor for abelian sheaves on the localization of a site. -/
abbrev extensionByZero : Sheaf (J.over T) Ab.{u} ⥤ Sheaf J Ab.{u} :=
  sheafToPresheaf (J.over T) Ab.{u} ⋙ presheafExtensionFunctor T ⋙ presheafToSheaf J Ab.{u}

instance extensionByZeroFiniteLimits : PreservesFiniteLimits (extensionByZero T J) := inferInstance

/-- Sheafification of extension of presheaves is left adjoint to the actual restriction of sheaves. -/
def extensionByZeroAdjunction : extensionByZero T J ⊣ J.overPullback Ab.{u} T :=
  Adjunction.restrictFullyFaithful ((presheafExtensionAdjunction T).comp (sheafificationAdjunction J Ab.{u}))
    (fullyFaithfulSheafToPresheaf (J.over T) Ab.{u}) (Functor.FullyFaithful.id _)
    (Iso.refl _) (Iso.refl _)

instance : (extensionByZero T J).IsLeftAdjoint := (extensionByZeroAdjunction T J).isLeftAdjoint

section Stalk
open GrothendieckTopology

variable {J : GrothendieckTopology C} (Φ : J.Point.{u})
variable (F : (Over T)ᵒᵖ ⥤ Ab.{u})

/-- The fiber of a presheaf on the slice at the point lying above a specified element of the original fiber. -/
abbrev localizationFiber (x : Φ.fiber.obj T) : Ab.{u} :=
  (Φ.over x).presheafFiber.obj F

/-- Send a germ in one summand of the presheaf formula to its corresponding localization point. -/
def germToSum {Y : C} (f : Y ⟶ T) (y : Φ.fiber.obj Y)
    (x : Φ.fiber.obj T) (hx : Φ.fiber.map f y = x) :
    F.obj (op (Over.mk f)) ⟶ ∐ localizationFiber T Φ F :=
  (Φ.over x).toPresheafFiber (Over.mk f) ⟨y, (FunctorToTypes.mem_fromOverSubfunctor_iff Φ.fiber x (U := Over.mk f) y).2 hx⟩ F ≫ Sigma.ι (localizationFiber T Φ F) x

lemma germToSum_eq {Y : C} (f : Y ⟶ T) (y : Φ.fiber.obj Y)
    (x : Φ.fiber.obj T) (hx : Φ.fiber.map f y = x) :
    germToSum T Φ F f y x hx = germToSum T Φ F f y (Φ.fiber.map f y) rfl := by
  subst x
  rfl

/-- The map from a neighborhood value into the coproduct of the fibers at lifted points. -/
def stalkToCoproductAt (Y : C) (y : Φ.fiber.obj Y) :
    (presheafExtension T F).obj (op Y) ⟶ ∐ localizationFiber T Φ F :=
  Sigma.desc fun f : Y ⟶ T => germToSum T Φ F f y (Φ.fiber.map f y) rfl

lemma stalkToCoproductAt_w {Y Z : C} (g : Y ⟶ Z) (y : Φ.fiber.obj Y) :
    (presheafExtension T F).map g.op ≫ stalkToCoproductAt T Φ F Y y =
      stalkToCoproductAt T Φ F Z (Φ.fiber.map g y) := by
  apply Sigma.hom_ext
  intro f
  dsimp [presheafExtension, stalkToCoproductAt]
  rw [Sigma.ι_comp_desc_assoc, Sigma.ι_comp_desc, Category.assoc, Sigma.ι_comp_desc]
  let x := Φ.fiber.map (g ≫ f) y
  have hx : Φ.fiber.map f (Φ.fiber.map g y) = x := by simp [x]
  rw [← germToSum_eq T Φ F f (Φ.fiber.map g y) x hx]
  unfold germToSum
  rw [Point.toPresheafFiber_w_assoc]
  rfl

/-- The map on the fiber induced by the neighborhood-value maps. -/
def stalkToCoproduct : Φ.presheafFiber.obj (presheafExtension T F) ⟶
    ∐ localizationFiber T Φ F :=
  Φ.presheafFiberDesc (stalkToCoproductAt T Φ F) (fun _ _ g y => stalkToCoproductAt_w T Φ F g y)

/-- Send the fiber at one lift to the fiber of the extended presheaf, via the summand inclusions at each neighborhood. -/
def summandToStalk (x : Φ.fiber.obj T) :
    (Φ.over x).presheafFiber.obj F ⟶ Φ.presheafFiber.obj (presheafExtension T F) :=
  (Φ.over x).presheafFiberDesc (fun Y y =>
    Sigma.ι (fun f : Y.left ⟶ T => F.obj (op (Over.mk f))) Y.hom ≫
      Φ.toPresheafFiber Y.left y.val (presheafExtension T F)) (by
        intro Y Z g y
        let h : g.left ≫ Z.hom = Y.hom := Over.w g
        have e : overPrecomp T g.left Z.hom =
            eqToHom (congrArg Over.mk h) ≫ g := by
          apply Over.OverMorphism.ext
          simp [overPrecomp]
        change _ = Sigma.ι (fun f : Z.left ⟶ T => F.obj (op (Over.mk f))) Z.hom ≫
          Φ.toPresheafFiber Z.left (Φ.fiber.map g.left y.val) (presheafExtension T F)
        rw [← Φ.toPresheafFiber_w g.left y.val]
        dsimp [presheafExtension]
        rw [Sigma.ι_comp_desc_assoc]
        rw [e]
        simp only [op_comp, F.map_comp, Category.assoc]
        rw [reassoc_of% transportι T F h.symm])

/-- The combined inverse map from the coproduct of localization fibers. -/
def coproductToStalk : (∐ localizationFiber T Φ F) ⟶
    Φ.presheafFiber.obj (presheafExtension T F) :=
  Sigma.desc (summandToStalk T Φ F)

@[reassoc]
lemma stalkToCoproduct_germ (Y : C) (y : Φ.fiber.obj Y) (f : Y ⟶ T) :
    Sigma.ι (fun k : Y ⟶ T => F.obj (op (Over.mk k))) f ≫
      Φ.toPresheafFiber Y y (presheafExtension T F) ≫ stalkToCoproduct T Φ F =
        germToSum T Φ F f y (Φ.fiber.map f y) rfl := by
  have h := Φ.toPresheafFiber_presheafFiberDesc (stalkToCoproductAt T Φ F) (fun _ _ g y => stalkToCoproductAt_w T Φ F g y) Y y
  rw [show Φ.toPresheafFiber Y y (presheafExtension T F) ≫ stalkToCoproduct T Φ F = stalkToCoproductAt T Φ F Y y from h]
  exact Sigma.ι_comp_desc _ _

@[reassoc]
lemma summandToStalk_germ (x : Φ.fiber.obj T) (Y : Over T) (y : (Φ.over x).fiber.obj Y) :
    (Φ.over x).toPresheafFiber Y y F ≫ summandToStalk T Φ F x =
      Sigma.ι (fun k : Y.left ⟶ T => F.obj (op (Over.mk k))) Y.hom ≫
        Φ.toPresheafFiber Y.left y.val (presheafExtension T F) := by
  unfold summandToStalk
  exact Point.toPresheafFiber_presheafFiberDesc _ _ _ _ _

/-- The canonical stalk decomposition for extension from a localization, with both maps defined by the genuine germ maps. -/
def presheafStalkIso : Φ.presheafFiber.obj (presheafExtension T F) ≅ ∐ localizationFiber T Φ F where
  hom := stalkToCoproduct T Φ F
  inv := coproductToStalk T Φ F
  hom_inv_id := by
    apply Φ.presheafFiber_hom_ext
    intro Y y
    apply Sigma.hom_ext
    intro f
    simp only [stalkToCoproduct_germ_assoc, Category.comp_id]
    unfold germToSum coproductToStalk
    rw [Category.assoc, Sigma.ι_comp_desc, summandToStalk_germ]
    rfl
  inv_hom_id := by
    apply Sigma.hom_ext
    intro x
    apply (Φ.over x).presheafFiber_hom_ext
    intro Y y
    simp only [coproductToStalk, Sigma.ι_comp_desc_assoc,
      summandToStalk_germ_assoc, Category.comp_id, stalkToCoproduct_germ]
    have hy : Φ.fiber.map Y.hom y.val = x :=
      (FunctorToTypes.mem_fromOverSubfunctor_iff Φ.fiber x (U := Y) y.val).1 y.prop
    rw [← germToSum_eq T Φ F Y.hom y.val x hy]
    rfl

/-- The stalk decomposition commutes with all morphisms of presheaves. -/
@[reassoc]
lemma presheafStalkIso_natural {F G : (Over T)ᵒᵖ ⥤ Ab.{u}} (a : F ⟶ G) :
    Φ.presheafFiber.map ((presheafExtensionFunctor T).map a) ≫ (presheafStalkIso T Φ G).hom =
      (presheafStalkIso T Φ F).hom ≫ Limits.Sigma.map (fun x => (Φ.over x).presheafFiber.map a) := by
  apply Φ.presheafFiber_hom_ext
  intro Y y
  apply Sigma.hom_ext
  intro f
  change _ ≫ Φ.toPresheafFiber Y y _ ≫ Φ.presheafFiber.map _ ≫ stalkToCoproduct T Φ G =
    _ ≫ Φ.toPresheafFiber Y y _ ≫ stalkToCoproduct T Φ F ≫ _
  rw [Point.toPresheafFiber_naturality_assoc]
  dsimp [presheafExtensionFunctor]
  rw [Sigma.ι_comp_desc_assoc, Category.assoc, stalkToCoproduct_germ, stalkToCoproduct_germ_assoc]
  unfold germToSum
  rw [← Point.toPresheafFiber_naturality_assoc]
  simp

variable [HasSheafify J Ab.{u}]

/-- Sheafification does not change the fiber, so the canonical coproduct decomposition
is also the stalk decomposition of extension by zero on abelian sheaves. -/
def sheafStalkIso (G : Sheaf (J.over T) Ab.{u}) :
    Φ.sheafFiber.obj ((extensionByZero T J).obj G) ≅
      ∐ (fun x : Φ.fiber.obj T => (Φ.over x).sheafFiber.obj G) :=
  (Φ.presheafToSheafCompSheafFiberIso Ab.{u}).app (presheafExtension T G.obj) ≪≫
    presheafStalkIso T Φ G.obj

@[reassoc]
lemma sheafStalkIso_natural {G H : Sheaf (J.over T) Ab.{u}} (a : G ⟶ H) :
    Φ.sheafFiber.map ((extensionByZero T J).map a) ≫ (sheafStalkIso T Φ H).hom =
      (sheafStalkIso T Φ G).hom ≫
        Limits.Sigma.map (fun x : Φ.fiber.obj T => (Φ.over x).sheafFiber.map a) := by
  simp only [sheafStalkIso, Iso.trans_hom, Category.assoc]
  have h := (Φ.presheafToSheafCompSheafFiberIso Ab.{u}).hom.naturality
    ((presheafExtensionFunctor T).map a.hom)
  erw [reassoc_of% h, presheafStalkIso_natural]
  rfl

end Stalk
end TruthMines.Core.CategoryTheory.LocalizationShriek

