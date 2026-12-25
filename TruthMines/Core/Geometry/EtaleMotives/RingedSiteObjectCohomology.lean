module

public import TruthMines.Core.Geometry.EtaleMotives.RingedSiteCohomology
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Adjunction.Whiskering

/-!
# Cohomology over an object of a ringed site

The free module sheaf on the representable presheaf represents sections
over the chosen object. The comparison of induced Ext with abelian
Ext gives the object-local part of Stacks Project, Cohomology on Sites,
Lemma 21.12.4 (tag 03FD), in addition to the global comparison.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Functor Limits Opposite Abelian
open TruthMines.Core.Geometry.EtaleMotives.CechExt
universe u v w a b
noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {D : Type u} [Category.{v} D] {J : GrothendieckTopology D}
variable [LocallySmall.{w} D]
variable [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]
variable (S : Sheaf J CommRingCat.{w}) [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

/-- The usual morphism set resized to the coefficient universe. -/
def homShrinkEquiv (V U : D) : (V ⟶ U) ≃ Shrink.{w} (V ⟶ U) := equivShrink _

/-- The representable presheaf, valued in the coefficient universe by
the native smallness equivalence. -/
def raisedRepresentable (U : D) : Dᵒᵖ ⥤ Type w where
  obj V := Shrink.{w} (V.unop ⟶ U)
  map f := ↾fun g => homShrinkEquiv _ U (f.unop ≫ (homShrinkEquiv _ U).symm g)
  map_id V := by
    apply ConcreteCategory.hom_ext
    intro g
    change homShrinkEquiv V.unop U ((𝟙 V).unop ≫ (homShrinkEquiv V.unop U).symm g) = g
    simp
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro h
    change homShrinkEquiv _ U ((f ≫ g).unop ≫ (homShrinkEquiv _ U).symm h) =
      homShrinkEquiv _ U (g.unop ≫ (homShrinkEquiv _ U).symm
        (homShrinkEquiv _ U (f.unop ≫ (homShrinkEquiv _ U).symm h)))
    simp [Category.assoc]

/-- Universal property of the actual free abelian sheaf. -/
def freeAbSheafHomEquiv (P : Dᵒᵖ ⥤ Type (w)) (A : Sheaf J Ab.{w}) :
    (freeAbSheaf (J:=J) P ⟶ A) ≃ (P ⟶ A.obj ⋙ forget Ab.{w}) :=
  ((sheafificationAdjunction J Ab.{w}).homEquiv _ _).trans
    (((AddCommGrpCat.adj : AddCommGrpCat.free ⊣ forget Ab.{w}).whiskerRight Dᵒᵖ).homEquiv _ _)

theorem freeAbSheafHomEquiv_natural (P : Dᵒᵖ ⥤ Type (w))
    {A B : Sheaf J Ab.{w}} (f : freeAbSheaf (J:=J) P ⟶ A) (g : A ⟶ B) :
    freeAbSheafHomEquiv P B (f ≫ g) =
      freeAbSheafHomEquiv P A f ≫ whiskerRight g.hom (forget Ab.{w}) := by
  simp only [freeAbSheafHomEquiv, Equiv.trans_apply, Adjunction.homEquiv_naturality_right]
  rfl

/-- The free module sheaf on a representable presheaf. -/
abbrev moduleSectionsGenerator (U : D) :=
  (sheafInduced S).obj (freeAbSheaf (J:=J) (raisedRepresentable U))

/-- Yoneda evaluation in the coefficient universe, expressed as actual module sections over U. -/
def representableModuleSectionsEquiv (U : D) (M : SheafOfModules.{w} (asRingSheaf S)) :
    (raisedRepresentable U ⟶ ((SheafOfModules.toSheaf (asRingSheaf S)).obj M).obj ⋙ forget Ab.{w}) ≃
      M.val.obj (op U) where
  toFun f := f.app (op U) (homShrinkEquiv U U (𝟙 U))
  invFun x := {
    app V := ↾fun g => M.val.map ((homShrinkEquiv V.unop U).symm g).op x
    naturality := by
      intro V W f
      apply ConcreteCategory.hom_ext
      intro g
      change M.val.map ((homShrinkEquiv W.unop U).symm
        (homShrinkEquiv W.unop U (f.unop ≫ (homShrinkEquiv V.unop U).symm g))).op x =
        M.val.map f (M.val.map ((homShrinkEquiv V.unop U).symm g).op x)
      rw [Equiv.symm_apply_apply, op_comp, M.val.map_comp_apply]
      rfl }
  left_inv f := by
    apply NatTrans.ext
    funext V
    apply ConcreteCategory.hom_ext
    intro g
    let h := (homShrinkEquiv V.unop U).symm g
    have h' := congr($(f.naturality h.op) (homShrinkEquiv U U (𝟙 U)))
    change f.app V (homShrinkEquiv V.unop U (h ≫
      (homShrinkEquiv U U).symm (homShrinkEquiv U U (𝟙 U)))) =
      M.val.map h.op (f.app (op U) (homShrinkEquiv U U (𝟙 U))) at h'
    rw [Equiv.symm_apply_apply, Category.comp_id] at h'
    change f.app V (homShrinkEquiv V.unop U ((homShrinkEquiv V.unop U).symm g)) = _ at h'
    rw [Equiv.apply_symm_apply] at h'
    exact h'.symm
  right_inv x := by
    change M.val.map ((homShrinkEquiv U U).symm (homShrinkEquiv U U (𝟙 U))).op x = x
    rw [Equiv.symm_apply_apply, op_id, M.val.map_id]
    rfl

/-- The free module sheaf on the representable represents evaluation over U. -/
def moduleSectionsGeneratorHomEquiv (U : D) (M : SheafOfModules.{w} (asRingSheaf S)) :
    (moduleSectionsGenerator S U ⟶ M) ≃ M.val.obj (op U) :=
  ((sheafInducedAdj S).homEquiv _ M).trans
    ((freeAbSheafHomEquiv (raisedRepresentable U) _).trans (representableModuleSectionsEquiv S U M))

theorem moduleSectionsGeneratorHomEquiv_natural (U : D)
    {M N : SheafOfModules.{w} (asRingSheaf S)}
    (f : moduleSectionsGenerator S U ⟶ M) (g : M ⟶ N) :
    moduleSectionsGeneratorHomEquiv S U N (f ≫ g) =
      g.val.app (op U) (moduleSectionsGeneratorHomEquiv S U M f) := by
  simp only [moduleSectionsGeneratorHomEquiv, Equiv.trans_apply,
    Adjunction.homEquiv_naturality_right, freeAbSheafHomEquiv_natural]
  rfl

attribute [local instance] ringedSite_toAb_finiteColimits
variable [EnoughInjectives (Sheaf J Ab.{w})]
variable [EnoughInjectives (SheafOfModules.{w} (asRingSheaf S))]
variable [HasExt.{a} (Sheaf J Ab.{w})]
variable [HasExt.{b} (SheafOfModules.{w} (asRingSheaf S))]

/-- All-degree cohomology comparison over a site object. Its two sources
are the module and abelian sheaves freely generated by that object. -/
def moduleObjectCohomologyEquiv (U : D)
    (M : SheafOfModules.{w} (asRingSheaf S)) (n : ℕ) :
    Ext.{b} (moduleSectionsGenerator S U) M n ≃+
      Ext.{a} (freeAbSheaf (J:=J) (raisedRepresentable U))
        ((SheafOfModules.toSheaf (asRingSheaf S)).obj M) n :=
  AddEquiv.ofBijective (inducedExtMap S (freeAbSheaf (raisedRepresentable U)) M n)
    (inducedExtMap_bijective S _ (freeAbSheaf_torsionFree _) M n)

theorem moduleObjectCohomologyEquiv_postcomp (U : D)
    {M N : SheafOfModules.{w} (asRingSheaf S)} (g : M ⟶ N) (n : ℕ)
    (x : Ext.{b} (moduleSectionsGenerator S U) M n) :
    moduleObjectCohomologyEquiv S U N n (x.comp (Ext.mk₀ g) (add_zero n)) =
      (moduleObjectCohomologyEquiv S U M n x).comp
        (Ext.mk₀ ((SheafOfModules.toSheaf (asRingSheaf S)).map g)) (add_zero n) :=
  inducedExtMap_postcomp S _ g n x

theorem moduleObjectCohomologyEquiv_connect (U : D)
    {Q : ShortComplex (SheafOfModules.{w} (asRingSheaf S))} (hQ : Q.ShortExact)
    (n : ℕ) (x : Ext.{b} (moduleSectionsGenerator S U) Q.X₃ n) :
    moduleObjectCohomologyEquiv S U Q.X₁ (n+1) (x.comp hQ.extClass rfl) =
      (moduleObjectCohomologyEquiv S U Q.X₃ n x).comp
        (hQ.map_of_exact (SheafOfModules.toSheaf (asRingSheaf S))).extClass rfl :=
  inducedExtMap_connect S _ hQ n x

theorem moduleObjectCohomologyEquiv_degreeZero (U : D)
    {M : SheafOfModules.{w} (asRingSheaf S)} (f : moduleSectionsGenerator S U ⟶ M) :
    moduleObjectCohomologyEquiv S U M 0 (Ext.mk₀ f) =
      Ext.mk₀ ((sheafInducedAdj S).homEquiv _ M f) :=
  inducedExtMap_mk₀ S _ f

end TruthMines.Core.Geometry.EtaleMotives

namespace TruthMines.Core.Geometry.EtaleMotives
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable [HasSheafify J Ab.{v}] [J.WEqualsLocallyBijective Ab.{v}]
variable (S : Sheaf J CommRingCat.{v}) [J.HasSheafCompose (forget₂ CommRingCat.{v} RingCat.{v})]
variable [EnoughInjectives (Sheaf J Ab.{v})]
variable [EnoughInjectives (SheafOfModules.{v} (asRingSheaf S))]
variable [HasExt.{a} (Sheaf J Ab.{v})]
variable [HasExt.{b} (SheafOfModules.{v} (asRingSheaf S))]

/-- The free module sheaf on Mathlib's unlifted representable. -/
abbrev nativeModuleSectionsGenerator (U : C) :=
  (sheafInduced S).obj (freeAbSheaf (J:=J) (yoneda.obj U))

/-- The unlifted representable free module also represents actual sections over U. -/
def nativeModuleSectionsGeneratorHomEquiv (U : C)
    (M : SheafOfModules.{v} (asRingSheaf S)) :
    (nativeModuleSectionsGenerator S U ⟶ M) ≃ M.val.obj (op U) :=
  ((sheafInducedAdj S).homEquiv _ M).trans
    ((freeAbSheafHomEquiv (yoneda.obj U) _).trans yonedaEquiv)

theorem nativeModuleSectionsGeneratorHomEquiv_natural (U : C)
    {M N : SheafOfModules.{v} (asRingSheaf S)}
    (f : nativeModuleSectionsGenerator S U ⟶ M) (g : M ⟶ N) :
    nativeModuleSectionsGeneratorHomEquiv S U N (f ≫ g) =
      g.val.app (op U) (nativeModuleSectionsGeneratorHomEquiv S U M f) := by
  simp only [nativeModuleSectionsGeneratorHomEquiv, Equiv.trans_apply,
    Adjunction.homEquiv_naturality_right, freeAbSheafHomEquiv_natural]
  rfl

attribute [local instance] ringedSite_toAb_finiteColimits

/-- When coefficients are in the site hom universe, the abelian target
is exactly Mathlib's H' over U, including on the small étale site. -/
def moduleObjectCohomologyEquiv_native (U : C)
    (M : SheafOfModules.{v} (asRingSheaf S)) (n : ℕ) :
    Ext.{b} (nativeModuleSectionsGenerator S U) M n ≃+
      (((SheafOfModules.toSheaf (asRingSheaf S)).obj M).H' n U : AddCommGrpCat.{a}) := by
  change _ ≃+ Ext.{a} (freeAbSheaf (J:=J) (yoneda.obj U))
    ((SheafOfModules.toSheaf (asRingSheaf S)).obj M) n
  exact AddEquiv.ofBijective (inducedExtMap S (freeAbSheaf (yoneda.obj U)) M n)
    (inducedExtMap_bijective S _ (freeAbSheaf_torsionFree _) M n)


theorem moduleObjectCohomologyEquiv_native_postcomp (U : C)
    {M N : SheafOfModules.{v} (asRingSheaf S)} (g : M ⟶ N) (n : ℕ)
    (x : Ext.{b} (nativeModuleSectionsGenerator S U) M n) :
    moduleObjectCohomologyEquiv_native S U N n (x.comp (Ext.mk₀ g) (add_zero n)) =
      (((Sheaf.cohomologyPresheafFunctor J n).map
        ((SheafOfModules.toSheaf (asRingSheaf S)).map g)).app (op U))
        (moduleObjectCohomologyEquiv_native S U M n x) :=
  inducedExtMap_postcomp S _ g n x

end TruthMines.Core.Geometry.EtaleMotives
