module
public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Functor.Derived.RightDerivedComposition
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
/-!
# Derived localization from injective short exact sequences

The native bounded-below total right derived functors send a sequence of
additive functors which is short exact on injective objects to pointwise
distinguished triangles. We also give the canonical total-derived
composition comparison when the first functor preserves injectives, and
the exact-functor comparison with ordinary localization of complexes.
-/
@[expose] public section
open CategoryTheory Limits Pretriangulated Opposite HomologicalComplex
open DerivedCategory
noncomputable section
namespace TruthMines.Core.CategoryTheory.DerivedLocalization
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Triangle
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
variable (A B E : C ⥤ D) [A.Additive] [B.Additive] [E.Additive]
variable (α : A ⟶ B) (β : B ⟶ E) (h : α ≫ β = 0)

/-- Evaluate the two composable natural transformations as a short complex. -/
def pointwiseSC (M : C) : ShortComplex D :=
  ShortComplex.mk (α.app M) (β.app M) (congrArg (fun t : A ⟶ E => t.app M) h)

/-- Apply the pointwise short complex of functors to an actual complex. -/
def complexSC {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex C c) :
    ShortComplex (HomologicalComplex D c) :=
  ShortComplex.mk ((α.mapHomologicalComplex c).app K) ((β.mapHomologicalComplex c).app K) (by
    ext j
    exact (pointwiseSC A B E α β h (K.X j)).zero)

variable (hr : ∀ M, Injective M → (pointwiseSC A B E α β h M).ShortExact)

include hr in
theorem complexSC_shortExact {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex C c) (hK : ∀ j, Injective (K.X j)) :
    (complexSC A B E α β h K).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro j
  exact hr _ (hK j)

section Derived
variable [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

/-- The actual total right derived functor followed by the bounded-below inclusion. -/
abbrev derivedAmbient (T : C ⥤ D) [T.Additive] :
    DerivedCategory.Plus C ⥤ DerivedCategory D :=
  T.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι

abbrev injectionComplex (I : CochainComplex.Plus (InjectiveObject C)) : CochainComplex.Plus C :=
  (InjectiveObject.ι C).mapCochainComplexPlus.obj I

/-- The localization unit computes the derived functor on a bounded-below injective complex. -/
def injectiveDerivedIso (T : C ⥤ D) [T.Additive]
    (I : CochainComplex.Plus (InjectiveObject C)) :
    DerivedCategory.Q.obj ((T.mapHomologicalComplex (.up ℤ)).obj (injectionComplex I).obj) ≅
      (derivedAmbient T).obj (DerivedCategory.Plus.Q.obj (injectionComplex I)) :=
  ((DerivedCategory.Plus.QCompιIso D).app (T.mapCochainComplexPlus.obj (injectionComplex I))).symm ≪≫
    DerivedCategory.Plus.ι.mapIso (asIso (T.rightDerivedFunctorPlusUnit.app (injectionComplex I)))

def derivedAmbientMap {T T' : C ⥤ D} [T.Additive] [T'.Additive] (t : T ⟶ T') :
    derivedAmbient T ⟶ derivedAmbient T' :=
  Functor.whiskerRight t.rightDerivedFunctorPlus DerivedCategory.Plus.ι

theorem injectiveDerivedIso_natural {T T' : C ⥤ D} [T.Additive] [T'.Additive] (t : T ⟶ T')
    (I : CochainComplex.Plus (InjectiveObject C)) :
    DerivedCategory.Q.map ((t.mapHomologicalComplex (.up ℤ)).app (injectionComplex I).obj) ≫
      (injectiveDerivedIso T' I).hom =
    (injectiveDerivedIso T I).hom ≫ (derivedAmbientMap t).app (DerivedCategory.Plus.Q.obj (injectionComplex I)) := by
  let K := injectionComplex I
  let e := DerivedCategory.Plus.QCompιIso D
  have hn := e.inv.naturality ((t.mapCochainComplexPlus).app K)
  change DerivedCategory.Q.map ((t.mapHomologicalComplex (.up ℤ)).app K.obj) ≫
      e.inv.app (T'.mapCochainComplexPlus.obj K) =
    e.inv.app (T.mapCochainComplexPlus.obj K) ≫
      DerivedCategory.Plus.ι.map (DerivedCategory.Plus.Q.map ((t.mapCochainComplexPlus).app K)) at hn
  simp only [injectiveDerivedIso, Iso.trans_hom, Functor.mapIso_hom, asIso_hom,
    derivedAmbientMap, Functor.whiskerRight_app, Category.assoc]
  change DerivedCategory.Q.map ((t.mapHomologicalComplex (.up ℤ)).app K.obj) ≫
    e.inv.app (T'.mapCochainComplexPlus.obj K) ≫
      DerivedCategory.Plus.ι.map (T'.rightDerivedFunctorPlusUnit.app K) =
    e.inv.app (T.mapCochainComplexPlus.obj K) ≫
      DerivedCategory.Plus.ι.map (T.rightDerivedFunctorPlusUnit.app K) ≫
      DerivedCategory.Plus.ι.map (t.rightDerivedFunctorPlus.app (DerivedCategory.Plus.Q.obj K))
  rw [reassoc_of% hn, ← Functor.map_comp, ← NatTrans.rightDerivedFunctorPlus_fac_app,
    Functor.map_comp]

include hr in
theorem derived_distinguished (K : DerivedCategory.Plus C) (m : ℤ) [K.IsGE m] :
    ∃ δ : (derivedAmbient E).obj K ⟶ ((derivedAmbient A).obj K)⟦(1 : ℤ)⟧,
      Triangle.mk ((derivedAmbientMap α).app K) ((derivedAmbientMap β).app K) δ ∈
        distTriang (DerivedCategory D) := by
  obtain ⟨I, _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso K m
  let K₀ := injectionComplex I
  let Q₀ := DerivedCategory.Plus.Q.obj K₀
  let S := complexSC A B E α β h K₀.obj
  have hS : S.ShortExact :=
    complexSC_shortExact A B E α β h hr K₀.obj (fun j => by
      change Injective ((InjectiveObject.ι C).obj (I.obj.X j))
      infer_instance)
  let eA := injectiveDerivedIso A I ≪≫ (derivedAmbient A).mapIso e
  let eB := injectiveDerivedIso B I ≪≫ (derivedAmbient B).mapIso e
  let eE := injectiveDerivedIso E I ≪≫ (derivedAmbient E).mapIso e
  let δ := eE.inv ≫ triangleOfSESδ hS ≫ eA.hom⟦(1 : ℤ)⟧'
  refine ⟨δ, isomorphic_distinguished _ (triangleOfSES_distinguished hS) _ ?_⟩
  refine (Triangle.isoMk _ _ eA eB eE ?_ ?_ ?_).symm
  · change DerivedCategory.Q.map S.f ≫ eB.hom = eA.hom ≫ (derivedAmbientMap α).app K
    change DerivedCategory.Q.map ((α.mapHomologicalComplex (.up ℤ)).app K₀.obj) ≫
        (injectiveDerivedIso B I).hom ≫ (derivedAmbient B).map e.hom =
      ((injectiveDerivedIso A I).hom ≫ (derivedAmbient A).map e.hom) ≫ (derivedAmbientMap α).app K
    rw [reassoc_of% injectiveDerivedIso_natural α I, Category.assoc,
      (derivedAmbientMap α).naturality e.hom]
  · change DerivedCategory.Q.map S.g ≫ eE.hom = eB.hom ≫ (derivedAmbientMap β).app K
    change DerivedCategory.Q.map ((β.mapHomologicalComplex (.up ℤ)).app K₀.obj) ≫
        (injectiveDerivedIso E I).hom ≫ (derivedAmbient E).map e.hom =
      ((injectiveDerivedIso B I).hom ≫ (derivedAmbient B).map e.hom) ≫ (derivedAmbientMap β).app K
    rw [reassoc_of% injectiveDerivedIso_natural β I, Category.assoc,
      (derivedAmbientMap β).naturality e.hom]
  · change triangleOfSESδ hS ≫ eA.hom⟦(1 : ℤ)⟧' = eE.hom ≫ δ
    simp [δ]

include hr in
/-- A pointwise short exact sequence on injectives yields distinguished triangles
with the specified derived maps, on every bounded-below object. -/
theorem derived_distinguished_all (K : DerivedCategory.Plus C) :
    ∃ δ : (derivedAmbient E).obj K ⟶ ((derivedAmbient A).obj K)⟦(1 : ℤ)⟧,
      Triangle.mk ((derivedAmbientMap α).app K) ((derivedAmbientMap β).app K) δ ∈
        distTriang (DerivedCategory D) := by
  obtain ⟨m, hm⟩ := K.property
  let : K.IsGE m := (DerivedCategory.Plus.isGE_ι_obj_iff K m).1 hm
  exact derived_distinguished A B E α β h hr K m
end Derived

end Triangle

section Composition
variable {C D E : Type*} [Category C] [Category D] [Category E] [Abelian C] [Abelian D] [Abelian E]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  [EnoughInjectives C] [EnoughInjectives D]

variable (A : C ⥤ D) (B : D ⥤ E) [A.Additive] [B.Additive]

def mapPlusCompIso :
    A.mapCochainComplexPlus ⋙ B.mapCochainComplexPlus ≅ (A ⋙ B).mapCochainComplexPlus :=
  Iso.refl _

/-- The canonical comparison from the total derived composite to the composite
of total right derived functors, induced by their localization units. -/
def derivedCompComparison :
    (A ⋙ B).rightDerivedFunctorPlus ⟶ A.rightDerivedFunctorPlus ⋙ B.rightDerivedFunctorPlus :=
  Functor.natTransOfIsRightDerivedFunctorComp (mapPlusCompIso A B)
    DerivedCategory.Plus.Q DerivedCategory.Plus.Q DerivedCategory.Plus.Q
    (CochainComplex.Plus.quasiIso C) A.rightDerivedFunctorPlusUnit
    B.rightDerivedFunctorPlusUnit (A ⋙ B).rightDerivedFunctorPlusUnit

variable [A.PreservesInjectiveObjects]

def mapInjectivePlus (I : CochainComplex.Plus (InjectiveObject C)) :
    CochainComplex.Plus (InjectiveObject D) := by
  let K := A.mapCochainComplexPlus.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj I)
  have hK (n : ℤ) : Injective (K.obj.X n) :=
    A.injective_obj_of_injective (I.obj.X n).property
  let L := HomologicalComplex.liftObjectProperty _ K.obj hK
  refine ⟨L, ?_⟩
  obtain ⟨m,hm⟩ := K.property
  refine ⟨m, ?_⟩
  rwa [← CochainComplex.isStrictlyGE_mapHomologicalComplex_obj_iff _ (InjectiveObject.ι D)]

omit [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C] [EnoughInjectives D] in
theorem mapInjectivePlus_inclusion (I : CochainComplex.Plus (InjectiveObject C)) :
    (InjectiveObject.ι D).mapCochainComplexPlus.obj (mapInjectivePlus A I) =
      A.mapCochainComplexPlus.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj I) := rfl

instance derivedUnit_mapInjective (I : CochainComplex.Plus (InjectiveObject C)) :
    IsIso (B.rightDerivedFunctorPlusUnit.app
      (A.mapCochainComplexPlus.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj I))) := by
  rw [← mapInjectivePlus_inclusion]
  infer_instance

instance derivedCompComparisonIsIso_app (K : DerivedCategory.Plus C) :
    IsIso ((derivedCompComparison A B).app K) := by
  obtain ⟨m,hm⟩ := K.property
  let : K.IsGE m := (DerivedCategory.Plus.isGE_ι_obj_iff K m).1 hm
  obtain ⟨I, _, ⟨e⟩⟩ := DerivedCategory.Plus.exists_injective_nonempty_iso K m
  have hi : IsIso ((derivedCompComparison A B).app
      (DerivedCategory.Plus.Q.obj ((InjectiveObject.ι C).mapCochainComplexPlus.obj I))) :=
    Functor.isIso_natTransOfIsRightDerivedFunctorComp_app
      (mapPlusCompIso A B) DerivedCategory.Plus.Q DerivedCategory.Plus.Q DerivedCategory.Plus.Q
      (CochainComplex.Plus.quasiIso C) A.rightDerivedFunctorPlusUnit
      B.rightDerivedFunctorPlusUnit (A ⋙ B).rightDerivedFunctorPlusUnit _
  let τ := derivedCompComparison A B
  have h := τ.naturality e.hom
  have hc : IsIso (((A ⋙ B).rightDerivedFunctorPlus).map e.hom ≫ τ.app K) := by
    rw [h]
    infer_instance
  exact (isIso_comp_left_iff _ _).1 hc

/-- If the first functor preserves injectives, the canonical derived-composite
comparison is a natural isomorphism on the whole bounded-below category. -/
def derivedCompIso :
    (A ⋙ B).rightDerivedFunctorPlus ≅ A.rightDerivedFunctorPlus ⋙ B.rightDerivedFunctorPlus :=
  NatIso.ofComponents (fun K => asIso ((derivedCompComparison A B).app K))
    (fun f => (derivedCompComparison A B).naturality f)

end Composition

section Exact
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
variable (A : C ⥤ D) [A.Additive] [PreservesFiniteLimits A] [PreservesFiniteColimits A]

omit [HasDerivedCategory C] in
theorem exact_inverts :
    (CochainComplex.Plus.quasiIso C).IsInvertedBy (A.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q) := by
  intro K L f h
  change IsIso (DerivedCategory.Plus.Q.map (A.mapCochainComplexPlus.map f))
  apply Localization.inverts (DerivedCategory.Plus.Q (C := D)) (CochainComplex.Plus.quasiIso D)
  rw [CochainComplex.Plus.quasiIso_iff]
  rw [CochainComplex.Plus.quasiIso_iff] at h
  let := h
  change QuasiIso ((A.mapHomologicalComplex (.up ℤ)).map f.hom)
  infer_instance

/-- An exact functor acts on the bounded-below derived category by localizing
its ordinary action on complexes. -/
def exactDerivedPlus : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D :=
  Localization.lift _ (exact_inverts A) DerivedCategory.Plus.Q

def exactDerivedPlusFactors :
    DerivedCategory.Plus.Q ⋙ exactDerivedPlus A ≅ A.mapCochainComplexPlus ⋙ DerivedCategory.Plus.Q :=
  Localization.fac _ (exact_inverts A) DerivedCategory.Plus.Q

variable [EnoughInjectives C]

instance exactUnitIso : IsIso A.rightDerivedFunctorPlusUnit :=
  Functor.isIso_of_isRightDerivedFunctor_of_inverts _ _ (exact_inverts A)

/-- The exact-functor action agrees with the native total right derived functor. -/
def exactDerivedPlusIso : A.rightDerivedFunctorPlus ≅ exactDerivedPlus A :=
  Localization.liftNatIso DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C)
    _ _ _ _ ((asIso A.rightDerivedFunctorPlusUnit).symm ≪≫ (exactDerivedPlusFactors A).symm)

def exactAmbientFactors :
    DerivedCategory.Plus.Q ⋙ (exactDerivedPlus A ⋙ DerivedCategory.Plus.ι) ≅
      DerivedCategory.Plus.Q ⋙ (DerivedCategory.Plus.ι ⋙ A.mapDerivedCategory) :=
  (Functor.associator _ _ _).symm ≪≫
  Functor.isoWhiskerRight (exactDerivedPlusFactors A) _ ≪≫
  Functor.associator _ _ _ ≪≫
  Functor.isoWhiskerLeft _ (DerivedCategory.Plus.QCompιIso D) ≪≫
  (Functor.associator _ _ _).symm ≪≫
  Functor.isoWhiskerRight A.mapCochainComplexPlusCompι _ ≪≫
  Functor.associator _ _ _ ≪≫
  Functor.isoWhiskerLeft _ A.mapDerivedCategoryFactors.symm ≪≫
  (Functor.associator _ _ _).symm ≪≫
  Functor.isoWhiskerRight (DerivedCategory.Plus.QCompιIso C).symm _ ≪≫
  Functor.associator _ _ _

def exactDerivedAmbientIso :
    exactDerivedPlus A ⋙ DerivedCategory.Plus.ι ≅ DerivedCategory.Plus.ι ⋙ A.mapDerivedCategory :=
  Localization.liftNatIso DerivedCategory.Plus.Q (CochainComplex.Plus.quasiIso C)
    _ _ _ _ (exactAmbientFactors A)

def rightDerivedExactAmbientIso :
    A.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ≅ DerivedCategory.Plus.ι ⋙ A.mapDerivedCategory :=
  Functor.isoWhiskerRight (exactDerivedPlusIso A) _ ≪≫ exactDerivedAmbientIso A

def rightDerivedIdAmbientIso :
    (𝟭 C).rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.ι ≅ DerivedCategory.Plus.ι :=
  rightDerivedExactAmbientIso (𝟭 C) ≪≫ Functor.isoWhiskerLeft _ (Functor.mapDerivedCategoryIdIso C) ≪≫
    Functor.rightUnitor _

end Exact

end TruthMines.Core.CategoryTheory.DerivedLocalization
