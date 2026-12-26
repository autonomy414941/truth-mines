module
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Localization.Adjunction
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective

/-!
# Exact adjunctions on derived categories

An adjunction of exact additive functors descends from complexes to the
unbounded derived categories. Its unit and counit are the localizations
of the actual chain maps; an invertible counit remains invertible, and
the unit is invertible on an object if it induces invertible adjunction
units on its cohomology objects. We also prove preservation of
K-injective complexes by a right adjoint with exact left adjoint.
This is the categorical machinery used in Stacks Lemmas 59.79.5
(0AEG) and 13.31.9.
-/

@[expose] public section
open CategoryTheory Limits HomologicalComplex ZeroObject DerivedCategory
noncomputable section
namespace TruthMines.Core.CategoryTheory.DerivedExactAdjunction
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive] (adj : F ⊣ G)
variable {ι : Type*} (c : ComplexShape ι)

def chainUnit : 𝟭 (HomologicalComplex C c) ⟶ F.mapHomologicalComplex c ⋙ G.mapHomologicalComplex c :=
  (Functor.mapHomologicalComplexIdIso C c).inv ≫ adj.unit.mapHomologicalComplex c ≫
    (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) c).inv

def chainCounit : G.mapHomologicalComplex c ⋙ F.mapHomologicalComplex c ⟶ 𝟭 (HomologicalComplex D c) :=
  (Functor.mapHomologicalComplexCompIso (Iso.refl (G ⋙ F)) c).hom ≫ adj.counit.mapHomologicalComplex c ≫
    (Functor.mapHomologicalComplexIdIso D c).hom

@[simp]
theorem chainUnit_f (K : HomologicalComplex C c) (n : ι) :
    ((chainUnit adj c).app K).f n = adj.unit.app (K.X n) := by
  simp [chainUnit]

@[simp]
theorem chainCounit_f (K : HomologicalComplex D c) (n : ι) :
    ((chainCounit adj c).app K).f n = adj.counit.app (K.X n) := by
  simp [chainCounit]

def chainAdjunction : F.mapHomologicalComplex c ⊣ G.mapHomologicalComplex c :=
  Adjunction.mkOfUnitCounit {
    unit := chainUnit adj c
    counit := chainCounit adj c
    left_triangle := by
      ext K : 2
      apply HomologicalComplex.hom_ext
      intro n
      simp
    right_triangle := by
      ext K : 2
      apply HomologicalComplex.hom_ext
      intro n
      simp }

@[simp]
theorem chainAdjunction_unit (K : HomologicalComplex C c) (n : ι) :
    ((chainAdjunction adj c).unit.app K).f n = adj.unit.app (K.X n) :=
  chainUnit_f adj c K n

@[simp]
theorem chainAdjunction_counit (K : HomologicalComplex D c) (n : ι) :
    ((chainAdjunction adj c).counit.app K).f n = adj.counit.app (K.X n) :=
  chainCounit_f adj c K n

variable [HasDerivedCategory C] [HasDerivedCategory D]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

instance derivedSquareF : CatCommSq (F.mapHomologicalComplex (.up ℤ))
    (DerivedCategory.Q (C := C)) (DerivedCategory.Q (C := D)) F.mapDerivedCategory :=
  ⟨F.mapDerivedCategoryFactors.symm⟩

instance derivedSquareG : CatCommSq (G.mapHomologicalComplex (.up ℤ))
    (DerivedCategory.Q (C := D)) (DerivedCategory.Q (C := C)) G.mapDerivedCategory :=
  ⟨G.mapDerivedCategoryFactors.symm⟩

/-- Localize the ordinary adjunction on complexes along the actual quasi-isomorphisms. -/
def exactDerivedAdjunction : F.mapDerivedCategory ⊣ G.mapDerivedCategory :=
  (chainAdjunction adj (.up ℤ)).localization
    DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
    DerivedCategory.Q (HomologicalComplex.quasiIso D (.up ℤ))
    F.mapDerivedCategory G.mapDerivedCategory

theorem exactDerivedAdjunction_unit_Q (K : CochainComplex C ℤ) :
    (exactDerivedAdjunction adj).unit.app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map ((chainAdjunction adj (.up ℤ)).unit.app K) ≫
        G.mapDerivedCategoryFactors.inv.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.inv.app K) := by
  rw [exactDerivedAdjunction, Adjunction.localization_unit_app]
  rfl

theorem exactDerivedAdjunction_counit_Q (K : CochainComplex D ℤ) :
    (exactDerivedAdjunction adj).counit.app (DerivedCategory.Q.obj K) =
      F.mapDerivedCategory.map (G.mapDerivedCategoryFactors.hom.app K) ≫
        F.mapDerivedCategoryFactors.hom.app ((G.mapHomologicalComplex (.up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((chainAdjunction adj (.up ℤ)).counit.app K) := by
  rw [exactDerivedAdjunction, Adjunction.localization_counit_app]
  rfl

section Counit
variable [IsIso adj.counit]

instance chainCounitIso (K : CochainComplex D ℤ) :
    IsIso ((chainAdjunction adj (.up ℤ)).counit.app K) := by
  let : ∀ n, IsIso (((chainAdjunction adj (.up ℤ)).counit.app K).f n) := by
    intro n
    rw [chainAdjunction_counit]
    infer_instance
  exact HomologicalComplex.Hom.isIso_of_components _

instance exactDerivedCounitIso_app (L : DerivedCategory D) :
    IsIso ((exactDerivedAdjunction adj).counit.app L) := by
  let K := DerivedCategory.Q.objPreimage L
  let e := DerivedCategory.Q.objObjPreimageIso L
  have hK : IsIso ((exactDerivedAdjunction adj).counit.app (DerivedCategory.Q.obj K)) := by
    rw [exactDerivedAdjunction_counit_Q]
    infer_instance
  have h := (exactDerivedAdjunction adj).counit.naturality e.hom
  have hc : IsIso ((G.mapDerivedCategory ⋙ F.mapDerivedCategory).map e.hom ≫
      (exactDerivedAdjunction adj).counit.app L) := by
    rw [h]
    infer_instance
  exact (isIso_comp_left_iff _ _).1 hc

end Counit

def chainHomologyComparison (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (n : ℤ) :
    F.mapHomologicalComplex (.up ℤ) ⋙ HomologicalComplex.homologyFunctor D (.up ℤ) n ≅
      HomologicalComplex.homologyFunctor C (.up ℤ) n ⋙ F :=
  NatIso.ofComponents (fun K => (K.sc n).mapHomologyIso F) (fun f =>
    ShortComplex.mapHomologyIso_hom_naturality ((shortComplexFunctor _ (.up ℤ) n).map f) F)

def exactDerivedHomologyFactors (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (n : ℤ) :
    DerivedCategory.Q ⋙ (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D n) ≅
      DerivedCategory.Q ⋙ (DerivedCategory.homologyFunctor C n ⋙ F) :=
  (Functor.associator _ _ _).symm ≪≫
  Functor.isoWhiskerRight F.mapDerivedCategoryFactors _ ≪≫
  Functor.associator _ _ _ ≪≫
  Functor.isoWhiskerLeft _ (DerivedCategory.homologyFunctorFactors D n) ≪≫
  chainHomologyComparison F n ≪≫
  Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors C n).symm _ ≪≫
  Functor.associator _ _ _

/-- Exact functors commute naturally with every cohomology degree. -/
def exactDerivedHomologyIso (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (n : ℤ) :
    F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D n ≅
      DerivedCategory.homologyFunctor C n ⋙ F :=
  Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso C (.up ℤ))
    _ _ _ _ (exactDerivedHomologyFactors F n)


omit [HasDerivedCategory C] [HasDerivedCategory D] in
theorem chainUnit_quasiIso (K : CochainComplex C ℤ)
    (h : ∀ n : ℤ, IsIso (adj.unit.app (K.homology n))) :
    QuasiIso ((chainAdjunction adj (.up ℤ)).unit.app K) := by
  refine ⟨fun n => ?_⟩
  rw [quasiIsoAt_iff_isIso_homologyMap]
  let u := (adj.unit.mapHomologicalComplex (.up ℤ)).app K
  have hp := NatTrans.app_homology adj.unit (K.sc n)
  change adj.unit.app (K.homology n) =
    ((K.sc n).mapHomologyIso (𝟭 C)).inv ≫ homologyMap u n ≫
      ((K.sc n).mapHomologyIso (F ⋙ G)).hom at hp
  have hi : IsIso (((K.sc n).mapHomologyIso (𝟭 C)).inv ≫ homologyMap u n ≫
      ((K.sc n).mapHomologyIso (F ⋙ G)).hom) := by
    rw [← hp]
    exact h n
  have h' := (isIso_comp_left_iff _ _).1 hi
  have : IsIso (homologyMap u n) := (isIso_comp_right_iff _ _).1 h'
  let e₁ := (Functor.mapHomologicalComplexIdIso C (.up ℤ)).app K
  let e₂ := (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ G)) (.up ℤ)).app K
  change IsIso (homologyMap (e₁.inv ≫ u ≫ e₂.inv) n)
  rw [homologyMap_comp, homologyMap_comp]
  infer_instance

theorem exactDerivedUnitIso_Q (K : CochainComplex C ℤ)
    (h : ∀ n : ℤ, IsIso (adj.unit.app (K.homology n))) :
    IsIso ((exactDerivedAdjunction adj).unit.app (DerivedCategory.Q.obj K)) := by
  have := chainUnit_quasiIso adj K h
  rw [exactDerivedAdjunction_unit_Q]
  infer_instance

/-- The actual derived adjunction unit is invertible if its degreewise cohomology units are invertible. -/
theorem exactDerivedUnitIso_of_homology (K : DerivedCategory C)
    (h : ∀ n : ℤ, IsIso (adj.unit.app ((DerivedCategory.homologyFunctor C n).obj K))) :
    IsIso ((exactDerivedAdjunction adj).unit.app K) := by
  let P := DerivedCategory.Q.objPreimage K
  let e := DerivedCategory.Q.objObjPreimageIso K
  have hP (n : ℤ) : IsIso (adj.unit.app (P.homology n)) := by
    let s : P.homology n ≅ (DerivedCategory.homologyFunctor C n).obj K :=
      ((DerivedCategory.homologyFunctorFactors C n).app P).symm ≪≫
        (DerivedCategory.homologyFunctor C n).mapIso e
    have he := adj.unit.naturality s.hom
    have hc : IsIso (adj.unit.app (P.homology n) ≫ (F ⋙ G).map s.hom) := by
      rw [← he]
      let := h n
      infer_instance
    exact (isIso_comp_right_iff _ _).1 hc
  have hp := exactDerivedUnitIso_Q adj P hP
  have he := (exactDerivedAdjunction adj).unit.naturality e.hom
  rw [Functor.id_map] at he
  -- use the opposite direction of naturality to transfer isomorphism
  have hc' : IsIso ((exactDerivedAdjunction adj).unit.app (DerivedCategory.Q.obj P) ≫
      (F.mapDerivedCategory ⋙ G.mapDerivedCategory).map e.hom) := by infer_instance
  rw [← he] at hc'
  exact (isIso_comp_left_iff _ _).1 hc'

include adj in
omit [HasDerivedCategory C] [HasDerivedCategory D] [PreservesFiniteLimits G] [PreservesFiniteColimits G] in
/-- The ordinary right adjoint to an exact additive functor preserves K-injective complexes. -/
theorem exactRightAdjointMapKInjective (J : CochainComplex D ℤ) [J.IsKInjective] :
    CochainComplex.IsKInjective ((G.mapHomologicalComplex (.up ℤ)).obj J) := by
  constructor
  intro K f hK
  let a := chainAdjunction adj (.up ℤ)
  let g := (a.homEquiv K J).symm f
  have hFK : ((F.mapHomologicalComplex (.up ℤ)).obj K).Acyclic := by
    intro n
    rw [exactAt_iff_isZero_homology]
    exact (Functor.map_isZero F ((exactAt_iff_isZero_homology K n).1 (hK n))).of_iso
      ((K.sc n).mapHomologyIso F)
  let h := CochainComplex.IsKInjective.homotopyZero g hFK
  have he : a.unit.app K ≫ (G.mapHomologicalComplex (.up ℤ)).map g = f := by
    change a.homEquiv K J g = f
    exact (a.homEquiv K J).apply_symm_apply f
  exact ⟨(Homotopy.ofEq he.symm).trans (((G.mapHomotopy h).compLeft (a.unit.app K)).trans
    (Homotopy.ofEq (by simp)))⟩

theorem derivedZero_iff_homologyZero {C : Type*} [Category C] [Abelian C]
    [HasDerivedCategory C] (K : DerivedCategory C) :
    IsZero K ↔ ∀ n : ℤ, IsZero ((DerivedCategory.homologyFunctor C n).obj K) := by
  constructor
  · intro h n
    exact Functor.map_isZero _ h
  · intro h
    let f : (0 : DerivedCategory C) ⟶ K := 0
    have hf : IsIso f := (DerivedCategory.isIso_iff C f).2 fun n =>
      (Functor.map_isZero (DerivedCategory.homologyFunctor C n) (isZero_zero _)).isIso (h n) _
    exact (isZero_zero _).of_iso (asIso f).symm

end TruthMines.Core.CategoryTheory.DerivedExactAdjunction
