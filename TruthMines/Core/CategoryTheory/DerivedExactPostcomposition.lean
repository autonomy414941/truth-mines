module
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Exact postcomposition of right-derived functors

Using the actual chosen injective resolutions and native homology,
an exact additive postcomposition commutes with ordinary right-derived
functors in every degree. The comparison is natural in both the source
object and the exact postcomposition. These comparisons are used for
evaluation of presheaves and exact sheafification.
-/

@[expose] public section
open CategoryTheory HomologicalComplex Limits
noncomputable section
namespace TruthMines.Core.CategoryTheory.DerivedExactPostcomposition
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
variable {C D E : Type*} [Category C] [Category D] [Category E]
  [Abelian C] [Abelian D] [Abelian E] [EnoughInjectives C]
  (F : C ⥤ D) [F.Additive]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- Exact postcomposition commutes with homology of the native complex. -/
def complexHomologyPostcompIso (K : CochainComplex C ℕ) (n : ℕ) :
    (((F ⋙ G).mapHomologicalComplex (.up ℕ)).obj K).homology n ≅
      G.obj (((F.mapHomologicalComplex (.up ℕ)).obj K).homology n) :=
  (((F.mapHomologicalComplex (.up ℕ)).obj K).sc n).mapHomologyIso G

omit [EnoughInjectives C] in
@[reassoc] theorem complexHomologyPostcompIso_naturality {K L : CochainComplex C ℕ} (f : K ⟶ L) (n : ℕ) :
    homologyMap (((F ⋙ G).mapHomologicalComplex (.up ℕ)).map f) n ≫
      (complexHomologyPostcompIso F G L n).hom =
    (complexHomologyPostcompIso F G K n).hom ≫
      G.map (homologyMap ((F.mapHomologicalComplex (.up ℕ)).map f) n) :=
  ShortComplex.mapHomologyIso_hom_naturality
    ((shortComplexFunctor _ (.up ℕ) n).map ((F.mapHomologicalComplex (.up ℕ)).map f)) G

/-- Applying an exact functor after an ordinary right-derived functor
is naturally the right-derived functor of the composite. -/
def rightDerivedExactPostcompIso (n : ℕ) :
    (F ⋙ G).rightDerived n ≅ F.rightDerived n ⋙ G :=
  NatIso.ofComponents (fun A =>
    let I := injectiveResolution A
    I.isoRightDerivedObj (F ⋙ G) n ≪≫ complexHomologyPostcompIso F G I.cocomplex n ≪≫
      G.mapIso (I.isoRightDerivedObj F n).symm) (fun {A B} f => by
      let I := injectiveResolution A
      let J := injectiveResolution B
      let φ := InjectiveResolution.desc f J I
      have hφ : I.ι.f 0 ≫ φ.f 0 = f ≫ J.ι.f 0 := by
        simpa only [CochainComplex.single₀_map_f_zero] using InjectiveResolution.desc_commutes_zero f J I
      have h1 := InjectiveResolution.isoRightDerivedObj_hom_naturality f I J φ hφ (F ⋙ G) n
      have h2 := InjectiveResolution.isoRightDerivedObj_inv_naturality f I J φ hφ F n
      change ((F ⋙ G).rightDerived n).map f ≫
          (J.isoRightDerivedObj (F ⋙ G) n).hom ≫ (complexHomologyPostcompIso F G J.cocomplex n).hom ≫
          G.map (J.isoRightDerivedObj F n).inv =
        ((I.isoRightDerivedObj (F ⋙ G) n).hom ≫ (complexHomologyPostcompIso F G I.cocomplex n).hom ≫
          G.map (I.isoRightDerivedObj F n).inv) ≫ G.map ((F.rightDerived n).map f)
      rw [reassoc_of% h1]
      change (I.isoRightDerivedObj (F ⋙ G) n).hom ≫
        homologyMap (((F ⋙ G).mapHomologicalComplex (.up ℕ)).map φ) n ≫
        (complexHomologyPostcompIso F G J.cocomplex n).hom ≫ G.map (J.isoRightDerivedObj F n).inv = _
      have h3 := complexHomologyPostcompIso_naturality_assoc F G φ n (G.map (J.isoRightDerivedObj F n).inv)
      erw [h3]
      simp only [Category.assoc]
      rw [← G.map_comp]
      erw [← h2]
      rw [G.map_comp])

variable (G' : D ⥤ E) [G'.Additive] [PreservesFiniteLimits G'] [PreservesFiniteColimits G']
omit [EnoughInjectives C] in
@[reassoc] theorem complexHomologyPostcompIso_change (β : G ⟶ G') (K : CochainComplex C ℕ) (n : ℕ) :
    homologyMap (((Functor.whiskerLeft F β).mapHomologicalComplex (.up ℕ)).app K) n ≫
      (complexHomologyPostcompIso F G' K n).hom =
    (complexHomologyPostcompIso F G K n).hom ≫ β.app (((F.mapHomologicalComplex (.up ℕ)).obj K).homology n) := by
  have h := NatTrans.app_homology β (((F.mapHomologicalComplex (.up ℕ)).obj K).sc n)
  change β.app (((F.mapHomologicalComplex (.up ℕ)).obj K).homology n) =
    (complexHomologyPostcompIso F G K n).inv ≫
      homologyMap (((Functor.whiskerLeft F β).mapHomologicalComplex (.up ℕ)).app K) n ≫
      (complexHomologyPostcompIso F G' K n).hom at h
  rw [h, Iso.hom_inv_id_assoc]

/-- The exact-postcomposition comparison is natural in the exact functor. -/
theorem rightDerivedExactPostcompIso_change (β : G ⟶ G') (A : C) (n : ℕ) :
    ((Functor.whiskerLeft F β).rightDerived n).app A ≫ (rightDerivedExactPostcompIso F G' n).hom.app A =
      (rightDerivedExactPostcompIso F G n).hom.app A ≫ β.app ((F.rightDerived n).obj A) := by
  let I := injectiveResolution A
  rw [I.rightDerived_app_eq]
  simp only [rightDerivedExactPostcompIso, NatIso.ofComponents_hom_app, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom]
  change ((I.isoRightDerivedObj (F ⋙ G) n).hom ≫
    homologyMap (((Functor.whiskerLeft F β).mapHomologicalComplex (.up ℕ)).app I.cocomplex) n ≫
      (I.isoRightDerivedObj (F ⋙ G') n).inv) ≫
      (I.isoRightDerivedObj (F ⋙ G') n).hom ≫
      (complexHomologyPostcompIso F G' I.cocomplex n).hom ≫ G'.map (I.isoRightDerivedObj F n).inv =
    ((I.isoRightDerivedObj (F ⋙ G) n).hom ≫ (complexHomologyPostcompIso F G I.cocomplex n).hom ≫
      G.map (I.isoRightDerivedObj F n).inv) ≫ β.app ((F.rightDerived n).obj A)
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  have h := complexHomologyPostcompIso_change_assoc F G G' β I.cocomplex n (G'.map (I.isoRightDerivedObj F n).inv)
  erw [h, β.naturality (I.isoRightDerivedObj F n).inv]
  rfl
end TruthMines.Core.CategoryTheory.DerivedExactPostcomposition

namespace TruthMines.Core.CategoryTheory.DerivedExactPostcomposition
variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [EnoughInjectives C]
variable {F G : C ⥤ D} [F.Additive] [G.Additive]
def rightDerivedMapIso (e : F ≅ G) (n : ℕ) : F.rightDerived n ≅ G.rightDerived n where
  hom := e.hom.rightDerived n
  inv := e.inv.rightDerived n
  hom_inv_id := by rw [← NatTrans.rightDerived_comp, Iso.hom_inv_id, NatTrans.rightDerived_id]
  inv_hom_id := by rw [← NatTrans.rightDerived_comp, Iso.inv_hom_id, NatTrans.rightDerived_id]
end TruthMines.Core.CategoryTheory.DerivedExactPostcomposition

