module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.ZariskiSignedBar

/-! # The two-sided envelope bar before sheafification

The simplicial operators and the Zariski restriction maps commute on the
two-sided bar itself, before multiplication of the two endpoint factors.
In particular its terms retain the true tensor-envelope module structure.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicTopology AlgebraicGeometry
open scoped MonoidalCategory Simplicial TensorProduct

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR

open SignedBar

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [CommRing k]

/-- Take the two endpoint factors using the native tensor product. -/
def tensorEnvelopeFunctor : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k where
  obj A := (CommAlgCat.binaryCofan A A).pt
  map g := g ⊗ₘ g
  map_id A := by change 𝟙 A ⊗ₘ 𝟙 A = 𝟙 (A ⊗ A); simp
  map_comp g h := by change (g ≫ h) ⊗ₘ (g ≫ h) = _; simp

/-- Vary all bar slots simultaneously. -/
def barSlotFunctor (J : SimplexCategoryᵒᵖ) : CommAlgCat.{u} k ⥤ CommAlgCat.{u} k :=
  sigmaConst ⋙ (evaluation _ _).obj (cutIndexFunctor.obj J)

@[reassoc]
theorem barFactor_restrict {A B : CommAlgCat.{u} k} (g : A ⟶ B)
    (J : SimplexCategoryᵒᵖ) (i : cutIndexFunctor.obj J) :
    barFactor A J i ≫ (barSlotFunctor J).map g = g ≫ barFactor B J i :=
  by
  change Limits.Sigma.ι _ i ≫ Limits.Sigma.map (fun _ : cutIndexFunctor.obj J => g) = _
  simp [barFactor] <;> rfl

private theorem tensorEnvelope_inl {A B : CommAlgCat.{u} k} (g : A ⟶ B) :
    (CommAlgCat.binaryCofan A A).inl ≫ tensorEnvelopeFunctor.map g =
      g ≫ (CommAlgCat.binaryCofan B B).inl := by
  ext a
  change Algebra.TensorProduct.map g.hom g.hom (a ⊗ₜ[k] 1) = g.hom a ⊗ₜ[k] 1
  simp

private theorem tensorEnvelope_inr {A B : CommAlgCat.{u} k} (g : A ⟶ B) :
    (CommAlgCat.binaryCofan A A).inr ≫ tensorEnvelopeFunctor.map g =
      g ≫ (CommAlgCat.binaryCofan B B).inr := by
  ext a
  change Algebra.TensorProduct.map g.hom g.hom (1 ⊗ₜ[k] a) = 1 ⊗ₜ[k] g.hom a
  simp

/-- The two endpoint inclusions vary naturally in the chart algebra. -/
def barSlotEndpoints (J : SimplexCategoryᵒᵖ) :
    tensorEnvelopeFunctor (k := k) ⟶ barSlotFunctor J where
  app A := endpointApp A J
  naturality A B g := by
    apply (CommAlgCat.binaryCofanIsColimit A A).hom_ext
    rintro ⟨i⟩
    cases i
    · change (CommAlgCat.binaryCofan A A).inl ≫ _ ≫ endpointApp B J =
        (CommAlgCat.binaryCofan A A).inl ≫ endpointApp A J ≫ _
      rw [← Category.assoc, tensorEnvelope_inl, Category.assoc,
        endpointApp_inl, endpointApp_inl_assoc, barFactor_restrict]
    · change (CommAlgCat.binaryCofan A A).inr ≫ _ ≫ endpointApp B J =
        (CommAlgCat.binaryCofan A A).inr ≫ endpointApp A J ≫ _
      rw [← Category.assoc, tensorEnvelope_inr, Category.assoc,
        endpointApp_inr, endpointApp_inr_assoc, barFactor_restrict]

/-- Regard the actual affine section algebras as one diagram over the base. -/
def siteChartDiagram {X S : Scheme.{u}} (f : X ⟶ S) :
    X.AffineZariskiSiteᵒᵖ ⥤ CommAlgCat (baseGlobalSections S) where
  obj U := barChartAlgebra f U.unop
  map g := barChartHom f g.unop
  map_id U := barChartHom_id f U.unop
  map_comp g h := barChartHom_comp f g.unop h.unop

variable {C : Type u} [Category.{u} C]

/-- Algebras under a diagram of rings give actual module presheaves.
At every chart this uses the existing scalar action of an algebra under
the chart ring. -/
def diagramUnderModules (R : Cᵒᵖ ⥤ CommAlgCat.{u} k) :
    Under R ⥤ PresheafOfModulesOfCommRing.{u} (R ⋙ forget₂ _ CommRingCat.{u}) where
  obj P := by
    refine PresheafOfModulesOfCommRing.mk
      (fun U => (underModuleFunctor (R.obj U)).obj (Under.mk (P.hom.app U)))
      (fun {U V} g => ModuleCat.ofHom
        (Y := (ModuleCat.restrictScalars (R.map g).hom.toRingHom).obj
          ((underModuleFunctor (R.obj V)).obj (Under.mk (P.hom.app V))))
        { toFun := (P.right.map g).hom
          map_add' := map_add _
          map_smul' := ?_ }) ?_ ?_
    · intro r m
      change (P.right.map g).hom ((P.hom.app U).hom r * (show P.right.obj U from m)) =
        (P.hom.app V).hom ((R.map g).hom r) * (P.right.map g).hom (show P.right.obj U from m)
      rw [map_mul]
      exact congrArg (· * (P.right.map g).hom m)
        (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (P.hom.naturality g).symm) r)
    · intro U
      ext m
      exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (P.right.map_id U)) m
    · intro U V W g h
      ext m
      exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (P.right.map_comp g h)) m
  map {P Q} a := by
    refine PresheafOfModulesOfCommRing.homMk
      (fun U => (underModuleFunctor (R.obj U)).map (Under.homMk (a.right.app U) ?_)) ?_
    · exact NatTrans.congr_app (Under.w a) U
    · intro U V g
      ext m
      exact DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (a.right.naturality g)) m
  map_id P := by ext U m; rfl
  map_comp g h := by ext U m; rfl

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.ZariskiHKR
