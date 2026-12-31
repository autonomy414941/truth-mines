module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.BundleSheafTrace

/-! # Normalization of the sheaf-Ext trace

In degree zero the derived trace is literally the coefficient-valued
trace of the underlying map. On a free chart its value on the identity
is the rank, not a scalar multiple chosen in the Hochschild comparison. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry MonoidalCategory
open scoped MonoidalCategory
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
open ZariskiHKR GlobalHKR
universe u
variable {X : Scheme.{u}} (P : basisModuleSheaf X)
  (h : ∀ ⦃U V : X.AffineZariskiSiteᵒᵖ⦄ (e : U ⟶ V), IsIso (comparison (basisSections P) e))
  [∀ U, Module.Finite ((siteCommRingSheaf X).obj.obj U) ((basisSections P).obj U)]
  [∀ U, Module.Projective ((siteCommRingSheaf X).obj.obj U) ((basisSections P).obj U)]
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem bundleExtTrace_mk₀ {N : basisModuleSheaf X} (t : P ⟶ (bundleTensor P h).obj N) :
    bundleExtTrace P h (Ext.mk₀ t) = Ext.mk₀ (⟨coefficientTrace (basisSections P) h
      (t.val ≫ (β_ (basisSections P) (basisSections N)).hom)⟩ : basisStructureModule X ⟶ N) := by
  let F := dualBundleTensor P h
  let := (bundleForwardAdj P h).isRightAdjoint
  let := (bundleReverseAdj P h).isLeftAdjoint
  let : F.Additive := Functor.additive_of_preserves_binary_products F
  dsimp only [bundleExtTrace]
  rw [Ext.mapExactFunctor_mk₀ F t, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀]
  apply congrArg Ext.mk₀
  ext1
  change (_ ≫ (dualPresheaf (basisSections P) h ◁ t.val)) ≫
      (dualPresheaf (basisSections P) h ◁ (β_ _ _).hom) ≫ _ =
    _ ≫ (dualPresheaf (basisSections P) h ◁ (t.val ≫ (β_ _ _).hom)) ≫ _
  simp only [Category.assoc, MonoidalCategory.whiskerLeft_comp]

/-- The identity of the bundle with scalars inserted on the right. -/
def bundleScalarIdentity : P ⟶ (bundleTensor P h).obj (basisStructureModule X) :=
  ⟨(λ_ (basisSections P)).inv ≫ (β_ _ (basisSections P)).hom⟩

theorem bundleExtTrace_identity_rank (U : X.AffineZariskiSiteᵒᵖ)
    [Module.Free ((siteCommRingSheaf X).obj.obj U) ((basisSections P).obj U)] :
    (Ext.homEquiv₀ (bundleExtTrace P h (Ext.mk₀ (bundleScalarIdentity P h)))).val.app U
      (1 : (siteCommRingSheaf X).obj.obj U) =
      (Module.finrank ((siteCommRingSheaf X).obj.obj U) ((basisSections P).obj U) :
        (siteCommRingSheaf X).obj.obj U) := by
  rw [bundleExtTrace_mk₀]
  have hz (g : basisStructureModule X ⟶ basisStructureModule X) : Ext.homEquiv₀ (Ext.mk₀ g) = g :=
    Ext.homEquiv₀.apply_symm_apply g
  rw [hz]
  change (coefficientTrace (basisSections P) h (((λ_ _).inv ≫ (β_ _ _).hom) ≫
    (β_ _ _).hom)).app U (1 : (siteCommRingSheaf X).obj.obj U) = _
  rw [Category.assoc, SymmetricCategory.symmetry, Category.comp_id]
  simpa using coefficientTrace_freeChart (basisSections P) h (𝟙 _) U

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.KernelAction
