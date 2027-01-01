module

public import TruthMines.Core.AlgebraicGeometry.Hodge.HKR.GeometricFirstPrincipalSequence

/-! # Functoriality of the principal-parts sequence in its coefficient -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct MonoidalCategory ChangeOfRings
namespace TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
open ZariskiHKR GlobalHKR
universe u
variable {X S : Scheme.{u}} (f : X ⟶ S) {M N : PresheafOfModulesOfCommRing.{u} (siteRings X)}
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem siteJetTmul_map (g : M ⟶ N) (U : X.AffineZariskiSite)
    (j : (siteJetRings f).obj (op U)) (m : M.obj (op U)) :
    ((siteJetCoefficient f).map g).app (op U) (siteJetTmul f M U j m) =
      siteJetTmul f N U j (g.app (op U) m) := rfl

abbrev mapConormalCoefficient (g : M ⟶ N) := 𝟙 (siteDifferentials f) ⊗ₘ g

/-- This is a morphism of the actual two-endpoint extensions, not a
comparison after passing to stalks or forgetting the left action. -/
def siteCoefficientSequenceMap (g : M ⟶ N) : siteCoefficientSequence f M ⟶ siteCoefficientSequence f N where
  τ₁ := (restrictSiteFold f).map (mapConormalCoefficient f g)
  τ₂ := (siteJetCoefficient f).map g
  τ₃ := (restrictSiteFold f).map g
  comm₁₂ := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    induction (show ((siteDifferentials f).obj U) ⊗[(siteRings X).obj U] (M.obj U) from x)
        using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul v m =>
      change chartConormal f N U.unop (v ⊗ₜ[(siteRings X).obj U] (g.app U m)) =
        ((siteJetCoefficient f).map g).app U (chartConormal f M U.unop (v ⊗ₜ[(siteRings X).obj U] m))
      rw [chartConormal_tmul, chartConormal_tmul, siteJetTmul_map]
  comm₂₃ := by
    apply PresheafOfModules.hom_ext
    intro U
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let R := (siteRings X).obj U
    let J := (siteJetRings f).obj U
    let a := ((siteJetRightRings f).app U).hom
    let C := (ModuleCat.restrictScalars a).obj (ModuleCat.of J J)
    induction (show C ⊗[R] (M.obj U) from x) using TensorProduct.inductionOn with
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul j m =>
      change chartReduction f N U.unop (((siteJetCoefficient f).map g).app U (siteJetTmul f M U.unop j m)) =
        g.app U (chartReduction f M U.unop (siteJetTmul f M U.unop j m))
      rw [siteJetTmul_map, chartReduction_tmul, chartReduction_tmul]
      exact ((g.app U).hom.map_smul _ m).symm

/-- The original short sequence, now a functor of arbitrary coefficients. -/
def functorialSitePrincipalSequence :
    PresheafOfModulesOfCommRing.{u} (siteRings X) ⥤ ShortComplex (PresheafOfModulesOfCommRing.{u} (siteTensorEnvelope f)) where
  obj := siteCoefficientSequence f
  map := siteCoefficientSequenceMap f
  map_id M := by
    apply ShortComplex.Hom.ext
    · change (restrictSiteFold f).map (𝟙 _ ⊗ₘ 𝟙 _) = 𝟙 _
      rw [MonoidalCategory.id_tensorHom_id]
      exact (restrictSiteFold f).map_id _
    · exact (siteJetCoefficient f).map_id M
    · exact (restrictSiteFold f).map_id M
  map_comp g h := by
    apply ShortComplex.Hom.ext
    · change (restrictSiteFold f).map (𝟙 (siteDifferentials f) ⊗ₘ (g ≫ h)) =
        (restrictSiteFold f).map (𝟙 (siteDifferentials f) ⊗ₘ g) ≫ (restrictSiteFold f).map (𝟙 (siteDifferentials f) ⊗ₘ h)
      rw [← (restrictSiteFold f).map_comp]
      apply congrArg (fun x => (restrictSiteFold f).map x)
      rw [MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
    · exact (siteJetCoefficient f).map_comp g h
    · exact (restrictSiteFold f).map_comp g h

end TruthMines.Core.AlgebraicGeometry.Hodge.Hochschild.Atiyah
