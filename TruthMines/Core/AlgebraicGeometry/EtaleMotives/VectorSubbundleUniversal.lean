/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorUniversalTest
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorSubbundleChart

/-! # Universal linear form of a closed vector subbundle

For an arbitrary quotient of finite locally free modules, the closed
subbundle inclusion represents precomposition by the quotient morphism.
The comparison is made on the genuine symmetric-algebra affine charts. -/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open TruthMines.Core.Algebra.SymmetricGrading
open TruthMines.Core.AlgebraicGeometry.VectorBundle.SymmetricChart (sectionModule)
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace.Universal
open Projectivization Projectivization.Relative
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
variable {X : Scheme.{u}} {E F : X.Modules} {e f : ℕ}
variable (he : HasLocalFrames E e) (hf : HasLocalFrames F f) (q : E ⟶ F) [Epi q]
local notation "i" => affineQuotient he hf q

theorem restrictForm_quotient_generator (A : Quotient.Index E F e f) (v : sectionModule E e A.tgt) :
    (restrictForm he i (affineQuotient_over he hf q)).app A.tgt.val.val v =
      generatorOn F f hf A.src ((Quotient.sections q A.tgt.val.val) v) := by
  let hW : chartDomain F f hf A.src ≤ i ⁻¹ᵁ chartDomain E e he A.tgt := by
    change _ ≤ (i ≫ projection E e he) ⁻¹ᵁ _
    rw [affineQuotient_over]
  have h := restrictForm_on he (affineQuotient_over he hf q) A.tgt v (chartDomain F f hf A.src) le_rfl
  have h' : (restrictForm he i (affineQuotient_over he hf q)).app A.tgt.val.val v =
      (i).appLE _ _ hW (generatorOn E e he A.tgt v) := by simpa using h
  rw [h']
  apply (ConcreteCategory.bijective_of_isIso (chartRead F f hf A.src).hom).injective
  have hc := affineChartRead_overLE i (chartIn F f hf A.src) (chartIn E e he A.tgt)
    _ _ hW (chartRange F f hf A.src) (chartRange E e he A.tgt) _
    (affineQuotient_on_chart he hf q A)
  have hv := congrArg (fun t ↦ t (generatorOn E e he A.tgt v)) hc
  refine hv.trans ?_
  change linearGraded (Quotient.sections q A.tgt.val.val) ((chartRead E e he A.tgt).hom _) = _
  rw [chartRead_generator,chartRead_generator,linearGraded_generator]

theorem restrictForm_affineQuotient :
    restrictForm he i (affineQuotient_over he hf q) = q ≫ universalForm F f hf := by
  let N := directStructure (projection F f hf)
  apply Scheme.Modules.hom_ext
  intro W
  have h : (restrictForm he i (affineQuotient_over he hf q)).mapPresheaf =
      (q ≫ universalForm F f hf).mapPresheaf := by
    apply TopCat.Sheaf.hom_ext E.presheaf (⟨N.presheaf,N.isSheaf⟩ : TopCat.Sheaf Ab X)
      (Quotient.index_basis he hf)
    intro A
    ext v
    change _ = (universalForm F f hf).app A.src.val.val ((Quotient.sections q A.tgt.val.val) v)
    rw [universalForm_app]
    exact restrictForm_quotient_generator he hf q A v
  exact congrArg (fun (t : E.presheaf ⟶ N.presheaf) ↦ t.app (op W)) h

theorem restrictForm_comp_affineQuotient {Z : Scheme.{u}} (g : Z ⟶ total F f hf) :
    restrictForm he (g ≫ i)
      ((Category.assoc ..).trans (congrArg (g ≫ ·) (affineQuotient_over he hf q))) =
        q ≫ restrictForm hf g rfl := by
  rw [restrictForm_comp_test he i (affineQuotient_over he hf q) g,
    restrictForm_affineQuotient, onTest_comp_form]
  rfl

theorem restrictForm_quotient_over {Z : Scheme.{u}} {p : Z ⟶ X} (g : Z ⟶ total F f hf)
    (hg : g ≫ projection F f hf = p) :
    restrictForm he (g ≫ i)
      ((Category.assoc ..).trans ((congrArg (g ≫ ·) (affineQuotient_over he hf q)).trans hg)) =
        q ≫ restrictForm hf g hg := by
  subst p
  exact restrictForm_comp_affineQuotient he hf q g

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.VectorTotalSpace.Universal
