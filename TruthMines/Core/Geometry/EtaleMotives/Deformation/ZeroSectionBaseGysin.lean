/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.Deformation.ZeroSectionFundamental

/-! # Transport of the refined zero-section class to the true base
The scheme-theoretic inverse image in a zero-section square is identified with
the base by the restriction of the original projection. No choice of coordinates
or orientation enters this identification. -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ZeroSection
open Projectivization VectorTotalSpace ChowPush
@[expose] public noncomputable section
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] NormalDeformation.centerNoetherian NormalDeformation.bundleNoetherian
variable {k : Type u} [Field k] {S T : Scheme.{u}}

/-- A scheme isomorphism preserves the fundamental class, nonreduced
multiplicities included. -/
theorem iso_push_fundamental [AlgebraicGeometry.IsNoetherian S] [AlgebraicGeometry.IsNoetherian T]
    (f : S ⟶ T) [IsIso f] (s : T ⟶ Spec (.of k)) [LocallyOfFiniteType s]
    (v : S ⟶ Spec (.of k)) [LocallyOfFiniteType v] (eq : f ≫ s = v) (p : ℤ)
    (hs : fundamentalCycle T ∈ degreeCycles (.ofField s) p)
    (ht : fundamentalCycle S ∈ degreeCycles (.ofField v) p) :
    properChowPushOver f s v eq p (QuotientAddGroup.mk (⟨fundamentalCycle S,ht⟩ : degreeCycles (.ofField v) p)) =
      QuotientAddGroup.mk (⟨fundamentalCycle T,hs⟩ : degreeCycles (.ofField s) p) := by
  subst v
  let b : degreeCycles (.ofField s) p := ⟨fundamentalCycle T,hs⟩
  have e : fieldFlatChowPull f s _ rfl (pureDimension_openOverField f s) p p (by simp)
      (QuotientAddGroup.mk b) = QuotientAddGroup.mk (⟨fundamentalCycle S,ht⟩ :
        degreeCycles (.ofField (f ≫ s)) p) := by
    apply congrArg (QuotientAddGroup.mk' _)
    apply Subtype.ext
    exact fiberPullCycle_fundamental f
  rw [← e]
  exact ProjectiveSpace.push_pull_of_iso f s p _

variable {B W : Scheme.{u}} (E : B.Modules) (r : ℕ) (h : HasLocalFrames E r)
variable (F : W.Modules) (hF : HasLocalFrames F r)
variable (t : (total F r hF) ⟶ total E r h)
variable (hw : (Scheme.IdealSheafData.comap ((Scheme.Hom.ker (affineZero E r h))) t) = ((affineZero F r hF)).ker)

include hw in
theorem centerProjection_isIso : IsIso ((Scheme.IdealSheafData.subschemeι ((Scheme.IdealSheafData.comap ((Scheme.Hom.ker (affineZero E r h))) t)) ≫ ((VectorTotalSpace.projection F r hF)))) := by
  have invEq : ((Scheme.IdealSheafData.subschemeι ((Scheme.IdealSheafData.comap ((Scheme.Hom.ker (affineZero E r h))) t)) ≫ ((VectorTotalSpace.projection F r hF)))) = ((centerIso ((affineZero F r hF)) ((Scheme.IdealSheafData.comap ((Scheme.Hom.ker (affineZero E r h))) t)) hw)).inv := by
    apply (cancel_epi ((centerIso ((affineZero F r hF)) ((Scheme.IdealSheafData.comap ((Scheme.Hom.ker (affineZero E r h))) t)) hw)).hom).mp
    simp only [centerIso_over_assoc,affineZero_over,Iso.hom_inv_id]
  rw [invEq]; infer_instance

variable [AlgebraicGeometry.IsNoetherian W]
variable (s : W ⟶ Spec (.of k)) [LocallyOfFiniteType s] [QuasiCompact s] [IsSeparated s]

/-- Refined Gysin with its target expressed on the base of the actual test
bundle, via the inverse of the geometric zero-section identification. -/
def toBaseGysin (p : ℤ) :
    ChowGroup (.ofField (((VectorTotalSpace.projection F r hF)) ≫ s)) (p+r) →+ ChowGroup (.ofField s) p := by
  have := centerProjection_isIso E r h F hF t hw
  exact (properChowPushOver ((Scheme.IdealSheafData.subschemeι ((Scheme.IdealSheafData.comap ((Scheme.Hom.ker (affineZero E r h))) t)) ≫ ((VectorTotalSpace.projection F r hF)))) s (((Scheme.IdealSheafData.comap ((Scheme.Hom.ker (affineZero E r h))) t)).subschemeι ≫ ((VectorTotalSpace.projection F r hF)) ≫ s) (Category.assoc ..) p).comp
    (refinedGysin t ((Scheme.Hom.ker (affineZero E r h))) r (affineZero_regularSequence E r h) (((VectorTotalSpace.projection F r hF)) ≫ s) p)

/-- On the total space of an integral base, the normalized geometric Gysin
sends the fundamental class to the fundamental class. -/
theorem toBaseGysin_fundamental [IsIntegral W] (p : ℤ)
    (hb : fundamentalCycle W ∈ degreeCycles (.ofField s) p)
    (hv : fundamentalCycle ((total F r hF)) ∈ degreeCycles (.ofField (((VectorTotalSpace.projection F r hF)) ≫ s)) (p+r)) :
    toBaseGysin E r h F hF t hw s p (QuotientAddGroup.mk (⟨fundamentalCycle ((total F r hF)),hv⟩ :
      degreeCycles (.ofField (((VectorTotalSpace.projection F r hF)) ≫ s)) (p+r))) =
        QuotientAddGroup.mk (⟨fundamentalCycle W,hb⟩ : degreeCycles (.ofField s) p) := by
  have := centerProjection_isIso E r h F hF t hw
  obtain ⟨hc,hc'⟩ := gysin_total_fundamental E r h F hF t hw (((VectorTotalSpace.projection F r hF)) ≫ s) p hv
  simp only [toBaseGysin, AddMonoidHom.comp_apply, hc']
  exact iso_push_fundamental ((Scheme.IdealSheafData.subschemeι ((Scheme.IdealSheafData.comap ((Scheme.Hom.ker (affineZero E r h))) t)) ≫ ((VectorTotalSpace.projection F r hF)))) s _ (Category.assoc ..) p hb hc
end
end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation.ZeroSection
