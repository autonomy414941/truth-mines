/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.ExceptionalCompletionCover

/-! # Intrinsic preimages of affine base opens in the exceptional completion

The completion chart over an affine open of the ambient scheme is the
full inverse image along the canonical map through the original centre.
Thus the chart atlas refines arbitrary intersections even on a
nonseparated base. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Polynomial
open TruthMines.Core.Geometry.EtaleMotives NormalDeformation ChowPush.ProjectiveLine
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.Blowup.TimeChart
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)
local notation "J" => I.map (infinitySection X)

private theorem infinityBaseChart_over_X (U : X.affineOpens) :
    infinityBaseChart U ≫ ProjectiveSpace.overProjection _ _ X.toSpecΓ =
      Spec.map (CommRingCat.ofHom (C : Γ(X,U.val) →+* Polynomial Γ(X,U.val))) ≫ U.property.fromSpec := by
  rw [infinityBaseChart,Category.assoc,infinityChart_over,ambientTimeChart,Category.assoc,
    AffineSpace.map_over,←Category.assoc,nativeAffineIso_inv_over]

private theorem point_over {A B C D : Scheme.{u}} {f : A ⟶ B} {g : B ⟶ D} {h : A ⟶ C}
    {j : C ⟶ D} (e : f ≫ g = h ≫ j) (x : A) : g (f x) = j (h x) :=
  (Scheme.Hom.comp_apply f g x).symm.trans
    ((congrArg (fun m : A ⟶ D ↦ m x) e).trans (Scheme.Hom.comp_apply h j x))

private theorem section_in_base_chart (U : X.affineOpens) (x : X) :
    infinitySection X x ∈ Set.range (infinityBaseChart U) ↔ x ∈ U.val := by
  constructor
  · rintro ⟨y,ey⟩
    let v := Spec.map (CommRingCat.ofHom (C : Γ(X,U.val) →+* Polynomial Γ(X,U.val))) y
    have hv : U.property.fromSpec v ∈ U.val := (U.property.isoSpec.inv v).property
    have hx : U.property.fromSpec v = x :=
      (point_over (infinityBaseChart_over_X U) y).symm.trans
        ((congrArg (ProjectiveSpace.overProjection _ _ X.toSpecΓ) ey).trans
          ((Scheme.Hom.comp_apply (infinitySection X) _ x).symm.trans
            (congrArg (fun m : X ⟶ X ↦ m x) (infinitySection_over (X := X)))))
    exact hx ▸ hv
  · intro hx
    let z := U.property.isoSpec.hom ⟨x,hx⟩
    have hz : U.property.fromSpec z = x := by
      have h := congrArg (fun m : U.val.toScheme ⟶ U.val.toScheme ↦ m ⟨x,hx⟩) U.property.isoSpec.hom_inv_id
      exact congrArg U.val.ι h
    refine ⟨Spec.map (CommRingCat.ofHom (evalRingHom (0:Γ(X,U.val)))) z,?_⟩
    exact (point_over (zero_in_infinityBaseChart U) z).trans (congrArg (infinitySection X) hz)

abbrev exceptionalBaseMap : exceptional J ⟶ X := exceptionalToOldCenter I ≫ I.subschemeι

theorem completionChart_range (U : X.affineOpens) :
    Set.range (completedConeChart I U) = exceptionalBaseMap I ⁻¹' (U.val : Set X) := by
  ext e
  rw [range_of_pullback_square (completedConeChart_square I U).flip,
    range_of_pullback_square (infinityReesChart_square I U)]
  change projection J (divisorInBlowup J e) ∈ Set.range (infinityBaseChart U) ↔ exceptionalBaseMap I e ∈ U.val
  have h : projection J (divisorInBlowup J e) = infinitySection X (exceptionalBaseMap I e) :=
    point_over (f := divisorInBlowup J) (g := projection J) (h := exceptionalBaseMap I) (j := infinitySection X)
      ((exceptionalToOldCenter_over I).trans (Category.assoc ..).symm) e
  rw [h,section_in_base_chart]

abbrev completionAmbientCover : (exceptional J).OpenCover := X.directedAffineCover.pullback₁ (exceptionalBaseMap I)

def completionChartAsPreimage (U : X.affineOpens) :
    completedConeProj (I.ideal U) ≅ (completionAmbientCover I).X U :=
  IsOpenImmersion.isoOfRangeEq (completedConeChart I U) ((completionAmbientCover I).f U) (by
    rw [completionChart_range]
    change _ = Set.range (pullback.fst (exceptionalBaseMap I) U.val.ι)
    rw [Scheme.Pullback.range_fst,Scheme.Opens.range_ι])

@[reassoc] theorem completionChartAsPreimage_hom_fac (U : X.affineOpens) :
    (completionChartAsPreimage I U).hom ≫ (completionAmbientCover I).f U = completedConeChart I U :=
  IsOpenImmersion.isoOfRangeEq_hom_fac ..

end TruthMines.Core.AlgebraicGeometry.Blowup.TimeChart
end
