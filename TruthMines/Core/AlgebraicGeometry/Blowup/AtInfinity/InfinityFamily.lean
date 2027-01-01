/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity.DeformationOpen
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveHyperplaneLocalization
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.AffineSpaceLineTower

/-! # The extended deformation in the projective blowup at infinity

The second homogeneous coordinate divided by the first is the time
coordinate near infinity, so infinity is the zero of that affine chart.
The blowup here is of the entire relative projective line, not just of
its affine neighbourhood. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open TruthMines.Core.AlgebraicGeometry.EtaleMotives
open NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
namespace TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
universe u
variable {X : Scheme.{u}}

abbrev projectiveTime (X : Scheme.{u}) :=
  ProjectiveSpace.over (Option PUnit.{u+1}) Γ(X,⊤) X.toSpecΓ

def infinityCoordinateIndex :
    ProjectiveSpace.affineIndices PUnit.{u+1} ≃ PUnit.{u+1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨some PUnit.unit,by simp⟩
  left_inv x := by
    apply Subtype.ext
    obtain ⟨i,hi⟩ := x
    cases i with
    | none => exact (hi rfl).elim
    | some j => cases j; rfl
  right_inv i := by cases i; rfl

/-- The affine open around the marked section of the genuine projective line. -/
def infinityChart (X : Scheme.{u}) : 𝔸(PUnit.{u+1}; X) ⟶ projectiveTime X :=
  (affineReindexIso X _ infinityCoordinateIndex).hom ≫
    ProjectiveSpace.overAffinePiece PUnit.{u+1} Γ(X,⊤) X.toSpecΓ

instance : IsOpenImmersion (infinityChart X) := by unfold infinityChart; infer_instance

theorem infinityChart_over :
    infinityChart X ≫ ProjectiveSpace.overProjection _ _ X.toSpecΓ = 𝔸(PUnit.{u+1}; X) ↘ X := by
  rw [infinityChart,Category.assoc,ProjectiveSpace.overAffinePiece_projection]
  exact AffineSpace.reindex_over ..

/-- The homogeneous point [1:0] over the entire base. -/
def infinitySection (X : Scheme.{u}) : X ⟶ projectiveTime X := axisZero X ≫ infinityChart X

@[reassoc (attr := simp)]
theorem infinitySection_over :
    infinitySection X ≫ ProjectiveSpace.overProjection _ _ X.toSpecΓ = 𝟙 X := by
  rw [infinitySection,Category.assoc,infinityChart_over,axisZero_over]

instance : IsClosedImmersion (infinitySection X) := by
  let q := ProjectiveSpace.overProjection (Option PUnit.{u+1}) Γ(X,⊤) X.toSpecΓ
  have : IsClosedImmersion (infinitySection X ≫ q) := by rw [show _ = _ from infinitySection_over]; infer_instance
  exact IsClosedImmersion.of_comp (infinitySection X) q

variable (I : X.IdealSheafData)

/-- The projective zero-time centre restricts to the actual affine centre. -/
theorem infinityCenter_chart :
    (I.map (infinitySection X)).comap (infinityChart X) = I.map (axisZero X) := by
  let g := I.subschemeι ≫ axisZero X
  let f := I.subschemeι ≫ infinitySection X
  have sq : IsPullback g (𝟙 _) (infinityChart X) f := by
    apply IsPullback.of_vert_isIso_mono
    exact ⟨by simp [g,f,infinitySection,Category.assoc]⟩
  exact ker_comap_open_square _ _ _ _ sq

/-- The blowup of the projective line over X at the entire marked centre. -/
abbrev infinityBlowup := scheme (I.map (infinitySection X))

/-- The affine zero-time blowup is an actual open subscheme of the proper-line construction. -/
def affineBlowupInInfinity : scheme (I.map (axisZero X)) ⟶ infinityBlowup I :=
  (eqToIso (congrArg scheme (infinityCenter_chart I).symm)).hom ≫
    baseChangeMap (I.map (infinitySection X)) (infinityChart X)

instance : IsOpenImmersion (affineBlowupInInfinity I) := by
  have : IsOpenImmersion (baseChangeMap (I.map (infinitySection X)) (infinityChart X)) :=
    MorphismProperty.of_isPullback (P := @IsOpenImmersion)
      (flat_base_change (I.map (infinitySection X)) (infinityChart X)).flip inferInstance
  unfold affineBlowupInInfinity
  infer_instance

/-- The extended Rees deformation with all its scheme structure is an open
subscheme of the projective blowup at infinity (Stacks, Section 42.53). -/
def extendedDeformationInInfinity : globalDeformation I ⟶ infinityBlowup I :=
  toZeroTimeBlowup I ≫ affineBlowupInInfinity I

instance : IsOpenImmersion (extendedDeformationInInfinity I) := by
  unfold extendedDeformationInInfinity
  infer_instance

end TruthMines.Core.AlgebraicGeometry.Blowup.AtInfinity
end
