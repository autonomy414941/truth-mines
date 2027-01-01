/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.GlobalTime
public import Mathlib.AlgebraicGeometry.AffineSpace

/-! # The intrinsic deformation coordinate in relative affine one-space -/

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped _root_.AlgebraicGeometry
@[expose] public noncomputable section
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The globally defined time section; its definition requires no ground field or base morphism. -/
def timeSection : Γ(globalDeformation I,⊤) :=
  (globalTime X.toSpecΓ I).appTop ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial Γ(X,⊤)))).inv Polynomial.X)

/-- On each affine chart the coordinate is exactly the inverse Laurent monomial, not its reciprocal. -/
theorem timeSection_chart (U : X.affineOpens) :
    (Scheme.ΓSpecIso (CommRingCat.of (extendedRees (I.ideal U)))).hom
      (((gluing I).cover.f U).appTop (timeSection I)) = parameter (I.ideal U) := by
  let R := Γ(X,⊤)
  let _ := (scalarRestriction X.toSpecΓ U).toAlgebra
  let f := baseParameter R (I.ideal U)
  have h : ((gluing I).cover.f U ≫ globalTime X.toSpecΓ I).appTop =
      (Spec.map (CommRingCat.ofHom f)).appTop := congrArg Scheme.Hom.appTop (chart_globalTime X.toSpecΓ I U)
  have eq : (Scheme.ΓSpecIso _).inv ≫ ((gluing I).cover.f U ≫ globalTime X.toSpecΓ I).appTop ≫
      (Scheme.ΓSpecIso _).hom = CommRingCat.ofHom f := by rw [h]; simp
  exact (congrArg (fun m ↦ m.hom (Polynomial.X : Polynomial R)) eq).trans (baseParameter_X R (I.ideal U))

/-- The relative time morphism used by the affine-bundle Chow constructions. -/
def relativeTime : globalDeformation I ⟶ 𝔸(PUnit.{u+1};X) :=
  AffineSpace.homOfVector (globalToOriginal I) (fun _ ↦ timeSection I)

@[reassoc (attr := simp)] theorem relativeTime_over :
    relativeTime I ≫ 𝔸(PUnit.{u+1};X) ↘ X = globalToOriginal I :=
  AffineSpace.homOfVector_over _ _

@[simp] theorem relativeTime_coord :
    (relativeTime I).appTop (AffineSpace.coord X (PUnit.unit : PUnit.{u+1})) = timeSection I :=
  AffineSpace.homOfVector_appTop_coord _ _ _

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation
