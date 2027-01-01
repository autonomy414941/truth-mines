/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowCodimension
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProductFiberMultiplicity

/-! # Dimension of a cycle on a geometric inverse image

For a morphism of schemes over a field the absolute dimension of a point is
the dimension of its image plus its dimension on the actual scheme fibre.
The latter is measured over the point residue field, not over the ground field.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Algebra Cardinal
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {k l : Type u} [Field k] [Field l] {X Y : Scheme.{u}}

private theorem pointScalar_restrictBase (φ : CommRingCat.of k ⟶ .of l)
    (h : X ⟶ Spec (.of l)) (x : X) :
    φ ≫ pointScalar h x = pointScalar (h ≫ Spec.map φ) x := by
  apply Spec.map_inj.mp
  simp [Spec.map_comp]

/-- Transcendence-degree tower on a scheme regarded over a smaller field. -/
theorem pointTranscendenceDegree_restrictBase (φ : CommRingCat.of k ⟶ .of l)
    (h : X ⟶ Spec (.of l)) (x : X) :
    let :=  φ.hom.toAlgebra
    pointTranscendenceDegree (h ≫ Spec.map φ) x =
      trdeg k l + pointTranscendenceDegree h x := by
  let :=  φ.hom.toAlgebra
  let :=  (pointScalar h x).hom.toAlgebra
  let :=  (pointScalar (h ≫ Spec.map φ) x).hom.toAlgebra
  let : IsScalarTower k l (X.residueField x) := IsScalarTower.of_algebraMap_eq' <| by
    exact congrArg CommRingCat.Hom.hom (pointScalar_restrictBase φ h x).symm
  exact (trdeg_add_eq k l (A := X.residueField x)).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- Point dimension on a scheme-theoretic fibre over an arbitrary field
point, with its actual residue field extension. -/
theorem pointTranscendenceDegree_fiber (j : X ⟶ Y) (f : Y ⟶ Spec (.of k))
    (y : Y) (w : j.fiber y) :
    pointTranscendenceDegree (j ≫ f) (j.fiberι y w) =
      pointTranscendenceDegree f y +
        pointTranscendenceDegree (j.fiberToSpecResidueField y) w := by
  let : IsIso ((j.fiberι y).residueFieldMap w) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (residueFieldMap_bijective _ _)
  rw [pointTranscendenceDegree_of_residueIso (j.fiberι y) (j ≫ f) w]
  have he : j.fiberι y ≫ j ≫ f =
      j.fiberToSpecResidueField y ≫ Spec.map (pointScalar f y) := by
    rw [specMap_pointScalar, ← Category.assoc, ← Category.assoc, j.fiber_fac]
  rw [he]
  exact pointTranscendenceDegree_restrictBase (pointScalar f y)
    (j.fiberToSpecResidueField y) w

instance fiber_locallyOfFiniteType (j : X ⟶ Y) [LocallyOfFiniteType j] (y : Y) :
    LocallyOfFiniteType (j.fiberToSpecResidueField y) := by
  change LocallyOfFiniteType (pullback.snd j (Y.fromSpecResidueField y))
  infer_instance

/-- Pure relative dimension, tested on the genuine scheme-theoretic fibres
with their own residue ground fields. -/
def FibersOfPureDimension (j : X ⟶ Y) [LocallyOfFiniteType j] (r : ℕ) : Prop :=
  ∀ y : Y, @PureFieldDimension (Y.residueField y) _ (j.fiber y) (j.fiberToSpecResidueField y)
    (fiber_locallyOfFiniteType j y) r

/-- Absolute point degree splits into the base degree and the relative
degree of the same point on the true scheme fibre. -/
theorem fieldDimension_fiber (j : X ⟶ Y) [LocallyOfFiniteType j]
    (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f] (y : Y) (w : j.fiber y) :
    (CycleDimensionFunction.ofField (j ≫ f)).dim (j.fiberι y w) =
      (CycleDimensionFunction.ofField f).dim y +
      (@CycleDimensionFunction.ofField (Y.residueField y) _ (j.fiber y)
        (j.fiberToSpecResidueField y) (fiber_locallyOfFiniteType j y)).dim w := by
  let A := pointTranscendenceDegree f y
  let B := @pointTranscendenceDegree (Y.residueField y) _ (j.fiber y)
    (j.fiberToSpecResidueField y) w
  have hA : A < ℵ₀ := pointTranscendenceDegree_lt_aleph0 f y
  have hB : B < ℵ₀ := @pointTranscendenceDegree_lt_aleph0 (Y.residueField y) _
    (j.fiber y) (j.fiberToSpecResidueField y) (fiber_locallyOfFiniteType j y) w
  have he : pointTranscendenceDegree (j ≫ f) (j.fiberι y w) = A + B :=
    pointTranscendenceDegree_fiber j f y w
  exact (congrArg (fun c : Cardinal ↦ (c.toNat : ℤ)) he).trans (by
    change ((A + B).toNat : ℤ) = (A.toNat : ℤ) + (B.toNat : ℤ)
    rw [Cardinal.toNat_add hA hB,Nat.cast_add])

/-- The absolute degree of a generic fibre component, valid at every
base point without a flatness or dominance assumption. -/
theorem fieldDimension_at_fiber_component (j : X ⟶ Y) [LocallyOfFiniteType j]
    (f : Y ⟶ Spec (.of k)) [LocallyOfFiniteType f]
    {r : ℕ} (h : FibersOfPureDimension j r) (y : Y)
    (w : genericPoints (j.fiber y)) :
    (CycleDimensionFunction.ofField (j ≫ f)).dim (j.fiberι y w.val) =
      (CycleDimensionFunction.ofField f).dim y + r := by
  exact (fieldDimension_fiber j f y w.val).trans (congrArg (_ + ·) (h y w))

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
