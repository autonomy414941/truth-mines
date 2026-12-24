/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.PointClosureCycle

/-! # Exterior products on actual scheme cycles

For integral closed subschemes the coefficient at a generic point of their
scheme-theoretic fibre product is the length of its local ring. The product
need not be reduced or irreducible over a non-algebraically-closed field.
We first define the operation on the native integer cycles, prior to descending
it modulo rational equivalence.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Set
open scoped Classical
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- Product of the two given closed inclusions over the same base. -/
def subschemeProductInclusion (W : IntegralSubscheme X) (Z : IntegralSubscheme Y) :
    pullback (W.inclusion ≫ f) (Z.inclusion ≫ g) ⟶ pullback f g :=
  pullback.map _ _ _ _ W.inclusion Z.inclusion (𝟙 _) (Category.comp_id _) (Category.comp_id _)

set_option backward.isDefEq.respectTransparency.types false in
instance (W : IntegralSubscheme X) (Z : IntegralSubscheme Y) :
    IsClosedImmersion (subschemeProductInclusion f g W Z) :=
  MorphismProperty.pullbackMap (P := (@IsClosedImmersion : MorphismProperty Scheme.{u})) W.isClosed Z.isClosed rfl rfl

theorem productSubschemeNoetherian [AlgebraicGeometry.IsNoetherian (pullback f g)]
    (W : IntegralSubscheme X) (Z : IntegralSubscheme Y) :
    AlgebraicGeometry.IsNoetherian (pullback (W.inclusion ≫ f) (Z.inclusion ≫ g)) :=
  noetherian_of_immersion (subschemeProductInclusion f g W Z)

/-- The full fundamental cycle of the scheme product, pushed into the ambient product. -/
def integralExteriorCycle [AlgebraicGeometry.IsNoetherian (pullback f g)]
    (W : IntegralSubscheme X) (Z : IntegralSubscheme Y) : AlgebraicCycle (pullback f g) ℤ := by
  let i := subschemeProductInclusion f g W Z
  let := productSubschemeNoetherian f g W Z
  exact cycleExtend (X := pullback (W.inclusion ≫ f) (Z.inclusion ≫ g)) (Y := pullback f g)
    ⟨i,i.isClosedEmbedding.injective⟩ (fundamentalCycle _)

/-- The cycle of the exterior product has precisely the geometric components of the
closed fibre product as support. On each one the multiplicity is its generic length. -/
theorem integralExteriorCycle_coefficient [AlgebraicGeometry.IsNoetherian (pullback f g)]
    (W : IntegralSubscheme X) (Z : IntegralSubscheme Y)
    (z : (pullback (W.inclusion ≫ f) (Z.inclusion ≫ g) : Scheme.{u})) :
    integralExteriorCycle f g W Z ((subschemeProductInclusion f g W Z) z) =
      if z ∈ genericPoints (pullback (W.inclusion ≫ f) (Z.inclusion ≫ g) : Scheme.{u})
      then (genericMultiplicity _ z : ℤ) else 0 := by
  let i := subschemeProductInclusion f g W Z
  let := productSubschemeNoetherian f g W Z
  exact (cycleExtend_apply_image (X := pullback (W.inclusion ≫ f) (Z.inclusion ≫ g))
    (Y := pullback f g) ⟨i,i.isClosedEmbedding.injective⟩ (fundamentalCycle _) z).trans
    (fundamentalCycle_apply _ _)

theorem integralExteriorCycle_outside [AlgebraicGeometry.IsNoetherian (pullback f g)]
    (W : IntegralSubscheme X) (Z : IntegralSubscheme Y) (p : (pullback f g : Scheme.{u}))
    (h : p ∉ Set.range (subschemeProductInclusion f g W Z)) : integralExteriorCycle f g W Z p = 0 := by
  let i := subschemeProductInclusion f g W Z
  let := productSubschemeNoetherian f g W Z
  exact cycleExtend_apply_outside (X := pullback (W.inclusion ≫ f) (Z.inclusion ≫ g))
    (Y := pullback f g) ⟨i,i.isClosedEmbedding.injective⟩ (fundamentalCycle _) h

variable [CompactSpace X] [CompactSpace Y] [AlgebraicGeometry.IsNoetherian (pullback f g)]

/-- Linear extension from the integer point basis of a genuine algebraic cycle. -/
def extendPointCycles {T : Scheme.{u}} [CompactSpace T] {A : Type*} [AddCommGroup A]
    (v : T → A) : AlgebraicCycle T ℤ →+ A :=
  (Finsupp.liftAddHom (fun t ↦ zmultiplesHom A (v t))).comp (cycleFiniteEquiv T).toAddMonoidHom

/-- The exterior product of integral algebraic cycles, over an arbitrary common
base with Noetherian product. Over a field this is the usual product on cycles. -/
def exteriorCycle : AlgebraicCycle X ℤ →+ AlgebraicCycle Y ℤ →+ AlgebraicCycle (pullback f g) ℤ :=
  extendPointCycles fun x ↦ extendPointCycles fun y ↦
    integralExteriorCycle f g (pointClosure X x) (pointClosure Y y)

theorem exteriorCycle_point_pair (x : X) (y : Y) (a b : ℤ) :
    exteriorCycle f g ((cycleFiniteEquiv X).symm (Finsupp.single x a))
      ((cycleFiniteEquiv Y).symm (Finsupp.single y b)) =
        (a*b) • integralExteriorCycle f g (pointClosure X x) (pointClosure Y y) := by
  simp [exteriorCycle,extendPointCycles,← mul_smul]

end TruthMines.Core.Geometry.EtaleMotives
