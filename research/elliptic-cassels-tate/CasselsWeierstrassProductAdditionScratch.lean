import CasselsWeierstrassProductInvolutionScratch
import CasselsWeierstrassAnyTranslationScratch

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassProductAdditionScratch

open WeierstrassCurve Affine
open CasselsWeierstrassGenericPointScratch CasselsWeierstrassProductFieldScratch
open CasselsWeierstrassProductInvolutionScratch CasselsWeierstrassAnyTranslationScratch
open CasselsWeierstrassRationalAngularScratch
open scoped Classical WeierstrassCurve.Affine

attribute [local instance] baseProductAlg baseProductTower
attribute [local instance] functionBaseSMul firstBaseSMul secondBaseSMul

variable {F : Type} [Field F] (W : WeierstrassCurve.Affine F) [W.IsElliptic]
local notation "L" => Affine.FunctionField W
local notation "M" => Affine.FunctionField (W.baseChange (Affine.FunctionField W))

local instance : IsScalarTower F F M := IsScalarTower.of_algebraMap_eq (fun _ => by rw [Algebra.algebraMap_self]; rfl)

local instance : (W.baseChange L).IsElliptic :=
  inferInstanceAs (W.map (algebraMap F L)).IsElliptic
local instance : (W.baseChange M).IsElliptic :=
  inferInstanceAs (W.map (algebraMap F M)).IsElliptic

private def addTranslation : M →ₐ[F] M :=
  (translationHom (W.baseChange L) (genericPoint W)).restrictScalars F

/-- Pullback through addition of the two tautological points, in the
actual function field of the product. -/
def productAddPullback : L →ₐ[F] M :=
  (addTranslation W).comp (firstFactor W)

private theorem some_coords {X : Type} [Field X] {V : WeierstrassCurve.Affine X}
    {x y x' y' : X} (hx : x = x') (hy : y = y')
    (p : V.Nonsingular x y) (q : V.Nonsingular x' y') :
    Point.some x y p = Point.some x' y' q := by
  cases hx
  cases hy
  rfl

private theorem firstGenericPoint :
    Point.map (W' := W) (firstFactor W) (genericPoint W) =
      (genericPoint (W.baseChange L) : (W.baseChange M).Point) := by
  change Point.some (firstFactor W (genericX W)) (firstFactor W (genericY W)) _ =
    Point.some (genericX (W.baseChange L)) (genericY (W.baseChange L)) _
  exact some_coords (firstFactor_X W) (firstFactor_Y W) _ _

private theorem secondGenericPoint :
    Point.map (W' := W) (secondFactor W) (genericPoint W) =
      (Point.baseChange (W' := W.baseChange L) L M (genericPoint W) :
        (W.baseChange M).Point) := by
  change Point.some (secondFactor W (genericX W)) (secondFactor W (genericY W)) _ =
    Point.some (algebraMap L M (genericX W)) (algebraMap L M (genericY W)) _
  exact some_coords (secondFactor_X W) (secondFactor_Y W) _ _

theorem productAdd_on_generic :
    Point.map (W' := W) (productAddPullback W) (genericPoint W) =
      Point.map (W' := W) (firstFactor W) (genericPoint W) +
        Point.map (W' := W) (secondFactor W) (genericPoint W) := by
  rw [productAddPullback, ← Point.map_map, firstGenericPoint W, secondGenericPoint W]
  change Point.map (W' := W.baseChange L)
    (translationHom (W.baseChange L) (genericPoint W)) (genericPoint (W.baseChange L)) =
    genericPoint (W.baseChange L) + Point.baseChange (W' := W.baseChange L) L M (genericPoint W)
  exact translationHom_on_generic (W.baseChange L) (genericPoint W)

/-- The addition pullback is symmetric under the actual exchange
automorphism of the two-variable function field. -/
theorem productSwap_addPullback :
    (productSwapHom W).comp (productAddPullback W) = productAddPullback W := by
  let S := productSwapHom W
  let A := productAddPullback W
  let P := genericPoint W
  have hs₀ : S.comp (firstFactor W) = secondFactor W :=
    AlgHom.ext (productSwap_first W)
  have hs₁ : S.comp (secondFactor W) = firstFactor W :=
    AlgHom.ext (productSwap_second W)
  have h : Point.map (W' := W) (S.comp A) P = Point.map (W' := W) A P := by
    rw [← Point.map_map]
    change Point.map (W' := W) S (Point.map (W' := W) A P) = _
    rw [productAdd_on_generic W,map_add,Point.map_map,Point.map_map,hs₀,hs₁,add_comm]
  change Point.some ((S.comp A) (genericX W)) ((S.comp A) (genericY W)) _ =
    Point.some (A (genericX W)) (A (genericY W)) _ at h
  exact rationalHom_ext W (Point.some.inj h).1 (Point.some.inj h).2

#print axioms productAdd_on_generic
#print axioms productSwap_addPullback

end CasselsWeierstrassProductAdditionScratch
