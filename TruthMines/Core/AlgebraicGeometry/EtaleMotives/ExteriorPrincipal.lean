/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.IntegralExteriorFiber
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatPullPrincipal
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.GradedExteriorCycle
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowCodimension

/-! # Exterior product of a principal divisor with the fundamental cycle
Over any field, the product of the divisor of a rational function on an
integral scheme with the fundamental cycle of another integral scheme is
the full sum of the pulled-back principal divisors on the components of
the scheme product, with their genuine local lengths. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
variable (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f] [LocallyOfFiniteType g]
variable [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
    [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)]

omit [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y] [_root_.AlgebraicGeometry.IsNoetherian (pullback f g)] in
/-- The product of two integral schemes locally of finite type over a field
has pure dimension, even when it is reducible or generically nonreduced. -/
theorem pureFieldDimension_product_integral :
    PureFieldDimension (pullback.fst f g ≫ f) (genericFieldDimension f + genericFieldDimension g) := by
  intro η
  change ((pointTranscendenceDegree _ η.val).toNat : ℤ) = _
  rw [product_component_pointTranscendenceDegree f g η.val η.property,
    Cardinal.toNat_add (pointTranscendenceDegree_lt_aleph0 _ _) (pointTranscendenceDegree_lt_aleph0 _ _)]

private theorem fundamental_mem_top :
    fundamentalCycle Y ∈ degreeCycles (.ofField g) (genericFieldDimension g : ℤ) := by
  intro y hy
  have he : y = genericPoint Y := by
    by_contra hn
    exact hy ((fundamentalCycle_of_integral Y y).trans (ite_eq_right hn))
  subst y
  rfl

/-- All codimensions and all multiplicities, not only equality up to
rational equivalence. -/
theorem exterior_principal_fundamental_eq (q : X.functionField) (hq : q ≠ 0) :
    exteriorCycle f g (principalCycle q) (fundamentalCycle Y) =
      flatComponentDivisor (pullback.fst f g) q := by
  haveI : QuasiCompact g := (quasiCompact_iff_compactSpace g).mpr inferInstance
  let j := pullback.fst f g
  let d := genericFieldDimension f + genericFieldDimension g
  have hp := pureFieldDimension_product_integral f g
  have he := exteriorCycle_mem_degree f g ((genericFieldDimension f : ℤ)-1) (genericFieldDimension g : ℤ)
    ⟨principalCycle q,principal_mem_top_sub_one f q⟩ ⟨fundamentalCycle Y,fundamental_mem_top g⟩
  rw [← fiberPullCycle_eq_exterior_fundamental f g] at he ⊢
  apply fiberPullCycle_principal_of_degree j f hp q hq
  convert he using 2
  push_cast
  abel

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
