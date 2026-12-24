/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.IntegralExteriorFiber
public import TruthMines.Core.Geometry.EtaleMotives.FlatComponentDivisor
public import TruthMines.Core.Geometry.EtaleMotives.GradedExteriorCycle
public import TruthMines.Core.Geometry.EtaleMotives.ChowCodimension

/-! # Exterior product of a principal divisor with the fundamental cycle
Over any field, the product of the divisor of a rational function on an
integral scheme with the fundamental cycle of another integral scheme is
the full sum of the pulled-back principal divisors on the components of
the scheme product, with their genuine local lengths. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open scoped Classical
namespace TruthMines.Core.Geometry.EtaleMotives
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
variable (f : X ⟶ Spec (.of K)) (g : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f] [LocallyOfFiniteType g]
variable [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
    [AlgebraicGeometry.IsNoetherian (pullback f g)]

/-- The dimension of an integral scheme, measured by the transcendence degree of its generic residue field. -/
abbrev genericFieldDimension {T : Scheme.{u}} [IsIntegral T] (t : T ⟶ Spec (.of K)) :=
  (pointTranscendenceDegree t (genericPoint T)).toNat

omit [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.IsNoetherian (pullback f g)] in
/-- The product of two integral schemes locally of finite type over a field
has pure dimension, even when it is reducible or generically nonreduced. -/
theorem pureFieldDimension_product_integral :
    PureFieldDimension (pullback.fst f g ≫ f) (genericFieldDimension f + genericFieldDimension g) := by
  intro η
  change ((pointTranscendenceDegree _ η.val).toNat : ℤ) = _
  rw [product_component_pointTranscendenceDegree f g η.val η.property,
    Cardinal.toNat_add (pointTranscendenceDegree_lt_aleph0 _ _) (pointTranscendenceDegree_lt_aleph0 _ _)]

/-- The principal cycle of a rational function on an integral scheme lies
in degree one below its actual generic dimension. -/
theorem principal_mem_top_sub_one (q : X.functionField) :
    principalCycle q ∈ degreeCycles (.ofField f) ((genericFieldDimension f : ℤ)-1) := by
  intro x hx
  have h := dimension_order_support (.ofField f) q (show X.ord q x ≠ 0 from hx)
  change (genericFieldDimension f : ℤ) = _ + 1 at h
  exact eq_sub_of_add_eq h.symm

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
  let j := pullback.fst f g
  let h := j ≫ f
  let d := genericFieldDimension f + genericFieldDimension g
  have hp : PureFieldDimension h d := pureFieldDimension_product_integral f g
  have hd (η : genericPoints (pullback f g : Scheme.{u})) :
      (CycleDimensionFunction.ofField h).dim η.val = (d : ℤ)-1+1 := by rw [sub_add_cancel]; exact hp η
  obtain ⟨s,hs,hsr⟩ := flatComponentDivisor_is_relation j (.ofField h) ((d:ℤ)-1) hd q hq
  have he := exteriorCycle_mem_degree f g ((genericFieldDimension f : ℤ)-1) (genericFieldDimension g : ℤ)
    ⟨principalCycle q,principal_mem_top_sub_one f q⟩ ⟨fundamentalCycle Y,fundamental_mem_top g⟩
  have he' : exteriorCycle f g (principalCycle q) (fundamentalCycle Y) ∈ degreeCycles (.ofField h) ((d : ℤ) - 1) := by
    convert he using 2
    dsimp only [d]
    omega
  have hc := (mem_degreeCycles_iff_codimension h hp 1 _).mp he'
  have hc' := (mem_degreeCycles_iff_codimension h hp 1 _).mp s.property
  ext z
  by_cases hz : coheight z = 1
  · rw [exteriorCycle_fundamental_apply]
    by_cases hx : coheight (j z) = 1
    · rw [vertical_integralExteriorCycle_eq_fiberLength f g (pointClosure X (j z)) z
          (pointClosure_generic (j z)).symm hz hx, flatComponentDivisor_at_vertical j q hq z hz hx]
      rfl
    · have hi := image_coheight_le_of_flat j z
      rw [hz] at hi
      have h0 := Order.lt_one_iff.mp (lt_of_le_of_ne hi hx)
      have hm := (mem_genericPoints_iff_coheight_zero (j z)).mpr h0
      rw [genericPoints_eq_singleton] at hm
      have hj : j z = genericPoint X := hm
      rw [flatComponentDivisor_at_horizontal j q hq z hj, principalCycle_apply,
        X.ord_eq_zero_of_coheight_neq_one hx,zero_mul]
  · have ha : exteriorCycle f g (principalCycle q) (fundamentalCycle Y) z = 0 :=
      Classical.byContradiction (fun hn ↦ hz (hc z hn))
    have hb : s.val z = 0 := Classical.byContradiction (fun hn ↦ hz (hc' z hn))
    rw [ha,← hs,hb]

end TruthMines.Core.Geometry.EtaleMotives
