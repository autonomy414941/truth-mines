/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProperChowPush
public import TruthMines.Core.Geometry.EtaleMotives.LineBundleChowFlatNaturality

/-! # The proper projection formula for Cartier divisors on integral schemes

The pullback is the actual pullback of local rational equations along a
dominant morphism. Neither the base nor the source need be normal.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace TruthMines.Core.Geometry.EtaleMotives.ChowPush
universe u
variable {k : Type u} [Field k] {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
set_option backward.isDefEq.respectTransparency false

/-- The generic coefficient calculated with residue fields equals the
rank of the induced map of function fields, without a separability condition. -/
theorem residueDegree_generic_eq_functionField (f : X ⟶ Y) [IsDominant f] :
    letI := (functionFieldMapOfGeneric f (map_generic_of_dominant f)).hom.toAlgebra
    Module.finrank Y.functionField X.functionField = f.residueDegree (genericPoint X) := by
  let x := genericPoint X
  let hf := map_generic_of_dominant f
  let e := Y.presheaf.stalkCongr (.of_eq hf.symm)
  let a : X.functionField ⟶ X.residueField x := X.residue x
  let c : Y.functionField ⟶ Y.residueField (f x) := e.hom ≫ Y.residue (f x)
  let r := f.residueFieldMap x
  let F := functionFieldMapOfGeneric f hf
  let := F.hom.toAlgebra
  let := r.hom.toAlgebra
  let u := RingEquiv.ofBijective c.hom
    ⟨c.hom.injective,(Y.residue_surjective (f x)).comp (ConcreteCategory.bijective_of_isIso e.hom).2⟩
  let v := RingEquiv.ofBijective a.hom ⟨a.hom.injective,X.residue_surjective x⟩
  have h : c ≫ r = F ≫ a := by
    dsimp only [c,F,functionFieldMapOfGeneric]
    simp only [Category.assoc]
    rw [Scheme.residue_residueFieldMap]
  apply Algebra.finrank_eq_of_equiv_equiv u v
  exact congrArg CommRingCat.Hom.hom h

variable [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]
variable (f : X ⟶ Y) [IsProper f] [IsDominant f] (s : Y ⟶ Spec (.of k)) [LocallyOfFiniteType s]

private theorem push_principal_pull (q : Y.functionFieldˣ) :
    overPush f s (principalCycle (functionFieldMapOfGeneric f (map_generic_of_dominant f) q.val)) =
      AlgebraicCycle.mapCoeff f (CycleDimensionFunction.ofField (f ≫ s)).dim
        (CycleDimensionFunction.ofField s).dim (genericPoint X) • principalCycle q.val := by
  let hf := map_generic_of_dominant f
  let F := functionFieldMapOfGeneric f hf
  let := F.hom.toAlgebra
  by_cases he : (CycleDimensionFunction.ofField (f ≫ s)).dim (genericPoint X) =
      (CycleDimensionFunction.ofField s).dim (genericPoint Y)
  · have h := proper_push_principal_of_equal_dimension f s he (F q.val) ((map_ne_zero _).mpr q.ne_zero)
    change overPush f s (principalCycle (F q.val)) = principalCycle (schemeFieldNorm f (F q.val)) at h
    have hn : schemeFieldNorm f (F q.val) = q.val ^ Module.finrank Y.functionField X.functionField :=
      Algebra.norm_algebraMap q.val
    rw [h,hn,principalCycle_pow q.val q.ne_zero,residueDegree_generic_eq_functionField f]
    simp [AlgebraicCycle.mapCoeff,hf,he]
  · have hl := fieldDimension_image_le f s (genericPoint X)
    rw [hf] at hl
    rw [proper_push_principal_of_dimension_drop f s _ (lt_of_le_of_ne hl (Ne.symm he))]
    simp [AlgebraicCycle.mapCoeff,hf,he]

/-- Stacks 42.26.3 and its dimension-dropping counterpart: the actual Weil
cycle of the pulled Cartier divisor pushes to the intrinsic generic degree
times the Weil cycle of the original divisor. This is equality before
quotienting by rational equivalence. -/
theorem proper_cartierWeil_pull (D : cartierDivisors Y) :
    overPush f s (cartierWeilCycle X (pullCartierDivisor f (map_generic_of_dominant f) D)) =
      AlgebraicCycle.mapCoeff f (CycleDimensionFunction.ofField (f ≫ s)).dim
        (CycleDimensionFunction.ofField s).dim (genericPoint X) • cartierWeilCycle Y D := by
  let hf := map_generic_of_dominant f
  let F := functionFieldMapOfGeneric f hf
  let a := AlgebraicCycle.mapCoeff f (CycleDimensionFunction.ofField (f ≫ s)).dim
    (CycleDimensionFunction.ofField s).dim
  ext y
  obtain ⟨U,hy,q,hq⟩ := D.property y
  have hY : cartierWeilCycle Y D y = principalCycle q.val y := by
    change (cartierGermOrder Y y (D.val y)).toAdd = _
    rw [hq y hy,cartierGermOrder_principal]
    rfl
  have hX (x : X) (h : f x = y) :
      cartierWeilCycle X (pullCartierDivisor f hf D) x = principalCycle (F q.val) x := by
    change (cartierGermOrder X x (cartierGermPull f hf x (D.val (f x)))).toAdd = _
    rw [hq (f x) (h.symm ▸ hy),cartierGermPull_principal,cartierGermOrder_principal]
    rfl
  have ep := congrArg (fun c : AlgebraicCycle Y ℤ ↦ c y) (push_principal_pull f s q)
  change (∑ᶠ x ∈ f ⁻¹' {y}, principalCycle (F q.val) x * (a x : ℤ)) =
    a (genericPoint X) • principalCycle q.val y at ep
  change (∑ᶠ x ∈ f ⁻¹' {y}, cartierWeilCycle X (pullCartierDivisor f hf D) x * (a x : ℤ)) =
    a (genericPoint X) • cartierWeilCycle Y D y
  rw [hY,← ep,← finsum_set_coe_eq_finsum_mem,← finsum_set_coe_eq_finsum_mem]
  exact finsum_congr fun x ↦ congrArg (fun n : ℤ ↦ n * (a x.val : ℤ)) (hX x.val x.prop)

end TruthMines.Core.Geometry.EtaleMotives.ChowPush
