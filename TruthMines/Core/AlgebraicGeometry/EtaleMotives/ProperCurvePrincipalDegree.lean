/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CurveProjectiveGraph

/-! # The product formula for proper integral curves
Every principal divisor on a proper integral curve over an arbitrary field
has residue-degree-weighted degree zero, including singular, nonnormal,
and geometrically nonintegral curves. The proof uses its actual rational
graph over the projective line and the proper same-dimension norm formula. -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false

/-- Native intrinsically graded pushforward over the common base field. -/
abbrev overPush [CompactSpace X] (f : X ⟶ Y) [QuasiCompact f] [LocallyOfFiniteType f]
    (s : Y ⟶ Spec (.of K)) [LocallyOfFiniteType s] :=
  nativePushHom f (CycleDimensionFunction.ofField (f ≫ s)).dim (CycleDimensionFunction.ofField s).dim

abbrev toPointPush [CompactSpace X] (s : X ⟶ Spec (.of K)) [QuasiCompact s] [LocallyOfFiniteType s] :=
  nativePushHom s (CycleDimensionFunction.ofField s).dim (CycleDimensionFunction.ofField (𝟙 (Spec (.of K)))).dim

theorem toPointPush_comp [CompactSpace X] [CompactSpace Y]
    (f : X ⟶ Y) [QuasiCompact f] [LocallyOfFiniteType f] (s : Y ⟶ Spec (.of K))
    [QuasiCompact s] [LocallyOfFiniteType s] (c : AlgebraicCycle X ℤ) :
    toPointPush s (overPush f s c) = toPointPush (f ≫ s) c := by
  simpa only [Category.comp_id] using nativePushHom_comp_ofField f s (𝟙 _) c

theorem toPointPush_congr [CompactSpace X] {s t : X ⟶ Spec (.of K)}
    [QuasiCompact s] [LocallyOfFiniteType s] [QuasiCompact t] [LocallyOfFiniteType t]
    (e : s = t) (c : AlgebraicCycle X ℤ) : toPointPush s c = toPointPush t c := by subst t; rfl

theorem principalCycle_pow [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]
    (z : X.functionField) (hz : z ≠ 0) (n : ℕ) : principalCycle (z^n) = n • principalCycle z := by
  ext x
  change X.ord (z ^ n) x = n • X.ord z x
  induction n with
  | zero =>
    simp only [pow_zero,zero_smul]
    have h := X.ord_mul (x := x) (f := 1) (g := 1) one_ne_zero one_ne_zero
    simp only [one_mul] at h
    omega
  | succ n ih =>
    rw [pow_succ,X.ord_mul (pow_ne_zero _ hz) hz,ih,succ_nsmul]

theorem fieldNorm_birational_pull [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsDominant f]
    (hb : Function.Bijective (functionFieldMapOfGeneric f (map_generic_of_dominant f)))
    (z : Y.functionField) :
    schemeFieldNorm f (functionFieldMapOfGeneric f (map_generic_of_dominant f) z) = z := by
  let := (functionFieldMapOfGeneric f (map_generic_of_dominant f)).hom.toAlgebra
  change Algebra.norm Y.functionField (algebraMap Y.functionField X.functionField z) = z
  rw [Algebra.norm_algebraMap,Module.finrank_of_bijective_algebraMap hb,pow_one]

/-- Stacks 42.18.3 in native cycle-pushforward form. Neither the residue
extensions nor the curve are assumed separable or geometrically integral. -/
theorem proper_curve_principal_push_zero [IsIntegral X] [_root_.AlgebraicGeometry.IsNoetherian X]
    (s : X ⟶ Spec (.of K)) [IsProper s]
    (hd : (CycleDimensionFunction.ofField s).dim (genericPoint X) = 1) (z : X.functionField) :
    toPointPush s (principalCycle z) = 0 := by
  let := (genericScalar s).hom.toAlgebra
  by_cases ha : IsAlgebraic K z
  · rw [principalCycle_of_algebraic s z ha,map_zero]
  have hz : z ≠ 0 := fun h ↦ ha (h ▸ isAlgebraic_zero)
  let t := ProjectiveLine.toBase K
  let T := ProjectiveLine.parameter K false
  have ht : T ≠ 0 := (mul_ne_zero_iff.mp (ProjectiveLine.parameter_mul_opposite K ▸ one_ne_zero)).1
  obtain ⟨G,hGi,hGn,p,q,hpP,hqP,hpD,hqD,eb,hb,hw⟩ := exists_projective_graph s z ha
  let w := functionFieldMapOfGeneric p (map_generic_of_dominant p) z
  have hw0 : w ≠ 0 := (map_ne_zero _).mpr hz
  have dh := fieldDimension_birational p s (map_generic_of_dominant p) hb
  have eqD (a b : G ⟶ Spec (.of K)) [LocallyOfFiniteType a] [LocallyOfFiniteType b] (h : a = b) :
      (CycleDimensionFunction.ofField a).dim (genericPoint G) =
      (CycleDimensionFunction.ofField b).dim (genericPoint G) := by subst b; rfl
  have hline : (CycleDimensionFunction.ofField t).dim (genericPoint (ProjectiveLine.lineScheme K)) = 1 := by
    change ((pointTranscendenceDegree _ _).toNat : ℤ) = 1
    rw [ProjectiveLine.generic_trdeg_one]; simp
  have dq := (eqD _ _ eb.symm).trans (dh.trans (hd.trans hline.symm))
  have pp : overPush p s (principalCycle w) = principalCycle z :=
    (proper_push_principal_of_equal_dimension p s dh w hw0).trans
      (congrArg principalCycle (fieldNorm_birational_pull p hb z))
  let := (functionFieldMapOfGeneric q (map_generic_of_dominant q)).hom.toAlgebra
  let n := Module.finrank (ProjectiveLine.lineScheme K).functionField G.functionField
  have hn : schemeFieldNorm q w = T ^ n := by
    change schemeFieldNorm q (functionFieldMapOfGeneric p (map_generic_of_dominant p) z) = _
    rw [hw]
    exact Algebra.norm_algebraMap T
  have pq : overPush q t (principalCycle w) = n • principalCycle T :=
    (proper_push_principal_of_equal_dimension q t dq w hw0).trans ((congrArg principalCycle hn).trans (principalCycle_pow T ht n))
  calc toPointPush s (principalCycle z) = toPointPush s (overPush p s (principalCycle w)) := congrArg _ pp.symm
    _ = toPointPush (p ≫ s) (principalCycle w) := toPointPush_comp ..
    _ = toPointPush (q ≫ t) (principalCycle w) := toPointPush_congr eb _
    _ = toPointPush t (overPush q t (principalCycle w)) := (toPointPush_comp ..).symm
    _ = 0 := by rw [pq,map_nsmul,show toPointPush t (principalCycle T) = 0 from ProjectiveLine.coordinate_push_zero K,nsmul_zero]

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
