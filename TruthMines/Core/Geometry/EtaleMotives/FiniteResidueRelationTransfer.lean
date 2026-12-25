/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.FiniteResidueCechLift
public import TruthMines.Core.Geometry.EtaleMotives.ChowEnvelopeRelations

/-! # Lifting principal relations after finite residue-field extension

The generic point of an integral subvariety admits a finite, not necessarily
split or separable, lift. Norm of its pulled rational function gives the
precise positive integer multiplier on its principal relation.
-/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.Geometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false

/-- The intrinsic point grading is unchanged for positive finite residue degree. -/
theorem fieldDimension_eq_of_residueDegree_pos (f : Y ⟶ X) [LocallyOfFiniteType f]
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] (y : Y) (hd : 0 < f.residueDegree y) :
    (CycleDimensionFunction.ofField (f ≫ s)).dim y = (CycleDimensionFunction.ofField s).dim (f y) := by
  by_contra hn
  have e := field_mapCoeff_eq_residueDegree f s y
  simp only [AlgebraicCycle.mapCoeff,ite_eq_right hn] at e
  exact hd.ne' e.symm

/-- Every integral closed subscheme of the target has a proper dominating
integral closed lift of finite generic degree. -/
theorem exists_finite_generic_lift (f : Y ⟶ X) [IsProper f] [AlgebraicGeometry.Surjective f]
    (Z : IntegralSubscheme X) : ∃ (W : IntegralSubscheme Y) (m : W.carrier ⟶ Z.carrier),
      IsProper m ∧ m (genericPoint W.carrier) = genericPoint Z.carrier ∧
      0 < m.residueDegree (genericPoint W.carrier) ∧ W.inclusion ≫ f = m ≫ Z.inclusion := by
  let p := pullback.fst f Z.inclusion
  let q := pullback.snd f Z.inclusion
  let z := finiteResidueLift q (genericPoint Z.carrier)
  let A := pointClosure _ z
  let W : IntegralSubscheme Y := ⟨A.carrier,A.inclusion ≫ p⟩
  let m := A.inclusion ≫ q
  obtain ⟨hx,hd⟩ := finiteResidueLift_spec q (genericPoint Z.carrier)
  have hg : m (genericPoint W.carrier) = genericPoint Z.carrier := by
    change q (A.inclusion (genericPoint A.carrier)) = _
    rw [pointClosure_generic]; exact hx
  have hm : 0 < m.residueDegree (genericPoint W.carrier) := by
    change 0 < (A.inclusion ≫ q).residueDegree (genericPoint A.carrier)
    rw [scheme_residueDegree_comp,residueDegree_of_surjective_stalk A.inclusion,pointClosure_generic,mul_one]
    exact hd
  refine ⟨W,m,inferInstance,hg,hm,?_⟩
  change (A.inclusion ≫ p) ≫ f = (A.inclusion ≫ q) ≫ Z.inclusion
  rw [Category.assoc,Category.assoc,pullback.condition]

private theorem norm_of_pulled {A B : Scheme.{u}} [IsIntegral A] [IsIntegral B]
    (m : A ⟶ B) [IsDominant m] (hη : m (genericPoint A) = genericPoint B) (z : B.functionField) :
    schemeFieldNorm m (functionFieldMapOfGeneric m hη z) = z ^ m.residueDegree (genericPoint A) := by
  let := (functionFieldMapOfGeneric m hη).hom.toAlgebra
  change Algebra.norm B.functionField (algebraMap B.functionField A.functionField z) = _
  rw [Algebra.norm_algebraMap,residueDegree_generic_eq_functionField m]

variable [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]

/-- For each principal generator there is one principal generator upstairs
whose image is a positive integral multiple of the original relation. -/
theorem proper_surjective_lifts_principal_multiple (f : Y ⟶ X) [IsProper f] [AlgebraicGeometry.Surjective f]
    (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] (k : ℤ)
    {a : degreeCycles (.ofField s) k} (ha : IsRationalGenerator _ k a) :
    ∃ d : ℕ, 0 < d ∧ ∃ b : degreeCycles (.ofField (f ≫ s)) k, IsRationalGenerator _ k b ∧ gradedPush f _ _ k b = d • a := by
  obtain ⟨Z,hZ,z,hz,rfl⟩ := ha
  obtain ⟨W,m,hmP,hη,hd,comm⟩ := exists_finite_generic_lift f Z
  have : IsDominant m := dominant_of_hits_generic m hη
  let t := Z.inclusion ≫ s
  let w := functionFieldMapOfGeneric m hη z
  let d := m.residueDegree (genericPoint W.carrier)
  have hw : w ≠ 0 := (map_ne_zero _).mpr hz
  have eqdim := (fieldDimension_eq_of_residueDegree_pos m t (genericPoint W.carrier) hd).trans
    (congrArg (CycleDimensionFunction.ofField t).dim hη)
  have es : W.inclusion ≫ f ≫ s = m ≫ Z.inclusion ≫ s := by
    rw [← Category.assoc,comm,Category.assoc]
  have hW : (CycleDimensionFunction.ofField (f ≫ s)).dim (W.inclusion (genericPoint W.carrier)) = k + 1 := by
    change ((CycleDimensionFunction.ofField (f ≫ s)).onClosed W.inclusion).dim _ = _
    rw [ofField_onClosed,ofField_congr es]
    refine eqdim.trans ?_
    change (CycleDimensionFunction.ofField (Z.inclusion ≫ s)).dim _ = _
    rw [← ofField_onClosed]
    exact hZ
  have hn : overPush m t (principalCycle w) = d • principalCycle z := by
    refine (proper_push_principal_of_equal_dimension m t eqdim w hw).trans ?_
    change principalCycle (schemeFieldNorm m (functionFieldMapOfGeneric m hη z)) = _
    rw [norm_of_pulled m hη z,principalCycle_pow z hz]
  refine ⟨d,hd,W.divisorInDegree _ _ hW w,⟨W,hW,w,hw,rfl⟩,Subtype.ext ?_⟩
  change overPush f s (W.divisor w) = d • Z.divisor z
  rw [← push_closed_principal (f ≫ s) W w,← push_closed_principal s Z z]
  change nativePushHom f _ _ (nativePushHom W.inclusion _ _ _) = _
  rw [nativePushHom_comp_ofField]
  have e := nativePushHom_comp_ofField m Z.inclusion s (principalCycle w)
  change nativePushHom Z.inclusion _ _ (overPush m t (principalCycle w)) = _ at e
  rw [hn,map_nsmul] at e
  simpa only [comm,ofField_congr es] using e.symm

end TruthMines.Core.Geometry.EtaleMotives.ChowPush
