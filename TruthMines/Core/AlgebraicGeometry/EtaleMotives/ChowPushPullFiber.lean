/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FiniteFlatChowTrace
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FieldExtensionSchemeDimension

/-! # The degree formula on Cartesian point fibres

These identities retain the actual scheme-theoretic multiplicities and
actual residue degrees, even over imperfect fields.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Function
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {P T X Z : Scheme.{u}}
variable {l : P ⟶ T} {s : P ⟶ Z} {j : T ⟶ X} {i : Z ⟶ X}

private theorem residueDegree_comparison (sq : IsPullback l s j i) (z : Z) (w : s.fiber z) :
    (fiberComparison sq z).residueDegree w = l.residueDegree (s.fiberι z w) := by
  have he : fiberComparison sq z ≫ j.fiberι (i z) = s.fiberι z ≫ l := pullback.lift_fst ..
  have h := congrArg (fun h : s.fiber z ⟶ T ↦ h.residueDegree w) he
  simpa only [scheme_residueDegree_comp,residueDegree_of_surjective_stalk,one_mul,mul_one] using h

set_option backward.isDefEq.respectTransparency.types false in
private theorem finite_fieldSquare_fundamental (sq : IsPullback l s j i)
    [LocallyOfFiniteType s] [LocallyOfFiniteType j]
    (z : Z) (hz : (i.residueFieldMap z).hom.Finite) (v : j.fiber (i z)) :
    ∑ᶠ w : (fiberComparison sq z) ⁻¹' {v},
      genericMultiplicity (s.fiber z) w.val * l.residueDegree (s.fiberι z w.val) =
      i.residueDegree z * genericMultiplicity (j.fiber (i z)) v := by
  let F := fiberComparison sq z
  let φ := i.residueFieldMap z
  let sq' := isPullback_fiberToSpecResidueField_of_isPullback sq z
  let := φ.hom.toAlgebra
  have hfin : IsFinite (Spec.map φ) := (IsFinite.SpecMap_iff φ).mpr hz
  have hfl : _root_.AlgebraicGeometry.Flat (Spec.map φ) := _root_.AlgebraicGeometry.Flat.SpecMap_iff.mpr
    (inferInstance : Module.Flat (X.residueField (i z)) (Z.residueField z))
  have : IsFinite F := MorphismProperty.of_isPullback sq'.flip hfin
  have : _root_.AlgebraicGeometry.Flat F := MorphismProperty.of_isPullback sq'.flip hfl
  have : IsLocallyNoetherian (j.fiber (i z)) :=
    LocallyOfFiniteType.isLocallyNoetherian (j.fiberToSpecResidueField (i z))
  have : Module.Finite (X.residueField (i z)) (Z.residueField z) := hz
  have eqRank : F.finrank v = i.residueDegree z := by
    rw [show F.finrank v = _ from Scheme.Hom.finrank_of_isPullback _ _ _ _ sq'.flip v]
    change (Spec.map (CommRingCat.ofHom (algebraMap (X.residueField (i z)) (Z.residueField z)))).finrank _ = _
    rw [Scheme.Hom.finrank_SpecMap_algebraMap,Module.rankAtStalk_eq_finrank_of_free]
    rfl
  rw [← eqRank,← finiteFlat_fundamental_multiplicity F v]
  exact finsum_congr (fun w ↦ congrArg (genericMultiplicity _ w.val * ·) (residueDegree_comparison sq z w.val).symm)


set_option backward.isDefEq.respectTransparency.types false in
private theorem zero_weight_of_dimension_drop {k : Type u} [Field k]
    [_root_.AlgebraicGeometry.IsNoetherian Z] [_root_.AlgebraicGeometry.IsNoetherian X]
    (sq : IsPullback l s j i) [LocallyOfFiniteType i] [LocallyOfFiniteType j]
    [LocallyOfFiniteType l] [LocallyOfFiniteType s] (t : X ⟶ Spec (.of k)) [LocallyOfFiniteType t]
    (z : Z) (hz : ¬(i.residueFieldMap z).hom.Finite) (w : s.fiber z) :
    genericMultiplicity (s.fiber z) w * l.residueDegree (s.fiberι z w) = 0 := by
  by_cases hm : genericMultiplicity (s.fiber z) w = 0
  · simp [hm]
  apply mul_eq_zero_of_right
  by_contra hl
  have hw : w ∈ genericPoints _ := generic_of_stalk_length_finite w (fun he ↦ hm (by
    simp [genericMultiplicity,he]))
  let F := fiberComparison sq z
  have hsq := isPullback_fiberToSpecResidueField_of_isPullback sq z
  have hc := @fieldExtension_component_of_isPullback (X.residueField (i z)) (Z.residueField z) _ _
    (j.fiber (i z)) (s.fiber z) (s.fiberToSpecResidueField z) F (j.fiberToSpecResidueField (i z))
    (i.residueFieldMap z) hsq.flip (fiber_locallyOfFiniteType j _) w hw
  have hδ : (@CycleDimensionFunction.ofField (Z.residueField z) _ _ (s.fiberToSpecResidueField z)
      (fiber_locallyOfFiniteType s z)).dim w = (@CycleDimensionFunction.ofField (X.residueField (i z)) _ _
      (j.fiberToSpecResidueField (i z)) (fiber_locallyOfFiniteType j (i z))).dim (F w) :=
    congrArg (fun c : Cardinal ↦ (c.toNat : ℤ)) hc
  have hu : (CycleDimensionFunction.ofField (l ≫ j ≫ t)).dim (s.fiberι z w) =
      (CycleDimensionFunction.ofField (j ≫ t)).dim (l (s.fiberι z w)) := by
    by_contra he
    apply hl
    rw [← field_mapCoeff_eq_residueDegree l (j ≫ t)]
    simp [AlgebraicCycle.mapCoeff,he]
  have ee : l ≫ j ≫ t = s ≫ i ≫ t := by simp only [← Category.assoc,sq.w]
  have hf : j.fiberι (i z) (F w) = l (s.fiberι z w) :=
    congrArg (fun a : s.fiber z ⟶ T ↦ a w)
      (show F ≫ j.fiberι (i z) = s.fiberι z ≫ l from pullback.lift_fst ..)
  rw [ofField_congr ee,← hf,fieldDimension_fiber s (i ≫ t) z w,
    fieldDimension_fiber j t (i z) (F w),hδ] at hu
  exact hz (finite_residue_of_equal_dimension i t z (add_right_cancel hu))

/-- The coefficient identity on the true point fibres. It does not even
require pure relative dimension: the dimension of the particular component
is preserved by field extension and cancels separately on that component. -/
theorem fiberPush_multiplicities {k : Type u} [Field k]
    [_root_.AlgebraicGeometry.IsNoetherian Z] [_root_.AlgebraicGeometry.IsNoetherian X]
    (sq : IsPullback l s j i) [LocallyOfFiniteType i] [LocallyOfFiniteType j]
    [LocallyOfFiniteType l] [LocallyOfFiniteType s] (t : X ⟶ Spec (.of k)) [LocallyOfFiniteType t]
    (z : Z) (v : j.fiber (i z)) :
    ∑ᶠ w : (fiberComparison sq z) ⁻¹' {v},
      genericMultiplicity (s.fiber z) w.val * l.residueDegree (s.fiberι z w.val) =
      i.residueDegree z * genericMultiplicity (j.fiber (i z)) v := by
  by_cases hz : (i.residueFieldMap z).hom.Finite
  · exact finite_fieldSquare_fundamental sq z hz v
  let := (i.residueFieldMap z).hom.toAlgebra
  have hd : i.residueDegree z = 0 := Module.finrank_of_not_finite hz
  rw [hd,zero_mul]
  apply finsum_eq_zero_of_forall_eq_zero
  intro w
  exact zero_weight_of_dimension_drop sq t z hz w.val

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
