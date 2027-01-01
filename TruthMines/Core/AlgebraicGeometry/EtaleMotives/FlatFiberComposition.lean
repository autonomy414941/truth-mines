/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatPullBaseChange
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowRelationCycles

/-! # Additivity of the pure fibre dimension of flat finite-type maps

For every residue field, the composite fibre factors flatly over the outer
fibre. Flatness sends its generic points to generic points, and the
transcendence-degree tower adds the two actual dimensions.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Order
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
universe u
variable {T X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
theorem FibersOfPureDimension.comp (j : T ⟶ X) [LocallyOfFiniteType j] [_root_.AlgebraicGeometry.Flat j]
    (g : X ⟶ Y) [LocallyOfFiniteType g] {r s : ℕ}
    (hg : FibersOfPureDimension g r) (hj : FibersOfPureDimension j s) :
    FibersOfPureDimension (j ≫ g) (r+s) := by
  intro y v
  let a := (j ≫ g).fiberι y
  let b := g.fiberι y
  let α := (j ≫ g).fiberToSpecResidueField y
  let β := g.fiberToSpecResidueField y
  have h : (a ≫ j) ≫ g = α ≫ Y.fromSpecResidueField y := by
    rw [Category.assoc]
    exact pullback.condition
  let q : (j ≫ g).fiber y ⟶ g.fiber y := pullback.lift (a ≫ j) α h
  have hβ : q ≫ β = α := pullback.lift_snd ..
  have sq : IsPullback a q j b := by
    apply IsPullback.flip
    apply IsPullback.of_right (h₁₂ := β) _ (pullback.lift_fst ..) (IsPullback.of_hasPullback g (Y.fromSpecResidueField y)).flip
    change IsPullback (q ≫ β) a (Y.fromSpecResidueField y) (j ≫ g)
    rw [hβ]
    exact (IsPullback.of_hasPullback (j ≫ g) (Y.fromSpecResidueField y)).flip
  haveI : LocallyOfFiniteType q := MorphismProperty.IsStableUnderBaseChange.of_isPullback sq (inferInstance : LocallyOfFiniteType j)
  haveI : _root_.AlgebraicGeometry.Flat q := MorphismProperty.IsStableUnderBaseChange.of_isPullback sq (inferInstance : _root_.AlgebraicGeometry.Flat j)
  haveI : SurjectiveOnStalks b := inferInstanceAs (SurjectiveOnStalks (g.fiberι y))
  haveI : LocallyOfFiniteType β := fiber_locallyOfFiniteType g y
  haveI : LocallyOfFiniteType α := fiber_locallyOfFiniteType (j ≫ g) y
  have hq := FibersOfPureDimension.of_closed_square sq hj
  let x := q v.val
  let w := q.asFiber v.val
  have hv := coheight_eq_zero_of_component_generic v.property
  have ht : q.fiberι x w = v.val := q.fiberι_asFiber v.val
  have hfg : w ∈ genericPoints (q.fiber x) := (mem_genericPoints_iff_coheight_zero _).mpr
    (coheight_zero_of_image (q.fiberι x) w (by rw [ht]; exact hv))
  have hgg : x ∈ genericPoints (g.fiber y) := by
    apply (mem_genericPoints_iff_coheight_zero _).mpr
    change coheight (q v.val) = 0
    exact le_antisymm ((image_coheight_le_of_flat q v.val).trans_eq hv) bot_le
  have he := fieldDimension_at_fiber_component q β hq x ⟨w,hfg⟩
  have hgrade := hg y ⟨x,hgg⟩
  have hδ := ofField_congr hβ
  rw [hδ] at he
  change (CycleDimensionFunction.ofField α).dim (q.fiberι x w) = (CycleDimensionFunction.ofField β).dim x + s at he
  rw [ht,hgrade] at he
  simpa only [Nat.cast_add] using he

end TruthMines.Core.AlgebraicGeometry.EtaleMotives
