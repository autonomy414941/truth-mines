/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Geometry.EtaleMotives.ProjectiveCylinderCycles

/-! Integral cylinder and marked-section operators on arbitrary bases. -/

open AlgebraicGeometry CategoryTheory Limits
@[expose] public noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives.ChowPush.ProjectiveLine
universe u
variable {K : Type u} [Field K] {X : Scheme.{u}}
variable (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] [AlgebraicGeometry.IsNoetherian X]

abbrev overBase := projection K s ≫ s

theorem marked_overBase (b : Bool) : marked K s b ≫ overBase s = s := by
  rw [overBase,← Category.assoc,marked_projection,Category.id_comp]

abbrev cylinderPull (k : ℤ) := fieldFlatChowPull (projection K s) s (overBase s) rfl (relativePureOne K s) k (k+1) rfl
abbrev markedPush (b : Bool) (k : ℤ) := properChowPushOver (marked K s b) (overBase s) s (marked_overBase s b) k

private theorem closed_graded_value {A B : Scheme.{u}} [AlgebraicGeometry.IsNoetherian A] [AlgebraicGeometry.IsNoetherian B]
    (i : A ⟶ B) [IsClosedImmersion i] (f : B ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (g : A ⟶ Spec (.of K)) [LocallyOfFiniteType g] (e : i ≫ f = g) (k : ℤ) (c : degreeCycles (.ofField g) k) :
    (gradedPush i (.ofField g) (.ofField f) k c).val =
      cycleExtend ⟨i,i.isClosedEmbedding.injective⟩ c.val := by
  have he : (CycleDimensionFunction.ofField g).dim = (CycleDimensionFunction.ofField f).dim ∘ i := by
    rw [← ofField_congr e,← ofField_onClosed i f]; rfl
  change AlgebraicCycle.map i _ _ _ = _
  rw [he]
  exact closedCyclePush_eq_extend i _ _

theorem markedPush_mk_of_cycle (b : Bool) (k : ℤ) (a : degreeCycles (.ofField s) k)
    (z : degreeCycles (.ofField (overBase s)) k) (hz : z.val =
      cycleExtend ⟨marked K s b,(marked K s b).isClosedEmbedding.injective⟩ a.val) :
    markedPush s b k (QuotientAddGroup.mk' _ a) = QuotientAddGroup.mk' _ z := by
  apply congrArg (QuotientAddGroup.mk' _)
  exact Subtype.ext ((closed_graded_value _ _ _ (marked_overBase s b) k a).trans hz.symm)

theorem cap_cylinderPull (b : Bool) (hX : HasFiniteAffineNeighborhoods X) (k : ℤ)
    (a : ChowGroup (.ofField s) k) :
    affineNeighborhoodChowCap (relativeFiniteAffineNeighborhoods K s hX) (overBase s) k
      (isRankOneSchemeModule_pullback (first K s) (originIdealModule_rankOne K b)) (cylinderPull s k a) =
      -(markedPush s b k a) := by
  let hM := isRankOneSchemeModule_pullback (first K s) (originIdealModule_rankOne K b)
  let F := fiberPullGradedCompatible (projection K s) s (overBase s) rfl (relativePureOne K s) k (k+1) rfl
  let G := gradedPush (marked K s b) (.ofField s) (.ofField (overBase s)) k
  have h : (lineBundleCapCycles (.ofField (overBase s)) k hM).comp F =
      -((QuotientAddGroup.mk' _).comp G) := by
    apply degreeHom_ext_on_points
    intro x hx
    let z : degreeCycles (.ofField s) k := ⟨pointBasisOne X x,pointBasisOne_mem_degree _ _ _ hx⟩
    exact normalize_point s b k x hx (F z) rfl (G z) (closed_graded_value _ _ _ (marked_overBase s b) k z)
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  exact DFunLike.congr_fun h c

/-- The projection retracts the actual marked pushforward. -/
theorem project_markedPush (b : Bool) (k : ℤ) (a : ChowGroup (.ofField s) k) :
    properChowPush (projection K s) s k (markedPush s b k a) = a := by
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  apply congrArg (QuotientAddGroup.mk' _)
  apply Subtype.ext
  have h := nativePushHom_comp_ofField (marked K s b) (projection K s) s c.val
  rw [ofField_congr (show marked K s b ≫ projection K s ≫ s = s from marked_overBase s b)] at h
  have hId (g : X ⟶ X) [QuasiCompact g] (e : g = 𝟙 X) :
      nativePushHom g (CycleDimensionFunction.ofField s).dim (CycleDimensionFunction.ofField s).dim c.val = c.val := by
    subst g
    exact AlgebraicCycle.map_id _ _
  exact h.trans (hId _ (marked_projection K s b))

theorem cap_closedMarked (b : Bool) (hX : HasFiniteAffineNeighborhoods X) (k : ℤ)
    (a : ChowGroup (.ofField (marked K s b ≫ overBase s)) (k+1)) :
    affineNeighborhoodChowCap (relativeFiniteAffineNeighborhoods K s hX) (overBase s) k
      (isRankOneSchemeModule_pullback (first K s) (originIdealModule_rankOne K b))
      (fieldClosedChowPush (overBase s) (marked K s b) (k+1) a) = 0 := by
  let m := marked K s b
  let H := relativeFiniteAffineNeighborhoods K s hX
  let hL := isRankOneSchemeModule_pullback (first K s) (originIdealModule_rankOne K b)
  have e : fieldClosedChowPush (overBase s) m (k+1) = properChowPush m (overBase s) (k+1) := by
    apply ChowGroup.hom_ext
    intro c
    apply congrArg (QuotientAddGroup.mk' _)
    apply Subtype.ext
    exact (closed_graded_value m _ _ rfl (k+1) c).symm
  have ht (t : X ⟶ Spec (.of K)) [LocallyOfFiniteType t] (e : t = s) :
      affineNeighborhoodChowCap hX t k (isRankOneSchemeModule_pullback m hL) = 0 := by
    subst t
    exact cap_marked_pullback_zero K s hX k b (originIdealModule_rankOne K b)
  have hz := ht _ (marked_overBase s b)
  have h := DFunLike.congr_fun (proper_affineNeighborhoodChowCap hX H m (overBase s) k hL) a
  rw [e]
  change (affineNeighborhoodChowCap H (overBase s) k hL) (properChowPush m (overBase s) (k+1) a) = 0
  trans properChowPush m (overBase s) k ((affineNeighborhoodChowCap hX (m ≫ overBase s) k (isRankOneSchemeModule_pullback m hL)) a)
  · exact h.symm
  · rw [hz,AddMonoidHom.zero_apply,map_zero]

end TruthMines.Core.Geometry.EtaleMotives.ChowPush.ProjectiveLine

