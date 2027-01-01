/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveChowCap
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProperCapProjection

/-! # Birational transfer of the first Chern cap on principal cycles

A proper birational comparison with an (AF) integral model suffices to
annihilate a principal relation with integral coefficients. The argument
uses the true equality of the norm with the original rational function
and the projection formula on cycles: it does not presume a Chern map
on the target Chow group.
-/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
universe u
variable {K : Type u} [Field K] {X Y : Scheme.{u}}
variable [_root_.AlgebraicGeometry.IsNoetherian X] [_root_.AlgebraicGeometry.IsNoetherian Y]
variable [IsIntegral X] [IsIntegral Y]

/-- A proper birational (AF) model removes a principal relation *integrally*,
with no projective embedding or (AF) hypothesis on the target and no
separability hypothesis on the field. -/
theorem principalCap_zero_of_birational_AF (f : Y ⟶ X) [IsProper f] [IsDominant f]
    (hb : Function.Bijective (functionFieldMapOfGeneric f (map_generic_of_dominant f)))
    (hY : HasFiniteAffineNeighborhoods Y) (s : X ⟶ Spec (.of K)) [LocallyOfFiniteType s] (k : ℤ)
    (hd : (CycleDimensionFunction.ofField s).dim (genericPoint X) = k+2)
    {M : X.Modules} (hM : IsRankOneSchemeModule M) (z : X.functionField) (hz : z ≠ 0) :
    ∃ a : degreeCycles (.ofField s) (k+1), a.val = principalCycle z ∧ lineBundleCapCycles (.ofField s) k hM a = 0 := by
  let hη := map_generic_of_dominant f
  let w := functionFieldMapOfGeneric f hη z
  have hw : w ≠ 0 := (map_ne_zero _).mpr hz
  have hh := fieldDimension_birational f s hη hb
  obtain ⟨b,he,hb₀⟩ := exists_principal_cycle_with_zero_cap hY (f ≫ s) k (hh.trans hd)
    (isRankOneSchemeModule_pullback f hM) w hw
  refine ⟨gradedPush f _ _ (k+1) b,?_,?_⟩
  · change overPush f s b.val = principalCycle z
    rw [he]
    exact (proper_push_principal_of_equal_dimension f s hh w hw).trans
      (congrArg principalCycle (fieldNorm_birational_pull f hb z))
  · have h := DFunLike.congr_fun (proper_lineBundleCapCycles f s k hM) b
    change properChowPush f s k (lineBundleCapCycles _ k _ b) =
      lineBundleCapCycles _ k hM (gradedPush f _ _ (k+1) b) at h
    rw [hb₀,map_zero] at h
    exact h.symm

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush
