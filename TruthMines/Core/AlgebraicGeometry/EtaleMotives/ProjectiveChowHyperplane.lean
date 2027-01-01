/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveHyperplaneAction

/-! # The positive hyperplane operator on all projective Chow pullbacks -/

@[expose] public noncomputable section
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
universe u
variable (ι k : Type u) [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field k]
  {X : Scheme.{u}} (s : X ⟶ Spec (.of k)) [LocallyOfFiniteType s] [_root_.AlgebraicGeometry.IsNoetherian X]
local instance projNoeth (I : Type u) [Fintype I] : _root_.AlgebraicGeometry.IsNoetherian (over I k s) :=
  noetherianOverField (overProjection I k s ≫ s)

abbrev baseStructure := overProjection ι k s ≫ s

omit [DecidableEq ι] [Nonempty ι] [_root_.AlgebraicGeometry.IsNoetherian X] in
theorem hyperplane_dimensions :
    (CycleDimensionFunction.ofField (baseStructure (Option ι) k s)).onClosed (overHyperplane ι k s) =
    .ofField (baseStructure ι k s) :=
  (ofField_onClosed _ _).trans (ofField_congr (overHyperplane_snd_assoc ι k s s))

/-- Closed pushforward from the relative hyperplane, using the actual
structural Chow grading on its source. -/
def hyperplanePush (p : ℤ) :
    ChowGroup (.ofField (baseStructure ι k s)) p →+ ChowGroup (.ofField (baseStructure (Option ι) k s)) p :=
  closedChowPushCompatible (overHyperplane ι k s) _ _ p
    (fun z ↦ congrArg (fun δ ↦ CycleDimensionFunction.dim δ z) (hyperplane_dimensions ι k s))

omit [DecidableEq ι] in
theorem hyperplane_shift_succ : (Fintype.card (Option ι)-1 : ℕ) = Fintype.card ι-1+1 := by
  have := Fintype.card_pos (α := ι)
  simp only [Fintype.card_option]; omega

/-- Stacks 42.36.1, positive hyperplane recurrence: the O(1)-cap
of a projective flat pullback is the closed push of the hyperplane's
flat pullback. The input is any Chow class, in any degree; no assumption
on its support, its multiplicities, or the purity of the base. -/
theorem cap_projective_pull [IsSeparated s] (q p : ℤ) (hp : p = q+((Fintype.card ι-1 : ℕ) : ℤ))
    (a : ChowGroup (.ofField s) q) :
    let π := overProjection (Option ι) k s
    let t := baseStructure (Option ι) k s
    let hL := isRankOneSchemeModule_pullback (pullback.fst (projection (Option ι) k) s) (twistOne_rankOne (Option ι) k)
    let P := fieldFlatChowPull π s t rfl (overPureDimension (Option ι) k s)
      q (p+1) (by rw [hyperplane_shift_succ ι]; push_cast; omega)
    let Q := fieldFlatChowPull (overProjection ι k s) s (baseStructure ι k s) rfl (overPureDimension ι k s)
      q p hp
    separatedChowCap t p hL (P a) = hyperplanePush ι k s p (Q a) := by
  dsimp only
  let δ := CycleDimensionFunction.ofField (baseStructure (Option ι) k s)
  let ε := CycleDimensionFunction.ofField (baseStructure ι k s)
  let hL := isRankOneSchemeModule_pullback (pullback.fst (projection (Option ι) k) s) (twistOne_rankOne (Option ι) k)
  let F := fiberPullGradedCompatible (overProjection (Option ι) k s) s (baseStructure (Option ι) k s)
    rfl (overPureDimension (Option ι) k s) q (p+1) (by rw [hyperplane_shift_succ ι]; push_cast; omega)
  let G := fiberPullGradedCompatible (overProjection ι k s) s (baseStructure ι k s)
    rfl (overPureDimension ι k s) q p hp
  let i := overHyperplane ι k s
  let E := extendGraded ε δ p ⟨i,i.isClosedEmbedding.injective⟩
    (fun z ↦ congrArg (fun d ↦ CycleDimensionFunction.dim d z) (hyperplane_dimensions ι k s))
  have H : (lineBundleCapCycles δ p hL).comp F = ((QuotientAddGroup.mk' _).comp E).comp G := by
    apply degreeHom_ext_on_points
    intro x hx
    let c : degreeCycles (.ofField s) q := ⟨pointBasisOne X x,pointBasisOne_mem_degree _ _ _ hx⟩
    exact hyperplane_cap_point ι k s q x hx p hp (F c) rfl (E (G c)) rfl
  obtain ⟨c,rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  exact DFunLike.congr_fun H c

end TruthMines.Core.AlgebraicGeometry.EtaleMotives.ProjectiveSpace
