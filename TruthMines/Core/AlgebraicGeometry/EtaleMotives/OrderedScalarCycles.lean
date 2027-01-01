/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.OrderedScalarZero

/-! # Cycle representatives of ordered supported intersections -/
open _root_.AlgebraicGeometry CategoryTheory TopologicalSpace
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
attribute [local instance] topOpenNonempty
variable {X : Scheme.{u}} [_root_.AlgebraicGeometry.IsNoetherian X]
local notation "j(" a ")" => sectionZeroImmersion scalarLineRankOne (scalarLineSection a)

theorem scalarCut_extend_restrict (a : Γ(X,⊤)) (c : AlgebraicCycle X ℤ) :
    letI := noetherian_of_immersion (j(a))
    let e : _ ↪ X := ⟨j(a),(j(a)).isClosedEmbedding.injective⟩
    cycleExtend e (cycleRestrict e (scalarCut a c)) = scalarCut a c := by
  letI := noetherian_of_immersion (j(a))
  let e : _ ↪ X := ⟨j(a),(j(a)).isClosedEmbedding.injective⟩
  let F := ((cycleExtend e).comp (cycleRestrict e)).comp (scalarCut a)
  suffices c ∈ (F - scalarCut a).ker from sub_eq_zero.mp this
  apply cycle_mem_of_pointBasisOne
  intro x _
  apply sub_eq_zero.mpr
  change cycleExtend e (cycleRestrict e (scalarCut a (pointBasisOne X x))) = _
  rw [scalarCut_point]
  apply cycleExtend_restrict_of_support
  intro z hz
  by_contra he
  have hbasic : z ∈ X.basicOpen a := by
    change z ∉ Set.range (j(a)) at he
    rwa [scalarZero_range,Set.notMem_compl_iff] at he
  let W := pointClosure X x
  let i := W.inclusion
  let aW := i.appTop a
  have hnonzero : scalarBranchCycle a x z ≠ 0 := hz
  change cycleExtend ⟨i,i.isClosedEmbedding.injective⟩ (principalCycle (W.carrier.germToFunctionField ⊤ aW)) z ≠ 0 at hnonzero
  by_cases hi : z ∈ Set.range i
  · obtain ⟨y,rfl⟩ := hi
    let g : W.carrier ↪ X := ⟨i,i.isClosedEmbedding.injective⟩
    change cycleExtend g (principalCycle (W.carrier.germToFunctionField ⊤ aW)) (g y) ≠ 0 at hnonzero
    rw [cycleExtend_apply_image] at hnonzero
    by_cases hW : aW = 0
    · simp [hW] at hnonzero
    · have hy : y ∈ W.carrier.basicOpen aW := by
        change y ∈ W.carrier.basicOpen (i.appTop a)
        rwa [←Scheme.preimage_basicOpen_top]
      exact hnonzero (ord_regular_of_mem_basicOpen aW hW y hy)
  · exact hnonzero (cycleExtend_apply_outside _ _ hi)

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives.SingularTame