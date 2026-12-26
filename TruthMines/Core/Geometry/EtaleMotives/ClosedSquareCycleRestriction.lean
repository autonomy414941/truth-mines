/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Geometry.EtaleMotives.CycleEmbedding
public import TruthMines.Core.Geometry.EtaleMotives.FlatPullBaseChange

/-! # Integral cycle restriction and extension in a closed Cartesian square -/
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.Geometry.EtaleMotives
@[expose] public noncomputable section
universe u
theorem cycleRestrict_extend_closed_square {W X D E : Scheme.{u}}
    {f : W ⟶ X} {i : D ⟶ X} {l : E ⟶ W} {g : E ⟶ D} (sq : IsPullback l g f i)
    [IsClosedImmersion f] [IsClosedImmersion i] [IsClosedImmersion l] [IsClosedImmersion g]
    [CompactSpace X] [CompactSpace W] [CompactSpace D] [CompactSpace E] (c : AlgebraicCycle W ℤ) :
    cycleRestrict ⟨i,i.isClosedEmbedding.injective⟩ (cycleExtend ⟨f,f.isClosedEmbedding.injective⟩ c) =
    cycleExtend ⟨g,g.isClosedEmbedding.injective⟩ (cycleRestrict ⟨l,l.isClosedEmbedding.injective⟩ c) := by
  ext z
  by_cases h : z ∈ Set.range g
  · obtain ⟨w,rfl⟩ := h
    change cycleExtend _ c (i (g w)) = cycleExtend _ _ (g w)
    rw [←show f (l w) = i (g w) from congrArg (fun m : E ⟶ X ↦ m w) sq.w]
    exact (cycleExtend_apply_image (X:=W) (Y:=X) ⟨f,f.isClosedEmbedding.injective⟩ c (l w)).trans
      (cycleExtend_apply_image (X:=E) (Y:=D) ⟨g,g.isClosedEmbedding.injective⟩
        (cycleRestrict ⟨l,l.isClosedEmbedding.injective⟩ c) w).symm
  · change cycleExtend _ c (i z) = cycleExtend _ _ z
    have hh : i z ∉ Set.range f := by
      intro he
      exact h ((Set.ext_iff.mp (range_of_pullback_square sq.flip) z).mpr he)
    exact (cycleExtend_apply_outside (X:=W) (Y:=X) _ _ hh).trans
      (cycleExtend_apply_outside (X:=E) (Y:=D) _ _ h).symm
end
end TruthMines.Core.Geometry.EtaleMotives