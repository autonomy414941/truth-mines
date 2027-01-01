/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.CycleEmbedding
public import TruthMines.Core.AlgebraicGeometry.EtaleMotives.FlatPullBaseChange

/-! # Integral cycle restriction and extension in a Cartesian square of injective scheme maps -/
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace TruthMines.Core.AlgebraicGeometry.EtaleMotives
@[expose] public noncomputable section
universe u
theorem cycleRestrict_extend_injective_square {W X D E : Scheme.{u}}
    {f : W ⟶ X} {i : D ⟶ X} {l : E ⟶ W} {g : E ⟶ D} (sq : IsPullback l g f i)
    (hf : Function.Injective f) (hi : Function.Injective i) (hl : Function.Injective l) (hg : Function.Injective g)
    [CompactSpace X] [CompactSpace W] [CompactSpace D] [CompactSpace E] (c : AlgebraicCycle W ℤ) :
    cycleRestrict ⟨i,hi⟩ (cycleExtend ⟨f,hf⟩ c) =
    cycleExtend ⟨g,hg⟩ (cycleRestrict ⟨l,hl⟩ c) := by
  ext z
  by_cases h : z ∈ Set.range g
  · obtain ⟨w,rfl⟩ := h
    change cycleExtend _ c (i (g w)) = cycleExtend _ _ (g w)
    rw [←show f (l w) = i (g w) from congrArg (fun m : E ⟶ X ↦ m w) sq.w]
    exact (cycleExtend_apply_image (X:=W) (Y:=X) ⟨f,hf⟩ c (l w)).trans
      (cycleExtend_apply_image (X:=E) (Y:=D) ⟨g,hg⟩
        (cycleRestrict ⟨l,hl⟩ c) w).symm
  · change cycleExtend _ c (i z) = cycleExtend _ _ z
    have hh : i z ∉ Set.range f := by
      intro he
      exact h ((Set.ext_iff.mp (range_of_pullback_square sq.flip) z).mpr he)
    exact (cycleExtend_apply_outside (X:=W) (Y:=X) _ _ hh).trans
      (cycleExtend_apply_outside (X:=E) (Y:=D) _ _ h).symm

theorem cycleRestrict_extend_closed_square {W X D E : Scheme.{u}}
    {f : W ⟶ X} {i : D ⟶ X} {l : E ⟶ W} {g : E ⟶ D} (sq : IsPullback l g f i)
    [IsClosedImmersion f] [IsClosedImmersion i] [IsClosedImmersion l] [IsClosedImmersion g]
    [CompactSpace X] [CompactSpace W] [CompactSpace D] [CompactSpace E] (c : AlgebraicCycle W ℤ) :
    cycleRestrict ⟨i,i.isClosedEmbedding.injective⟩ (cycleExtend ⟨f,f.isClosedEmbedding.injective⟩ c) =
    cycleExtend ⟨g,g.isClosedEmbedding.injective⟩ (cycleRestrict ⟨l,l.isClosedEmbedding.injective⟩ c) :=
  cycleRestrict_extend_injective_square sq f.isClosedEmbedding.injective i.isClosedEmbedding.injective
    l.isClosedEmbedding.injective g.isClosedEmbedding.injective c

end
end TruthMines.Core.AlgebraicGeometry.EtaleMotives