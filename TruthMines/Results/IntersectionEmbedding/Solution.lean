module

public import TruthMines.Results.IntersectionEmbedding.Statement
import TruthMines.Results.IntersectionEmbedding.Paths
import TruthMines.Core.Combinatorics.ExtremalSetFamily

/-!
# No dimension bound for intersection-closed extremal extensions

This contradicts Theorem 4.4 of J. Hyam Rubinstein and Benjamin I. P. Rubinstein,
*Unlabelled Sample Compression Schemes for Intersection-Closed Classes and
Extremal Classes* (NeurIPS 2022), even allowing arbitrary choices of paths.

We also allow an independent label flip at each coordinate before testing
intersection closure of the extension.
-/

namespace TruthMines.Results.IntersectionEmbedding

open Finset TruthMines.Core.Combinatorics.ExtremalSetFamily

private theorem oriented_bound {X : Type} [DecidableEq X] [Fintype X] {D : Finset (Finset X)}
    (hu : univ ∈ D) (he : ∅ ∈ D) (hs : ∀ i : X, {i} ∈ D)
    {b : Finset X} (hb : Deletions D b) (F : Finset X)
    (h : IntersectionClosed (D.image (symmDiff F))) : b.card ≤ D.vcDim + D.vcDim := by
  have pos : D.Shatters (b \ F) := by
    apply unflip (F := F)
    apply h.shatters
    · refine ⟨_, mem_image_of_mem _ hu, fun i hi => ?_⟩
      exact mem_symmDiff.mpr (.inr ⟨mem_univ _, (mem_sdiff.mp hi).2⟩)
    intro i hi
    obtain ⟨hi', hni⟩ := mem_sdiff.mp hi
    obtain ⟨u, h₁, h₂, h₃⟩ := hb i hi'
    refine ⟨_, mem_image_of_mem _ h₁, by simp [mem_symmDiff, hni, h₂], fun j hj hn => ?_⟩
    obtain ⟨hj', hnj⟩ := mem_sdiff.mp hj
    exact mem_symmDiff.mpr (.inr ⟨h₃ j hj' hn, hnj⟩)
  have neg : D.Shatters (b ∩ F) := by
    apply unflip (F := F)
    apply h.shatters
    · refine ⟨_, mem_image_of_mem _ he, fun i hi => ?_⟩
      exact mem_symmDiff.mpr (.inl ⟨(mem_inter.mp hi).2, notMem_empty _⟩)
    intro i hi
    refine ⟨_, mem_image_of_mem _ (hs i),
      by simp [mem_symmDiff, (mem_inter.mp hi).2], fun j hj hn => ?_⟩
    exact mem_symmDiff.mpr (.inl ⟨(mem_inter.mp hj).2, fun e => hn (mem_singleton.mp e)⟩)
  exact (card_sdiff_add_card_inter b F).symm.le.trans
    (Nat.add_le_add pos.card_le_vcDim neg.card_le_vcDim)

/-- For every target k, some finite intersection-closed class of VC dimension
at most three has no intersection-closed extension below k that is extremal
or even just admits a single-coordinate step from each proper row toward
the full row. This remains true with arbitrary coordinate flips F in the
intersection condition on the extension. Take F empty for ordinary intersections. -/
public theorem exists_unbounded_extension_cost : Claim.exists_unbounded_extension_cost := by
  intro k
  obtain ⟨Y, hY, hdec, C, hC, hu, he, hs, hvc, h⟩ := exists_stars (k + k)
  refine ⟨Y, hY, hdec, C, hC, hu, hvc, fun E hsub hE F hF => ?_⟩
  have hg := hE.elim id fun e => grow_of_extremal e (hsub hu)
  obtain ⟨b, hb, hd⟩ := h E hsub hg
  have hl := oriented_bound (hsub hu) (hsub he) (fun i => hsub (hs i)) hd F hF
  omega

end TruthMines.Results.IntersectionEmbedding
