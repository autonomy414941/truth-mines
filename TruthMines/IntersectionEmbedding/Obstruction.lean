module

public import TruthMines.IntersectionEmbedding.Sections

/-!
# No dimension bound for intersection-closed extremal extensions

This contradicts Theorem 4.4 of J. Hyam Rubinstein and Benjamin I. P. Rubinstein,
*Unlabelled Sample Compression Schemes for Intersection-Closed Classes and
Extremal Classes* (NeurIPS 2022), even allowing arbitrary choices of paths.

We also allow an independent label flip at each coordinate before testing
intersection closure of the extension.
-/

@[expose] public section

namespace TruthMines.IntersectionEmbedding

open Finset

variable {X : Type} [DecidableEq X] {D : Finset (Finset X)}

/-- Flipping the labels at a fixed set of coordinates preserves shattering. -/
private theorem unflip {s F : Finset X} (h : (D.image (symmDiff F)).Shatters s) :
    D.Shatters s := by
  intro t ht
  obtain ⟨v, hv, he⟩ := h (inter_subset_left (s₁ := s) (s₂ := symmDiff F t))
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hv
  refine ⟨u, hu, ?_⟩
  ext i
  have hc : i ∈ s ∩ symmDiff F u ↔ i ∈ s ∩ symmDiff F t := by rw [he]
  have hi : i ∈ t → i ∈ s := fun him => ht him
  simp only [mem_inter, mem_symmDiff] at hc ⊢
  tauto

variable [Fintype X]

private theorem oriented_bound (hu : univ ∈ D) (he : ∅ ∈ D) (hs : ∀ i : X, {i} ∈ D)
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
theorem exists_unbounded_extension_cost (k : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (C : Finset (Finset Y)),
      IntersectionClosed C ∧ univ ∈ C ∧ C.vcDim ≤ 3 ∧
        ∀ D, C ⊆ D → (CanGrow D ∨ D.card = D.shatterer.card) →
          ∀ F : Finset Y, IntersectionClosed (D.image (symmDiff F)) → k ≤ D.vcDim := by
  obtain ⟨Y, hY, hdec, C, hC, hu, he, hs, hvc, h⟩ := exists_stars (k + k)
  refine ⟨Y, hY, hdec, C, hC, hu, hvc, fun E hsub hE F hF => ?_⟩
  have hg := hE.elim id fun e => canGrow_of_extremal e (hsub hu)
  obtain ⟨b, hb, hd⟩ := h E hsub hg
  have hl := oriented_bound (hsub hu) (hsub he) (fun i => hsub (hs i)) hd F hF
  omega

end TruthMines.IntersectionEmbedding
