module

public import TruthMines.Results.StanleyIdeal.Filters

/-!
# Ordinary depth of the enlarged ideal

Subtract the local solutions on B. The remaining cocycle is supported
on nonfaces, where constructibility gives a primitive.
-/

@[expose] public section

namespace TruthMines.Results.StanleyIdeal

open Finset

open Core.Combinatorics MaximumDualVC.Parity

theorem ideal_bound {W : Type} [Fintype W] [DecidableEq W]
    {B : Set (Finset W)} {H : Finset (Finset W)} {r : ℕ} (hb : Constructible r B)
    (hr : r ≤ Fintype.card W) (hgen : ∀ a ∈ H, a ∈ B)
    (hdis : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → a ∪ b ∉ B) :
    KoszulBound (ideal B H) r := by
  apply all_strands
  intro t k h f hzero hclosed
  obtain ⟨G, ho, hs⟩ := filters_exact hb hgen hdis h hzero hclosed
  obtain ⟨g, hg, he⟩ := nonface_exact hb hr t k h (f + faces G) (by
    intro s hst hc hn
    rw [Pi.add_apply, hs s hst hc (by simpa using hn), twice]) (by
    intro s hst hc
    change faces (f + faces G) s = 0
    rw [delta_add, ← delta_eq_faces, hclosed s hst hc, faces_faces, add_zero])
  refine ⟨g + G, ?_, ?_⟩
  · intro s hst hc hn
    have hm : s ∉ Bᶜ := fun h' => hn (.inl h')
    rw [Pi.add_apply, hg s hst hc hm, ho s hn, add_zero]
  intro s hst hc
  change faces (g + G) s = f s
  rw [delta_add, ← delta_eq_faces, he s hst hc, Pi.add_apply, add_assoc, twice, add_zero]

end TruthMines.Results.StanleyIdeal
