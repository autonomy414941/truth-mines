module

public import TruthMines.HerzogComparison.Quotient
public import TruthMines.StanleyIdeal.Squarefree

/-!
# The Stanley depth of a quotient can exceed that of its ideal by any amount

The support family D specifies a nonzero proper squarefree monomial
ideal. The two bounds concern finite Stanley decompositions of all
monomials in the ideal and of all standard monomials, respectively.
-/

@[expose] public section

namespace TruthMines.HerzogComparison

open Finset StanleyIdeal Core.Combinatorics

/-- For every k, some squarefree monomial ideal I satisfies
sdepth(I) + k < sdepth(S/I) in the fine multigrading. -/
theorem herzog_counterexample (k : ℕ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (D : Set (Finset W)) (r : ℕ),
      D.Nonempty ∧ ∅ ∉ D ∧ (∀ s ∈ D, ∀ t, s ⊆ t → t ∈ D) ∧ r ≤ Fintype.card W ∧
      (∃ P, Decomposes D P) ∧
      (∀ P, Decomposes D P → ∃ p ∈ P, p.free.card + k < r) ∧
      ∃ Q, Decomposes Dᶜ Q ∧ ∀ q ∈ Q, r ≤ q.free.card := by
  classical
  obtain ⟨V, hV, X, Y, hd, hx, hy, hle⟩ := two_sizes (2 * k + 5)
  let _ := Fintype.ofFinite (Missing (two X Y))
  let r := offset X Y + (2 * k + 4)
  have hr : r + 1 ≤ offset X Y + X.card := by unfold r; omega
  have hn : Fintype.card V ≤ Fintype.card (Ground (two X Y)) :=
    Fintype.card_le_of_surjective (Prod.fst : Ground (two X Y) → V)
      (fun v => ⟨(v,none),rfl⟩)
  have hb : r ≤ Fintype.card (Ground (two X Y)) := by
    have := card_le_univ X
    unfold offset at hr
    omega
  refine ⟨Ground (two X Y), inferInstance, inferInstance, upper X Y, r,
    upper_nonempty hd (card_pos.mp (by omega)), empty_out X Y, upper_closed X Y,
    hb, decomposable (upper_closed X Y), ?_, ?_⟩
  · intro P hp
    obtain ⟨Q, hq, sizes⟩ := squarefree_partition hp
    obtain ⟨q, h, hshort⟩ := upper_short hd hx hq
    obtain ⟨p, hmem, hs⟩ := sizes q h
    have := card_le_card hs
    exact ⟨p, hmem, by unfold r; omega⟩
  obtain ⟨L, hl, hh⟩ := (quotient_tiled hd (by rw [hx, hy]) (hx.symm ▸ hle) hr).partition
  have hc : ∀ s ∈ (upper X Y)ᶜ, ∀ t ∈ (upper X Y)ᶜ, ∀ u, s ⊆ u → u ⊆ t → u ∈ (upper X Y)ᶜ :=
    fun _ _ _ ht _ _ hu h => ht (upper_closed X Y _ h _ hu)
  obtain ⟨Q, hq, htop⟩ := lift_partition hc hl
  refine ⟨Q, hq, fun q h => ?_⟩
  obtain ⟨u, hu, he⟩ := htop q h
  rw [he]
  exact hh u hu

end TruthMines.HerzogComparison
