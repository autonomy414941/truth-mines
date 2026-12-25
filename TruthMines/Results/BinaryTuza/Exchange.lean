module

public import TruthMines.Results.BinaryTuza.Families
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Local exchanges

If a set of proposed insertions touches some surviving pieces, we bound
the necessary losses by charging distinct touched elements. We also give
the two-page replacement that detects parallel closing copies.
-/

@[expose] public section

namespace TruthMines.Results.BinaryTuza

open Finset Geometry Piece

variable {α : Type} [DecidableEq α] {n : ℕ} {M : Geometry n α}
  {F G : Family α} {g : Piece α} {p : Piece α → ℕ} {U X : Finset α} {k d : ℕ}

lemma Fits.sdiff (hf : Fits M p U k) (hd : Disjoint U X) : Fits M p (U \ X) k :=
  hf.mono (fun _ hx => mem_sdiff.mpr ⟨hx, disjoint_left.mp hd hx⟩) le_rfl

/-- Discard the pieces in `G` and install a new configuration on `U`. The
other pieces use pairwise disjoint reserves `R`. A surviving piece either
loses nothing or pays at most `d` for one point of `X` in its reserve. -/
lemma Optimal.charge (hF : Optimal M p F) (hG : G ⊆ F) (hu : Fits M p U k)
    {R : Piece α → Finset α} (hR : (F : Set (Piece α)).PairwiseDisjoint R)
    (h : ∀ g ∈ F, g ∉ G →
      Fits M p (R g \ U) (p g) ∨
      ((R g ∩ X).Nonempty ∧ Fits M p (R g \ U) (p g - d))) :
    k ≤ (∑ g ∈ G, p g) + d * X.card := by
  let f := fun g => p g - d * (R g ∩ X).card
  have hf : ∀ g ∈ F \ G, Fits M p (R g \ U) (f g) := by
    intro g hg
    obtain ⟨hg, hn⟩ := mem_sdiff.mp hg
    rcases h g hg hn with ha | ⟨hx, ha⟩
    · exact ha.mono Subset.rfl (Nat.sub_le ..)
    · have hpos : d ≤ d * (R g ∩ X).card :=
        Nat.le_mul_of_pos_right d (card_pos.mpr hx)
      exact ha.mono Subset.rfl (Nat.sub_le_sub_left hpos _)
  have he : (↑(F \ G) : Set (Piece α)).PairwiseDisjoint R :=
    fun _ hi _ hj => hR (mem_sdiff.mp hi).1 (mem_sdiff.mp hj).1
  have hs : (↑(F \ G) : Set (Piece α)).PairwiseDisjoint (fun g => R g \ U) :=
    fun _ hi _ hj ne => (he hi hj ne).mono sdiff_subset sdiff_subset
  have hd : Disjoint U ((F \ G).biUnion fun g => R g \ U) := by
    refine (disjoint_biUnion_right ..).mpr fun i _ => disjoint_left.mpr ?_
    exact fun _ hx hx' => (mem_sdiff.mp hx').2 hx
  have hb : k + (∑ g ∈ F \ G, f g) ≤ ∑ g ∈ F, p g :=
    hF.bound (hu.add (Fits.many hs hf) hd)
  have hc : (∑ g ∈ F \ G, (R g ∩ X).card) ≤ X.card := by
    have hi : (↑(F \ G) : Set (Piece α)).PairwiseDisjoint (fun g => R g ∩ X) :=
      fun _ hi _ hj ne => (he hi hj ne).mono inter_subset_left inter_subset_left
    rw [← card_biUnion hi]
    exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
  have hl : (∑ g ∈ F \ G, p g) ≤ (∑ g ∈ F \ G, f g) + d * X.card := by
    apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_left d hc) _)
    rw [mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro g _
    unfold f
    omega
  rw [← sum_sdiff (f := p) hG] at hb
  omega

variable {B : Book α} {z w : α}

lemma Book.Valid.closer_outside (hb : B.Valid M) (hz : B.Closes M z) :
    z ∉ B.support := by
  obtain ⟨C, hc, hbase, hs⟩ := hb.rotate hz
  have hn := hc.base_notMem
  rw [hs, hbase] at hn
  exact fun h => (mem_insert.mp h).elim (fun e => hz.1 (congrArg _ e)) hn

lemma Book.Valid.parallel_outside (hb : B.Valid M) (hz : M.col z = M.col B.base) :
    z ∉ B.spokes := by
  obtain ⟨C, hc, hbase, hs⟩ := hb.rebase hz
  simpa only [hbase, hs] using hc.base_notMem

/-- Two copies of the pivot column split the pages into disjoint triangles. -/
lemma Book.Valid.split (hb : B.Valid M) (hz : M.col z = M.col B.base)
    (hw : M.col w = M.col B.base) (hne : z ≠ w) (p : Piece α → ℕ)
    (c : ℕ) (hp : ∀ t, p (single t) = c) :
    Fits M p (B.spokes ∪ {z, w}) (c + c) := by
  have hleft : M.Pair z B.left := by
    obtain ⟨x, y, h, hxy⟩ := hb.first
    exact ⟨x, y, by unfold Triple; rw [hz]; exact h, hxy⟩
  have hright : M.Pair w B.right := by
    obtain ⟨x, y, h, hxy⟩ := hb.second
    exact ⟨x, y, by unfold Triple; rw [hw]; exact h, hxy⟩
  have hzr : z ∉ B.right := fun h => hb.parallel_outside hz (mem_union_right _ h)
  have hwl : w ∉ B.left := fun h => hb.parallel_outside hw (mem_union_left _ h)
  have hd : Disjoint (insert z B.left) (insert w B.right) := by
    simp [disjoint_insert_left, disjoint_insert_right, hne.symm, hzr, hwl, hb.separate]
  have h := (Fits.line p hleft.line).add (Fits.line p hright.line) hd
  rw [hp, hp] at h
  refine h.mono ?_ le_rfl
  intro i hi
  simp only [mem_union, mem_insert, mem_singleton, Book.spokes] at hi ⊢
  tauto

lemma Book.Valid.split_closing (hb : B.Valid M) (hz : B.Closes M z)
    (hw : M.col w = M.col z) (hne : z ≠ w) (p : Piece α → ℕ)
    (c : ℕ) (hp : ∀ t, p (single t) = c) :
    Fits M p (B.spokes ∪ {z, w}) (c + c) := by
  obtain ⟨C, hc, rfl', hs⟩ := hb.rotate hz
  rw [← hs]
  exact hc.split (by rw [rfl']) (by rw [rfl', hw]) hne p c hp

end TruthMines.Results.BinaryTuza
