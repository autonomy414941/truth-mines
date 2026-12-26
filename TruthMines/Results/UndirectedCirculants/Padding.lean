module

public import TruthMines.Results.UndirectedCirculants.Pairs


/-! # Padding the jump set to an exact degree -/

@[expose] public section

open Finset TruthMines.Results.CirculantBases TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open Filter
open scoped Classical

namespace TruthMines.Results.UndirectedCirculants

variable {n d : ℕ} [NeZero n]

private def positive (n : ℕ) [NeZero n] : Finset (ZMod n) :=
  univ.filter fun x => x.val < (-x).val

private def pairs (S : Finset (ZMod n)) := S ∪ S.image Neg.neg

omit [NeZero n] in
private lemma symm (S : Finset (ZMod n)) {x : ZMod n} (hx : x ∈ pairs S) :
    -x ∈ pairs S := by
  rcases mem_union.mp hx with h | h
  · exact mem_union_right _ (mem_image_of_mem _ h)
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    rw [neg_neg]
    exact mem_union_left _ hy

private lemma strict {S : Finset (ZMod n)} (hs : S ⊆ positive n) {x : ZMod n} (hx : x ∈ S) :
    x.val < (-x).val := (mem_filter.mp (hs hx)).2

private lemma card_pairs (S : Finset (ZMod n)) (hs : S ⊆ positive n) :
    (pairs S).card = 2 * S.card := by
  have hd : Disjoint S (S.image Neg.neg) := by
    refine disjoint_left.mpr ?_
    intro x hx hh
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hh
    have := strict hs hx
    rw [neg_neg] at this
    exact (strict hs hy).not_ge this.le
  rw [pairs, card_union_of_disjoint hd, card_image_of_injective _ neg_injective, two_mul]

private lemma nonfixed {S : Finset (ZMod n)} (hs : S ⊆ positive n) {x : ZMod n}
    (hx : x ∈ pairs S) : -x ≠ x := by
  intro he
  rcases mem_union.mp hx with h | h
  · have := strict hs h
    rw [he] at this
    exact lt_irrefl _ this
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    have := strict hs hy
    rw [neg_neg] at he
    exact this.ne (congrArg ZMod.val he)

private def side (x : ZMod n) := if x.val < (-x).val then x else -x

private lemma side_pos {x : ZMod n} (hx : -x ≠ x) : side x ∈ positive n := by
  have h : (-x).val ≠ x.val := (ZMod.val_injective n).ne hx
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  unfold side
  split
  · assumption
  · rw [neg_neg]; omega

omit [NeZero n] in
private lemma side_mem {S : Finset (ZMod n)} {x : ZMod n} (h : side x ∈ S) :
    x ∈ pairs S := by
  unfold side at h
  split at h
  · exact mem_union_left _ h
  · exact mem_union_right _ (mem_image.mpr ⟨-x,h,neg_neg _⟩)

private lemma room : n ≤ 2*(positive n).card + 2 := by
  have hs : univ ⊆ pairs (positive n) ∪ {0, ((n/2 : ℕ) : ZMod n)} := by
    intro x _
    by_cases h : -x = x
    · exact mem_union_right _ (by simpa only [mem_insert, mem_singleton] using antipode h)
    · exact mem_union_left _ (side_mem (side_pos h))
  have := (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_le_two _))
  rwa [card_univ, ZMod.card, card_pairs _ (Subset.refl _)] at this

theorem pad {I : Type} [Fintype I] (b : I → ZMod n) (hb : ∀ i, -b i ≠ b i)
    (hd : 2 * Fintype.card I ≤ d) (he : 2 ∣ n) (hn : d+2 ≤ n) :
    ∃ S : Finset (ZMod n), 0 ∈ S ∧ S.card = d+1 ∧ (∀ x ∈ S, -x ∈ S) ∧ ∀ i, b i ∈ S := by
  let T := univ.image (side ∘ b)
  have ht : T ⊆ positive n := image_subset_iff.mpr fun i _ => side_pos (hb i)
  have hc : T.card ≤ Fintype.card I := card_image_le.trans (card_univ.le)
  obtain ⟨A,hA,hp,hcard⟩ := exists_subsuperset_card_eq (n := d/2) ht (by omega)
    (by have := room (n := n); omega)
  let S := insert 0 (pairs A)
  have h0 : (0 : ZMod n) ∉ pairs A := fun h => nonfixed hp h neg_zero
  have hs : S.card = 2*(d/2)+1 := by
    unfold S
    rw [card_insert_of_notMem h0, card_pairs A hp, hcard]
  have hsym (x) (hx : x ∈ S) : -x ∈ S := by
    rcases mem_insert.mp hx with rfl | h
    · simp [S]
    · exact mem_insert_of_mem (symm A h)
  have hmem (i) : b i ∈ S :=
    mem_insert_of_mem (side_mem (hA (mem_image_of_mem (side ∘ b) (mem_univ i))))
  by_cases h : 2 ∣ d
  · exact ⟨S, mem_insert_self .., by omega, hsym, hmem⟩
  let u : ZMod n := ((n/2 : ℕ) : ZMod n)
  have hu : u.val = n/2 := ZMod.val_natCast_of_lt (by omega)
  have hu0 : u ≠ 0 := (ZMod.val_eq_zero u).not.mp (by omega)
  have huu : -u = u := (ZMod.neg_eq_self_iff _).mpr (.inr (by omega))
  have hun : u ∉ S := fun h => (mem_insert.mp h).elim hu0 (fun h => nonfixed hp h huu)
  refine ⟨insert u S, mem_insert_of_mem (mem_insert_self ..), ?_, ?_,
    fun i => mem_insert_of_mem (hmem i)⟩
  · rw [card_insert_of_notMem hun]; omega
  · intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_insert.mpr (.inl huu)
    · exact mem_insert_of_mem (hsym x hx)

end TruthMines.Results.UndirectedCirculants
