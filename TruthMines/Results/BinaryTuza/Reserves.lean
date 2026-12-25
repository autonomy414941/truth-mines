module

public import TruthMines.Results.BinaryTuza.Deterministic
public import Mathlib.Tactic.Choose

/-!
# Reserving the unused closings

Choose a single representative book for each unused closing. The representative
may now use six elements and need not pay its spine unconditionally. Any one
element of these six can be avoided at the cost of dropping a page.
-/

@[expose] public section

namespace TruthMines.Results.BinaryTuza

open Finset Geometry Piece
open scoped Classical

variable {α : Type} [DecidableEq α] {n : ℕ} {M : Geometry n α} {F : Family α}

def occupied (F : Family α) := F.biUnion Piece.support

/-- A book, with or without a reserved closing. The last two arguments are
its region and the elements that must be paid for unconditionally. -/
inductive Region (M : Geometry n α) (B : Book α) : Finset α → Finset α → Prop
  | plain : Region M B B.support {B.base}
  | extended (z : α) (hz : B.Closes M z) : Region M B (insert z B.support) ∅

structure Layout (M : Geometry n α) (F : Family α) where
  region : Piece α → Finset α
  due : Piece α → Finset α
  sep : (F : Set (Piece α)).PairwiseDisjoint region
  single_eq : ∀ s, single s ∈ F → region (single s) = s ∧ due (single s) = ∅
  book_eq : ∀ B, book B ∈ F → Region M B (region (book B)) (due (book B))
  full : ∀ B, book B ∈ F → ∀ z, B.Closes M z → z ∈ F.biUnion region

namespace Layout

variable {B : Book α} {z w : α}

lemma support_mem (hg : book B ∈ F) (hx : z ∈ B.support) : z ∈ occupied F :=
  mem_biUnion.mpr ⟨_, hg, hx⟩

private lemma no_split (hF : Optimal M cutScore F) (hb : book B ∈ F)
    (hu : Fits M cutScore (B.spokes ∪ {z, w}) (5 + 5))
    (hz : z = B.base ∨ z ∉ occupied F) (hw : w ∉ occupied F) : False := by
  have he : 5 + 5 ≤ ({book B} : Family α).sum cutScore := by
    refine hF.exchange (singleton_subset_iff.mpr hb) hu fun g hg hn => ?_
    have hd : Disjoint B.support g.support := hF.sep hb hg
      (by rintro rfl; exact hn (mem_singleton_self _))
    refine disjoint_union_left.mpr ⟨hd.mono_left B.spokes_sub, disjoint_left.mpr ?_⟩
    intro i hi hi'
    have ho : i ∈ occupied F := mem_biUnion.mpr ⟨_, hg, hi'⟩
    simp only [mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl
    · exact hz.elim (fun h => disjoint_left.mp hd (h.symm ▸ B.mem_base) hi') (· ho)
    · exact hw ho
  simp [cutScore] at he

lemma no_spare_pivot (hF : Optimal M cutScore F) (hb : book B ∈ F)
    (hz : z ∉ occupied F) (he : M.col z = M.col B.base) : False := by
  have hB : B.Valid M := hF.valid _ hb
  have hn : B.base ≠ z := fun eq => hz (eq ▸ support_mem hb B.mem_base)
  exact no_split hF hb (hB.split rfl he hn cutScore 5 (fun _ => rfl)) (Or.inl rfl) hz

private lemma unique_spare (hF : Optimal M cutScore F) (hb : book B ∈ F)
    (hz : z ∉ occupied F) (hw : w ∉ occupied F) (hzc : B.Closes M z) (hwc : B.Closes M w) :
    z = w := by
  by_contra hn
  have hB : B.Valid M := hF.valid _ hb
  exact no_split hF hb (hB.split_closing hzc (hB.unique hwc hzc) hn cutScore 5
    (fun _ => rfl)) (Or.inr hz) hw

lemma exists_layout [Fintype α] (hF : Optimal M cutScore F) : Nonempty (Layout M F) := by
  let R := univ.filter (fun z => z ∉ occupied F ∧ ∃ B, book B ∈ F ∧ B.Closes M z)
  have ex : ∀ z ∈ R, ∃ g ∈ F, ∃ B, g = book B ∧ B.Closes M z := by
    intro z hz
    obtain ⟨B, hb, hc⟩ := (mem_filter.mp hz).2.2
    exact ⟨_, hb, B, rfl, hc⟩
  let : Nonempty (Piece α) := ⟨single ∅⟩
  choose! owner mem_owner close_owner using ex
  let extra := fun g => R.filter (fun z => owner z = g)
  let r := fun g => extra g ∪ g.support
  let d : Piece α → Finset α := fun g => if (extra g).Nonempty then ∅ else
    match g with
    | single _ => ∅
    | book b => {b.base}
  have fresh : ∀ z ∈ R, z ∉ occupied F := fun _ h => (mem_filter.mp h).2.1
  have inc : ∀ x ∈ occupied F, x ∈ F.biUnion r := by
    intro x hx
    obtain ⟨g, hg, hi⟩ := mem_biUnion.mp hx
    exact mem_biUnion.mpr ⟨g, hg, mem_union_right _ hi⟩
  have sep : (F : Set (Piece α)).PairwiseDisjoint r := by
    intro i hi j hj ne
    refine disjoint_left.mpr fun x hx hx' => ?_
    rcases mem_union.mp hx with ha | ha <;> rcases mem_union.mp hx' with hb | hb
    · exact ne ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
    · exact fresh _ (mem_filter.mp ha).1 (mem_biUnion.mpr ⟨j, hj, hb⟩)
    · exact fresh _ (mem_filter.mp hb).1 (mem_biUnion.mpr ⟨i, hi, ha⟩)
    · exact ne (hF.toGood.owner hi hj ha hb)
  refine ⟨r, d, sep, ?_, ?_, ?_⟩
  · intro s _
    have hem : extra (single s) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun i hi => ?_
      obtain ⟨hi, he⟩ := mem_filter.mp hi
      obtain ⟨B, he', -⟩ := close_owner i hi
      cases he.symm.trans he'
    simp [r, d, hem, Piece.support]
  · intro b hb
    have hc : ∀ i ∈ extra (book b), b.Closes M i := by
      intro i hi
      obtain ⟨hi, he⟩ := mem_filter.mp hi
      obtain ⟨B, he', hi'⟩ := close_owner i hi
      cases he.symm.trans he'
      exact hi'
    by_cases hn : (extra (book b)).Nonempty
    · obtain ⟨i, hi⟩ := hn
      have he : extra (book b) = {i} := by
        ext j
        rw [mem_singleton]
        refine ⟨fun hj => unique_spare hF hb (fresh _ (mem_filter.mp hj).1)
          (fresh _ (mem_filter.mp hi).1) (hc j hj) (hc i hi), ?_⟩
        rintro rfl
        exact hi
      simpa [r, d, he, Piece.support] using Region.extended (M := M) (B := b) i (hc i hi)
    · have he := not_nonempty_iff_eq_empty.mp hn
      simpa [r, d, he, Piece.support] using Region.plain (M := M) (B := b)
  · intro B hb z hz
    by_cases he : z ∈ occupied F
    · exact inc z he
    have hr : z ∈ R := mem_filter.mpr ⟨mem_univ _, he, B, hb, hz⟩
    exact mem_biUnion.mpr ⟨_, mem_owner z hr, mem_union_left _ (mem_filter.mpr ⟨hr, rfl⟩)⟩

variable (L : Layout M F)

def used : Finset α := F.biUnion L.region
def fixed : Finset α := F.biUnion L.due

lemma sub {g : Piece α} (hg : g ∈ F) : g.support ⊆ L.region g := by
  cases g with
  | single s => rw [(L.single_eq _ hg).1]; exact Subset.rfl
  | book b =>
    change b.support ⊆ _
    generalize hr : L.region (book b) = t
    have hb := L.book_eq _ hg
    rw [hr] at hb
    generalize L.due (book b) = d at hb
    cases hb with
    | plain => exact Subset.rfl
    | extended z _ => exact subset_insert ..

lemma mem_used {g : Piece α} (hg : g ∈ F) (hz : z ∈ L.region g) : z ∈ L.used :=
  mem_biUnion.mpr ⟨g, hg, hz⟩

lemma occupied_sub : occupied F ⊆ L.used := by
  intro i hi
  obtain ⟨g, hg, hx⟩ := mem_biUnion.mp hi
  exact L.mem_used hg (L.sub hg hx)

lemma mem_single {s : Finset α} (hs : single s ∈ F) (hz : z ∈ s) : z ∈ L.used :=
  L.mem_used hs (L.sub hs hz)

lemma mem_fixed {g : Piece α} (hg : g ∈ F) (hz : z ∈ L.due g) : z ∈ L.fixed :=
  mem_biUnion.mpr ⟨_, hg, hz⟩

end Layout

lemma Region.avoid {B : Book α} {r d : Finset α} {x : α}
    (h : Region M B r d) (hb : B.Valid M) (hx : x ∉ d) :
    ∃ t, M.Line t ∧ t ⊆ r ∧ x ∉ t := by
  by_cases he : x = B.base
  · subst x
    cases h with
    | plain => exact (hx (mem_singleton_self _)).elim
    | extended z hz =>
      obtain ⟨C, hc, hbase, hs⟩ := hb.rotate hz
      have hn : B.base ∉ C.support := by
        rw [Book.support, hbase, hs]
        simp [hb.base_notMem, show B.base ≠ z from fun e => hz.1 (congrArg _ e.symm)]
      refine ⟨_, hc.first.line, C.left_sub.trans ?_, fun h => hn (C.left_sub h)⟩
      rw [Book.support, hbase, hs]
      exact insert_subset_insert _ B.spokes_sub
  · obtain ⟨t, ht, hsub, hn⟩ := hb.avoid he
    refine ⟨t, ht, hsub.trans ?_, hn⟩
    cases h with
    | plain => exact Subset.rfl
    | extended _ _ => exact subset_insert ..

end TruthMines.Results.BinaryTuza
