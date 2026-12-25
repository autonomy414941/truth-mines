module

public import TruthMines.Results.BinaryTuza.Deterministic
public import Mathlib.Tactic.Choose

/-!
# Counting the closing copies

The first payment for each column goes to a book which it closes. A second
payment goes to a book with parallel spokes, disjoint from the first class.
-/

@[expose] public section

namespace TruthMines.Results.BinaryTuza.Deterministic

open Finset Geometry Piece
open scoped Classical

variable {α : Type} [DecidableEq α] {n : ℕ} {M : Geometry n α} {F : Family α}

def IsBook : Piece α → Prop
  | single _ => False
  | book _ => True

def Source (M : Geometry n α) : Piece α → Prop
  | single _ => False
  | book b => ∃ z, b.Closes M z

def Needed (M : Geometry n α) (F : Family α) (z : α) : Prop :=
  z ∉ core F ∧ ∃ A, book A ∈ F ∧ A.Closes M z

omit [DecidableEq α] in
private lemma count_witness {ι : Type} {s : Finset ι} {t : Family α}
    (r : ι → Piece α → Prop) (h : ∀ i ∈ s, ∃ g ∈ t, r i g)
    (hu : ∀ i ∈ s, ∀ j ∈ s, ∀ g ∈ t, r i g → r j g → i = j) :
    s.card ≤ t.card := by
  let : Nonempty (Piece α) := ⟨single ∅⟩
  choose! f hf hr using h
  refine card_le_card_of_injOn f (fun i hi => hf i hi) ?_
  intro i hi j hj he
  exact hu i hi j hj _ (hf j hj) (he ▸ hr i hi) (hr j hj)

variable {R : Finset α}

private lemma first_payments (hF : Optimal M detScore F) (hr : ∀ z ∈ R, Needed M F z) :
    (R.image M.col).card ≤ ((F.filter IsBook).filter (Source M)).card := by
  refine count_witness (fun v g => ∃ A, g = book A ∧ ∃ z, A.Closes M z ∧ M.col z = v) ?_ ?_
  · intro v hv
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hv
    obtain ⟨-, A, ha, hc⟩ := hr z hz
    exact ⟨_, mem_filter.mpr ⟨mem_filter.mpr ⟨ha, trivial⟩, ⟨z, hc⟩⟩, A, rfl, z, hc, rfl⟩
  · rintro u - v - g hg ⟨A, rfl, z, hz, rfl⟩ ⟨B, he, w, hw, rfl⟩
    cases he
    have hA : A.Valid M := hF.valid _ (mem_filter.mp (mem_filter.mp hg).1).1
    exact hA.unique hz hw

/-- All indices in a nonsingleton fiber belong to the same book. -/
private lemma repeated (hF : Optimal M detScore F) (hr : ∀ z ∈ R, Needed M F z)
    (v : Point n) (hv : 1 < (R.filter (fun z => M.col z = v)).card) :
    ∃ B, book B ∈ F ∧ ¬Source M (book B) ∧
      (∀ z ∈ R, M.col z = v → z ∈ B.spokes) := by
  obtain ⟨z, hz0, w, hw0, hne⟩ := one_lt_card.mp hv
  obtain ⟨hz, rfl⟩ := mem_filter.mp hz0
  obtain ⟨hw, he⟩ := mem_filter.mp hw0
  obtain ⟨hzn, A, ha, hc⟩ := hr z hz
  obtain ⟨B, hb, hzb, hwb⟩ := parallel_pair hF ha hc hzn (hr w hw).1 he hne
  refine ⟨B, hb, ?_, ?_⟩
  · rintro ⟨t, ht⟩
    have hB : B.Valid M := hF.valid _ hb
    exact hne (hB.inj_spokes ht hzb hwb he.symm)
  · intro x hx ex
    by_cases h : z = x
    · exact h ▸ hzb
    obtain ⟨C, hC, hzc, hxc⟩ := parallel_pair hF ha hc hzn (hr x hx).1 ex h
    have heq := hF.toGood.owner hb hC (B.spokes_sub hzb) (C.spokes_sub hzc)
    cases heq
    exact hxc

private lemma at_most_two (hF : Optimal M detScore F) (hr : ∀ z ∈ R, Needed M F z)
    (v : Point n) : (R.filter (fun z => M.col z = v)).card ≤ 2 := by
  by_cases hv : 1 < (R.filter (fun z => M.col z = v)).card
  · obtain ⟨B, hb, -, h⟩ := repeated hF hr _ hv
    have hB : B.Valid M := hF.valid _ hb
    have aux {s : Finset α} (hp : M.Pair B.base s) :
        (s.filter (fun z => M.col z = v)).card ≤ 1 := by
      refine card_le_one.mpr fun i hi j hj => ?_
      obtain ⟨hi, ei⟩ := mem_filter.mp hi
      obtain ⟨hj, ej⟩ := mem_filter.mp hj
      exact by_contra fun hn => hp.neCol hi hj hn (ei.trans ej.symm)
    have hsub : R.filter (fun z => M.col z = v) ⊆ B.spokes.filter (fun z => M.col z = v) := by
      intro i hi
      obtain ⟨hi, he⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨h _ hi he, he⟩
    apply (card_le_card hsub).trans
    rw [Book.spokes, filter_union]
    exact (card_union_le ..).trans (Nat.add_le_add (aux hB.first) (aux hB.second))
  · omega

private lemma second_payments (hF : Optimal M detScore F) (hr : ∀ z ∈ R, Needed M F z) :
    ((R.image M.col).filter (fun v => 1 < (R.filter (fun z => M.col z = v)).card)).card ≤
      ((F.filter IsBook).filter (fun g => ¬ Source M g)).card := by
  refine count_witness (fun v g => ∃ B, g = book B ∧ ∀ z ∈ R, M.col z = v → z ∈ B.spokes) ?_ ?_
  · intro v hv
    obtain ⟨B, hb, hn, h⟩ := repeated hF hr v (mem_filter.mp hv).2
    exact ⟨_, mem_filter.mpr ⟨mem_filter.mpr ⟨hb, trivial⟩, hn⟩, B, rfl, h⟩
  · rintro u hu v hv g hg ⟨B, rfl, h⟩ ⟨D, he, h'⟩
    cases he
    obtain ⟨z, hz0, w, hw0, hzw⟩ := one_lt_card.mp (mem_filter.mp hu).2
    obtain ⟨x, hx0, y, hy0, hxy⟩ := one_lt_card.mp (mem_filter.mp hv).2
    obtain ⟨hz, rfl⟩ := mem_filter.mp hz0
    obtain ⟨hw, ew⟩ := mem_filter.mp hw0
    obtain ⟨hx, rfl⟩ := mem_filter.mp hx0
    obtain ⟨hy, ey⟩ := mem_filter.mp hy0
    obtain ⟨-, A, ha, haz⟩ := hr z hz
    obtain ⟨-, C, hc, hcx⟩ := hr x hx
    exact two_doubled hF ha (mem_filter.mp (mem_filter.mp hg).1).1 hc haz hcx
      (h _ hz rfl) (h _ hw ew) (h' _ hx rfl) (h' _ hy ey) hzw hxy ew ey

lemma count_needed (hF : Optimal M detScore F) (hr : ∀ z ∈ R, Needed M F z) :
    R.card ≤ (F.filter IsBook).card := by
  let S := R.image M.col
  let m := fun v => (R.filter fun z => M.col z = v).card
  have he : R.card = ∑ v ∈ S, m v :=
    card_eq_sum_card_fiberwise (f := M.col) (fun _ hz => mem_image_of_mem _ hz)
  have hc : (∑ v ∈ S, m v) ≤ ∑ v ∈ S, (1 + if 1 < m v then 1 else 0) := by
    refine sum_le_sum fun v _ => ?_
    have hl : m v ≤ 2 := at_most_two hF hr v
    split <;> omega
  rw [sum_add_distrib, sum_boole, sum_const_nat (fun _ _ => rfl), mul_one, Nat.cast_id] at hc
  rw [he, ← card_filter_add_card_filter_not (s := F.filter IsBook) (Source M)]
  exact hc.trans (Nat.add_le_add (first_payments hF hr) (second_payments hF hr))

lemma core_size (hF : Good M F) :
    (core F).card + (F.filter IsBook).card + (∑ g ∈ F, detScore g) ≤ 7 * F.card := by
  rw [card_filter]
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (card_biUnion_le (t := Piece.fixed)
    (s := F)) _) _)
  rw [← sum_add_distrib, ← sum_add_distrib, mul_comm 7]
  apply le_of_eq
  apply sum_const_nat
  intro g hg
  cases g with
  | single t =>
    have ht : M.Line t := hF.valid _ hg
    simp [Piece.fixed, IsBook, ht.card, detScore]
  | book B => simp [Piece.fixed, IsBook, detScore]

lemma cover [Fintype α] (hF : Optimal M detScore F) :
    ∃ D, M.Covers D ∧ D.card + (∑ g ∈ F, detScore g) ≤ 7 * F.card := by
  let R := univ.filter (Needed M F)
  have hr : ∀ z ∈ R, Needed M F z := fun _ h => (mem_filter.mp h).2
  refine ⟨core F ∪ R, ?_, ?_⟩
  · intro t ht hd
    obtain ⟨hd, hd'⟩ := disjoint_union_right.mp hd
    obtain ⟨z, hz, he⟩ := residual hF ht hd
    exact disjoint_left.mp hd' hz (mem_filter.mpr
      ⟨mem_univ _, disjoint_left.mp hd hz, he⟩)
  · have hc := (card_union_le (core F) R).trans (Nat.add_le_add_left (count_needed hF hr) _)
    exact (Nat.add_le_add_right hc _).trans (core_size hF.toGood)

end TruthMines.Results.BinaryTuza.Deterministic
