-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Outer

/-!
# Length-indexed oracle addresses and bounded access

Keys are binary words with their lengths. A raw row at parameter n occupies
addresses of total length 2n+1. A code consists of a key of length s, the
choice of one of two slots, and a location in that slot. The allocated length
is (s+10)^2. Natural locations past the allocated range always read as zero.
These structured addresses permit the use of length bounds without a parser.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle.Oracle
open Switch
noncomputable section


@[simp] lemma height_raw (n : ℕ) (i : Row n) : height (raw n i) = 2*n+1 := rfl
@[simp] lemma height_slot (z : Key) (q : Bool) : height (slot z q) = pad z.1 := rfl

lemma pad_gt (s : ℕ) : s < pad s := by unfold pad; nlinarith

lemma slot_fits (s : ℕ) : pad s / 2 ≤ pad s - 2*s - 3 := by
  have h : 4*s+6 ≤ pad s := by unfold pad; nlinarith
  omega

lemma height_pos (b : Room) : 0 < height b := by
  rcases b with ⟨n,i⟩|⟨z,q⟩
  · exact Nat.succ_pos _
  · exact lt_of_le_of_lt (Nat.zero_le _) (pad_gt _)


lemma Agree.refl (A : Table) (t : ℕ) : Agree t A A := fun _ _ ↦ rfl
lemma Agree.symm {A B : Table} {t : ℕ} (h : Agree t A B) : Agree t B A :=
  fun a ha ↦ (h a ha).symm
lemma Agree.trans {A B C : Table} {t : ℕ} (h : Agree t A B) (g : Agree t B C) :
    Agree t A C := fun a ha ↦ (h a ha).trans (g a ha)
lemma Agree.down {A B : Table} {t m : ℕ} (h : Agree t A B) (hm : m ≤ t) :
    Agree m A B := fun a ha ↦ h a (ha.trans hm)


namespace Library
variable (P : Library)


lemma see_eq {t : ℕ} {A B : Table} (h : Agree t A B) (a : Query) (ha : length a ≤ t) :
    P.see A a = P.see B a := by
  cases a with
  | inl x => exact h x ha
  | inr z => exact P.check_dep z A B (h.down ha)

lemma answer_eq {A B : Table} {z : Key} (h : Agree z.1 A B) :
    P.answer z A = P.answer z B := P.head_dep z _ _ (P.see_eq h)

end Library


variable {P : Library} {t : ℕ} {A B : Table}

lemma Agree.occupied (h : Agree t A B) {b : Room} (hb : height b ≤ t) :
    Occupied A b ↔ Occupied B b := by
  unfold Occupied
  exact exists_congr fun l ↦ by rw [h (b,l) hb]

lemma Agree.orderly (h : Agree t A B) {b : Room} (hb : height b ≤ t)
    (ha : Orderly A b) : Orderly B b := by
  constructor
  · intro l hl; exact ha.1 l ((h (b,l) hb).trans hl)
  · intro l m hl hm; exact ha.2 l m ((h (b,l) hb).trans hl) ((h (b,m) hb).trans hm)

lemma Agree.missing (h : Agree t A B) {n : ℕ} {i : Row n} (hn : 2*n+1 ≤ t)
    (ha : Missing A n i) : Missing B n i :=
  fun j ↦ (h.occupied (b := raw n j) hn).symm.trans (ha j)

lemma Agree.decodes (h : Agree t A B) {z : Key} (hz : pad z.1 ≤ t)
    (ha : Decodes P A z) : Decodes P B z := by
  unfold Decodes at *
  rw [← P.answer_eq (h.down ((pad_gt z.1).le.trans hz)),
    ← h.occupied (b := slot z false) hz, ← h.occupied (b := slot z true) hz]
  exact ha

lemma Agree.prefix (h : Agree t A B) (ha : Prefix P t A) : Prefix P t B := by
  refine ⟨fun b hb ↦ h.orderly hb (ha.clean b hb), ?_,fun z hz ↦ h.decodes hz (ha.codes z hz)⟩
  intro n hn ht
  obtain ⟨i,hi⟩ := ha.rows n hn ht
  exact ⟨i,h.missing ht hi⟩

end
end TruthMines.Results.BooleanOracle.Oracle
