-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Alphabet

/-!
# Extending a legal prefix without diagonalizing

Fill a new length with a default empty row and the reference code states.
Only the already fixed prefix is read in computing the new code bits.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle.Oracle
open Switch
noncomputable section
variable {P : Library} {t m : ℕ} {A : Table}

def emptyRow (n : ℕ) : Row n := (false,fun _ ↦ false)

def defaults (P : Library) (A : Table) : Room → Bool
  | .inl ⟨n,i⟩ => if n = 0 then false else decide (i ≠ emptyRow n)
  | .inr (z,q) => refSlot (P.answer z A) q

def addLength (P : Library) (t : ℕ) (A : Table) : Table :=
  fun p ↦ if height p.1 ≤ t then A p else defaults P A p.1 && decide (p.2 = 0)

lemma added (P : Library) (t : ℕ) (A : Table) : Agree t A (addLength P t A) :=
  fun a ha ↦ by simp [addLength,ha]

lemma defaults_space {b : Room} (h : defaults P A b = true) : 0 < capacity b := by
  rcases b with ⟨n,i⟩ | ⟨z,q⟩
  · by_cases hn : n = 0
    · simp [defaults,hn] at h
    · simp [capacity,hn]
  · simp only [capacity]; positivity

lemma added_clean (P : Library) (A : Table) {b : Room} (h : t < height b) :
    Orderly (addLength P t A) b := by
  have he (l : ℕ) (hl : addLength P t A (b,l) = true) :
      defaults P A b = true ∧ l = 0 := by simpa [addLength,not_le.mpr h] using hl
  constructor
  · intro l hl
    obtain ⟨hb,rfl⟩ := he l hl
    exact defaults_space hb
  · intro l m hl hm
    exact (he l hl).2.trans (he m hm).2.symm

lemma added_occupied (P : Library) (A : Table) {b : Room} (h : t < height b) :
    Occupied (addLength P t A) b ↔ defaults P A b = true := by
  simp [Occupied,addLength,not_le.mpr h]

lemma Prefix.zero (P : Library) (A : Table) : Prefix P 0 A := by
  refine ⟨fun b hb ↦ False.elim (not_le.mpr (height_pos b) hb),
    fun _ _ h ↦ by omega,fun z hz ↦ False.elim ?_⟩
  have h := pad_gt z.1
  omega

lemma Prefix.next (h : Prefix P t A) : Prefix P (t+1) (addLength P t A) := by
  have h0 := (added P t A).prefix h
  constructor
  · intro b _
    by_cases hb : height b ≤ t
    · exact h0.clean b hb
    · exact added_clean P A (lt_of_not_ge hb)
  · intro n hn _
    by_cases hb : 2*n+1 ≤ t
    · exact h0.rows n hn hb
    refine ⟨emptyRow n,fun j ↦ ?_⟩
    rw [added_occupied P A (b := raw n j) (lt_of_not_ge hb)]
    simp [defaults,raw,show n ≠ 0 by omega]
  · intro z hz
    by_cases hb : pad z.1 ≤ t
    · exact h0.codes z hb
    have he : P.answer z A = P.answer z (addLength P t A) :=
      P.answer_eq ((added P t A).down (by have := pad_gt z.1; omega))
    unfold Decodes
    rw [← he, added_occupied P A (b := slot z false) (lt_of_not_ge hb),
      added_occupied P A (b := slot z true) (lt_of_not_ge hb)]
    have hc := congrArg (fun b ↦ b = true) (reference_decodes (P.answer z A))
    simpa only [slot,defaults,Bool.and_eq_true,Bool.not_eq_true,Bool.not_eq_true'] using
      (Iff.of_eq hc.symm)

theorem Prefix.extend (h : Prefix P t A) (hm : t ≤ m) :
    ∃ B : Table, Prefix P m B ∧ Agree t A B := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨A,h,.refl _ _⟩
  | succ m hm ih =>
    obtain ⟨B,hb,he⟩ := ih
    exact ⟨_,hb.next,he.trans ((added P m B).down hm)⟩

lemma Prefix.down (h : Prefix P t A) (hm : m ≤ t) : Prefix P m A :=
  ⟨fun b hb ↦ h.clean b (hb.trans hm),fun n hn hb ↦ h.rows n hn (hb.trans hm),
   fun z hz ↦ h.codes z (hz.trans hm)⟩

end
end TruthMines.Results.BooleanOracle.Oracle
