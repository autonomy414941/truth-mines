-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Outer

/-!
# Length-indexed oracle addresses and bounded access

Keys are binary words with their lengths. A raw row at parameter n occupies
addresses of total length 2n+1. A code consists of a key of length s, the
choice of one of two slots, and a location in that slot. The allocated length
is (s+10)^2. Natural locations past the allocated range always read as zero.
These structured addresses permit the use of length bounds without a parser.
-/

@[expose] public section
namespace TruthMines.BooleanOracle.Oracle
open Switch
noncomputable section

abbrev Key := Σ s : ℕ, Cube (Fin s)
abbrev Room := (Σ n : ℕ, Row n) ⊕ (Key × Bool)
abbrev Point := Room × ℕ
abbrev Table := Cube Point
abbrev Query := Point ⊕ Key

def raw (n : ℕ) (i : Row n) : Room := .inl ⟨n,i⟩
def slot (z : Key) (q : Bool) : Room := .inr (z,q)

def pad (s : ℕ) := (s+10)^2

def height : Room → ℕ
  | .inl ⟨n,_⟩ => 2*n+1
  | .inr (z,_) => pad z.1

def capacity : Room → ℕ
  | .inl ⟨n,_⟩ => if n = 0 then 0 else 2^n
  | .inr (z,_) => 2^(pad z.1 - 2*z.1 - 3)

def length : Query → ℕ
  | .inl x => height x.1
  | .inr z => z.1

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

def Agree (t : ℕ) (A B : Table) : Prop := ∀ a : Point, height a.1 ≤ t → A a = B a

def Bounded {V : Type} (t : ℕ) (f : Cube Query → V) : Prop :=
  ∀ u v, (∀ a : Query, length a ≤ t → u a = v a) → f u = f v

lemma Agree.refl (A : Table) (t : ℕ) : Agree t A A := fun _ _ ↦ rfl
lemma Agree.symm {A B : Table} {t : ℕ} (h : Agree t A B) : Agree t B A :=
  fun a ha ↦ (h a ha).symm
lemma Agree.trans {A B C : Table} {t : ℕ} (h : Agree t A B) (g : Agree t B C) :
    Agree t A C := fun a ha ↦ (h a ha).trans (g a ha)
lemma Agree.down {A B : Table} {t m : ℕ} (h : Agree t A B) (hm : m ≤ t) :
    Agree m A B := fun a ha ↦ h a (ha.trans hm)

/-- The two families may be chosen arbitrarily subject to the local
certificate and length conditions. The intended examples are bounded
nondeterministic acceptance and bounded deterministic header computations. -/
structure Library where
  check : Key → Table → Bool
  head : Key → Cube Query → Bool
  positive : ∀ z, PositiveQuery z.1 (check z)
  full : ∀ z, FullQuery z.1 (head z)
  check_dep : ∀ z A B, Agree z.1 A B → check z A = check z B
  head_dep : ∀ z, Bounded z.1 (head z)

namespace Library
variable (P : Library)

def see (A : Table) : Cube Query := augment P.check A

def answer (z : Key) (A : Table) := P.head z (P.see A)

lemma see_eq {t : ℕ} {A B : Table} (h : Agree t A B) (a : Query) (ha : length a ≤ t) :
    P.see A a = P.see B a := by
  cases a with
  | inl x => exact h x ha
  | inr z => exact P.check_dep z A B (h.down ha)

lemma answer_eq {A B : Table} {z : Key} (h : Agree z.1 A B) :
    P.answer z A = P.answer z B := P.head_dep z _ _ (P.see_eq h)

end Library

def Occupied (A : Table) (b : Room) : Prop := ∃ l, A (b,l) = true

def Orderly (A : Table) (b : Room) : Prop :=
  (∀ l, A (b,l) = true → l < capacity b) ∧
  ∀ l m, A (b,l) = true → A (b,m) = true → l = m

def Missing (A : Table) (n : ℕ) (i : Row n) : Prop :=
  ∀ j : Row n, Occupied A (raw n j) ↔ j ≠ i

def Decodes (P : Library) (A : Table) (z : Key) : Prop :=
  P.answer z A = true ↔ Occupied A (slot z false) ∧ ¬ Occupied A (slot z true)

structure Prefix (P : Library) (t : ℕ) (A : Table) : Prop where
  clean : ∀ b, height b ≤ t → Orderly A b
  rows : ∀ n, 1 ≤ n → 2*n+1 ≤ t → ∃ i : Row n, Missing A n i
  codes : ∀ z : Key, pad z.1 ≤ t → Decodes P A z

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
end TruthMines.BooleanOracle.Oracle
