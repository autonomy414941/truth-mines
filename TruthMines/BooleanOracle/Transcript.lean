-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Stack
public import TruthMines.BooleanOracle.Binary

/-!
# Actual transcripts of a binary program

On a fixed tape of guesses or coins, at most t oracle answers force the
entire configuration reached at time t. Every asked word has length bounded
by the size of the input plus t. This argument allows adaptive queries.
-/

@[expose] public section
namespace TruthMines.BooleanOracle.Oracle.Stack
open Finset Switch
noncomputable section

variable {U : Type} {r : Cube U → Replies} {t : ℕ}

theorem transcript (h : ∀ b w, FullQuery 1 (fun u ↦ r u b w))
    (z x : Key) (c : Tape) (t : ℕ) (u : Cube U) :
    ∃ s : Finset U, s.card ≤ t ∧ ∀ v, (∀ i ∈ s, u i = v i) →
      run (r u) z x c t = run (r v) z x c t := by
  classical
  induction t with
  | zero => exact ⟨∅,le_rfl,fun _ _ ↦ rfl⟩
  | succ t ih =>
    obtain ⟨s,hs,he⟩ := ih
    let a := run (r u) z x c t
    let l := fetch z a.pc
    obtain ⟨q,hq,hf⟩ := h (decide (l.op = 8)) (word (a.mem l.reg)) u
    refine ⟨s ∪ q,(card_union_le _ _).trans (Nat.add_le_add hs hq),fun v hv ↦ ?_⟩
    rw [run,run,← he v fun i hi ↦ hv i (mem_union_left _ hi)]
    exact congrArg (advance l a (c t)) (hf v (fun i hi ↦ hv i (mem_union_right _ hi)))

theorem tape_full (h : ∀ b w, FullQuery 1 (fun u ↦ r u b w))
    (z x : Key) (c : Tape) (t : ℕ) : FullQuery t (fun u ↦ acceptsAt (r u) z x c t) := by
  intro u
  obtain ⟨s,hs,he⟩ := transcript h z x c t u
  refine ⟨s,hs,fun v hv ↦ ?_⟩
  dsimp only [acceptsAt]
  rw [he v hv]

def direct (A : Table) (_ : Bool) (x : Key) := readBit A x

def nested (u : Cube Query) (b : Bool) (x : Key) :=
  if b then u (.inr x) else readBit (fun p ↦ u (.inl p)) x

lemma single (w : Key) : FullQuery 1 (fun A ↦ readBit A w) := by
  unfold readBit
  cases h : address w with
  | none => exact full_const (b := false) _ (fun _ ↦ rfl)
  | some p => exact projection p

lemma direct_full (b : Bool) (w : Key) : FullQuery 1 (fun A ↦ direct A b w) :=
  single w

lemma nested_full (b : Bool) (w : Key) : FullQuery 1 (fun u ↦ nested u b w) := by
  cases b
  · exact (single w).wire Sum.inl
  · exact projection _

lemma read_eq {A B : Table} (h : Agree t A B) (w : Key) (hw : w.1 ≤ t) :
    readBit A w = readBit B w := by
  unfold readBit
  cases e : address w with
  | none => rfl
  | some p => exact h p ((address_height e).le.trans hw)

lemma tape_dep {m : ℕ} {x : Key} {c : Tape} (ht : x.1+t ≤ m)
    (a : Key) : Bounded m (fun u ↦ acceptsAt (nested u) a x c t) := by
  intro u v h
  have he (b : Bool) (w : Key) (hw : w.1 ≤ x.1+t) : nested u b w = nested v b w := by
    cases b with
    | false =>
      exact read_eq (A := fun p ↦ u (.inl p)) (B := fun p ↦ v (.inl p))
        (t := m) (fun p hp ↦ h (.inl p) hp) w (hw.trans ht)
    | true => exact h (.inr w) (hw.trans ht)
  dsimp only [acceptsAt]
  rw [stable he]

def tape (a : Block t) : Tape := fun i ↦ if h : i < t then a ⟨i,h⟩ else false

def nondet (z x : Key) (t : ℕ) (A : Table) : Bool :=
  @decide (∃ a : Block t, acceptsAt (direct A) z x (tape a) t = true) (Classical.propDecidable _)

lemma nondet_iff {A : Table} {z x : Key} :
    nondet z x t A = true ↔ ∃ a : Block t, acceptsAt (direct A) z x (tape a) t = true := by
  exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))

lemma nondet_positive (z x : Key) (t : ℕ) : PositiveQuery t (nondet z x t) := by
  intro A h
  obtain ⟨a,ha⟩ := nondet_iff.mp h
  obtain ⟨s,hs,he⟩ := tape_full direct_full z x (tape a) t A
  refine ⟨s,hs,fun B hb ↦ h.trans (Eq.symm ?_)⟩
  exact nondet_iff.mpr ⟨a,(he B hb).symm.trans ha⟩

lemma nondet_eq {A B : Table} {m : ℕ} (h : Agree m A B) (z x : Key) (ht : x.1+t ≤ m) :
    nondet z x t A = nondet z x t B := by
  have he (b : Bool) (w : Key) (hw : w.1 ≤ x.1+t) : direct A b w = direct B b w :=
    read_eq h w (hw.trans ht)
  apply Bool.eq_iff_iff.mpr
  simp only [nondet_iff,acceptsAt,stable he]

end
end TruthMines.BooleanOracle.Oracle.Stack
