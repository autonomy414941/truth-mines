module

public import TruthMines.Results.AgreementExtraction.Protocol

/-!
# The six kinds of atomic steps
-/

@[expose] public noncomputable section

namespace TruthMines.Results.AgreementExtraction

open scoped Classical
open Finset Function

open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems

variable {P V I D : Type} {f : Table P V} {t : Test P V I} {w : W f I D}

inductive Move [Fintype I] (t : Test P V I) (w : W f I D) (p : I) : W f I D → Prop
  | post {d} : w.pc p = .start d →
      Move t w p (write w p (some d) (if p ∈ t.active then .ready d else .win d))
  | get {d} : w.pc p = .ready d → Move t w p (issue w p (t.call p)
      (if f (w.mem.cells ()) (t.call p) = f t.init (t.call p) then .win d else .withdraw d))
  | drop {d} : w.pc p = .withdraw d → Move t w p (write w p none (.seek d univ.toList))
  | found {d q qs e} : w.pc p = .seek d (q :: qs) → w.mem.regs q = some e →
      Move t w p (advance w p (.copy q e))
  | pass {d q qs} : w.pc p = .seek d (q :: qs) → w.mem.regs q = none →
      Move t w p (advance w p (.seek d qs))
  | stop {d} : w.pc p = .win d ∨ (∃ i, w.pc p = .copy i d) ∨ w.pc p = .seek d [] →
      Move t w p w

theorem moves [Fintype I] (t : Test P V I) (w : W f I D) (p : I) :
    Move t w p ((algorithm f t D).step w p) := by
  cases h : w.pc p with
  | start d => rw [publish f t h]; exact .post h
  | ready d => rw [query f t h]; exact .get h
  | withdraw d => rw [clear f t h]; exact .drop h
  | seek d xs =>
    cases xs with
    | nil =>
      have he := Or.inr (Or.inr h) (a := w.pc p = .win d) (b := (∃ i, w.pc p = .copy i d) ∨ _)
      rw [halt f t he]; exact .stop he
    | cons q qs =>
      cases r : w.mem.regs q with
      | none => rw [skip f t h r]; exact .pass h r
      | some e => rw [success f t h r]; exact .found h r
  | win d => rw [halt f t (.inl h)]; exact .stop (.inl h)
  | copy q d => rw [halt f t (.inr (.inl ⟨q,h⟩))]; exact .stop (.inr (.inl ⟨q,h⟩))

variable [Fintype I] {p q : I} {y : W f I D}

theorem Move.pc (a : Move t w p y) (ne : q ≠ p) : y.pc q = w.pc q := by
  cases a <;> simp [advance,issue,write,ne]

theorem Move.reg (a : Move t w p y) (ne : q ≠ p) : y.mem.regs q = w.mem.regs q := by
  cases a <;> simp [advance,issue,write,ne]

theorem done {d : D} :
    (algorithm f t D).Decided w p d ↔
      w.pc p = .win d ∨ (∃ i, w.pc p = .copy i d) ∨ w.pc p = .seek d [] := by
  cases h : w.pc p with
  | seek e xs => cases xs <;> simp [System.Decided,algorithm,h]
  | _ => simp [System.Decided,algorithm,h]

end TruthMines.Results.AgreementExtraction
