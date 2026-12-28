module

public import TruthMines.Results.SwapUpper.Debt

/-!
# Accuracy at the final flag test

Positions outside the remaining list have been collected already.
A change at one of those positions creates a notification debt.
Once that debt disappears the scan has been marked dirty or reset.
-/

@[expose] public section

namespace TruthMines.Results.SwapUpper

open Finset Function
open CodedConsensus
  (Bits gap errors gap_self gap_comm gap_triangle gap_change gap_correct mem_errors)

variable {n q l : ℕ} {i j : Fin n} {v d : Fin q}

noncomputable section

variable {B : Book n q l} {a : Input n q} {c c' : Config n q l}
  {u w : Bank n l} {x y : Addr n l} {s : Phase n q l}

def Phase.Has (x : Addr n l) (b : Bool) : Phase n q l → Prop
  | .scan xs u | .restore _ xs u | .tell _ _ xs u => x ∉ xs ∧ u x = b
  | _ => False

def Accurate (c : Config n q l) :=
  ∀ i, c.flags i = false → ∀ x b, (c.pc i).Has x b → b ≠ logical c x → Covered c i x

variable {b : Bool}

theorem Event.retain (h : Event B a c i c') (hc : c'.flags i = false)
    (has : (c'.pc i).Has x b) :
    logical c' = logical c ∧
      ((c.flags i = false ∧ (c.pc i).Has x b) ∨ (c.mem x = b ∧ (c.pc i).held = none)) := by
  constructor
  · apply h.before
    cases h with
    | zero p _ | one p _ | restore p | ping p | again p _ | clean p _ _ | idle p => simp [p]
    | retry p _ => rcases p with ⟨_,_,_,p⟩|⟨_,p⟩ <;> simp [p]
    | store => simp [raw,Phase.Has] at has
  cases h with
  | zero p e | one p e =>
    rename_i y xs u
    by_cases ne : x = y
    · subst x
      right
      simp [raw,Phase.Has] at has
      exact ⟨e.trans has.2.symm,by simp [p,Phase.held]⟩
    left
    exact ⟨hc,by simpa [raw,p,Phase.Has,ne] using has⟩
  | restore p => exact .inl ⟨hc,by simpa [raw,p,Phase.Has] using has⟩
  | ping p =>
    rename_i y j js xs u
    by_cases e : i = j
    · simp [flag,e] at hc
    exact .inl ⟨by simpa [flag,e] using hc,by simpa [flag,p,Phase.Has] using has⟩
  | again p e => exact .inl ⟨e,by simpa [flag,p,Phase.Has] using has⟩
  | retry => simp [flag,fresh,Phase.Has] at has
  | clean _ _ plan => cases plan <;> simp [flag,Phase.Has] at has
  | store => simp [raw,Phase.Has] at has
  | idle p => simp [p,Phase.Has] at has

theorem Accurate.step (ha : Accurate c) (h : Event B a c i c') : Accurate c' := by
  intro j clean x b has ne
  by_cases e : i = j
  · subst j
    obtain ⟨eq,hist⟩ := h.retain clean has
    rw [eq] at ne
    apply Covered.step _ h clean
    rcases hist with ⟨hc,hh⟩|⟨val,empty⟩
    · exact ha i hc x b hh ne
    subst b
    cases old : c.mem x with
    | false =>
      rw [old] at ne
      exact covered_missing old (Ne.symm ne) empty
    | true => exact (ne (old.trans ((logically c x).mpr (.inl old)).symm)).elim
  by_cases change : logical c' x = logical c x
  · rw [change] at ne
    rw [h.other (Ne.symm e)] at has
    exact (ha _ (h.stays (Ne.symm e) clean) _ _ has ne).step h clean
  exact h.covers_change e change

theorem Accurate.final (ha : Accurate c) (p : c.pc i = .scan [] u)
    (clean : c.flags i = false) : gap u (logical c) ≤ n := by
  exact covered_bound (i := i) fun x => ha i clean x (u x) (by simp [p,Phase.Has])

theorem accurate (B : Book n q l) (a : Input n q) (w : List (Fin n)) :
    Accurate (B.machine.run a w) := by
  induction w using List.reverseRecOn with
  | nil =>
    intro i _ x b has
    simp [Protocol.run,Book.machine,fresh,Phase.Has] at has
  | append_singleton w i ih =>
    rw [Protocol.run,List.foldl_append]
    exact ih.step (event B a _ i)

end

end TruthMines.Results.SwapUpper
