-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.BooleanOracle.Tags

/-!
# Clocked binary stack programs

A program consists of finitely many numbered lines. A line has an opcode,
one stack index and two jump targets, all in unary. Each step can push or
pop one bit, test emptiness, branch on one guess or coin, or test one
oracle word. The program counters for reject and accept are absorbing.
Only stacks named by the fixed program and the input stack are ever used.
-/

@[expose] public section
namespace TruthMines.Results.BooleanOracle.Oracle.Stack
open Switch


def Line.encode (l : Line) : Key :=
  join (ones l.op) (join (ones l.reg) (join (ones l.zero) (ones l.one)))


@[simp] lemma parseLine_encode (l : Line) : parseLine l.encode = l := by
  simp [Line.encode,parseLine,ones]

def program : List Line → Key
  | [] => nilKey
  | l::ls => join l.encode (program ls)


lemma fetch_program (ls : List Line) (i : ℕ) (h : i < ls.length) :
    fetch (program ls) i = ls[i] := by
  induction ls generalizing i with
  | nil => simp at h
  | cons l ls ih =>
    cases i with
    | zero => simp [program,fetch]
    | succ i =>
      simp only [program,fetch,separate_join,List.getElem_cons_succ]
      exact ih i _


def Config.short (s : Config) (n : ℕ) : Prop := ∀ i, (s.mem i).length ≤ n

lemma advance_short {s : Config} {n : ℕ} (h : s.short n) (l : Line) (b a : Bool) :
    (advance l s b a).short (n+1) := by
  intro i
  have hi := h i
  have hr := h l.reg
  unfold advance
  split <;> simp [Config.set] <;> first | omega | split <;> (try simp) <;> omega


lemma run_short (r : Replies) (z x : Key) (c : Tape) (t : ℕ) :
    (run r z x c t).short (x.1+t) := by
  induction t with
  | zero =>
    intro i
    simp only [run,initial]
    split <;> simp
  | succ t ih =>
    rw [run,Nat.add_succ]
    exact advance_short ih _ _ _


/-- Agreement on all queries of length up to the input length plus the
clock suffices even for arbitrary replies, including inconsistent ones. -/
lemma stable {r s : Replies} {z x : Key} {c : Tape} {t : ℕ}
    (h : ∀ b (w : Key), w.1 ≤ x.1+t → r b w = s b w) :
    run r z x c t = run s z x c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run,run,ih fun b w hw ↦ h b w (by omega)]
    unfold step
    dsimp only
    rw [h _ _ ((run_short s z x c t _).trans (Nat.le_succ _))]

end TruthMines.Results.BooleanOracle.Oracle.Stack
