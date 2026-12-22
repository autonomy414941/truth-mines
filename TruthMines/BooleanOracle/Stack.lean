-- SPDX-License-Identifier: MIT
module

public import TruthMines.BooleanOracle.Tags

/-!
# Clocked binary stack programs

A program consists of finitely many numbered lines. A line has an opcode,
one stack index and two jump targets, all in unary. Each step can push or
pop one bit, test emptiness, branch on one guess or coin, or test one
oracle word. The program counters for reject and accept are absorbing.
Only stacks named by the fixed program and the input stack are ever used.
-/

@[expose] public section
namespace TruthMines.BooleanOracle.Oracle.Stack
open Switch

structure Line where
  op : ℕ
  reg : ℕ
  zero : ℕ
  one : ℕ

def Line.encode (l : Line) : Key :=
  join (ones l.op) (join (ones l.reg) (join (ones l.zero) (ones l.one)))

def parseLine (z : Key) : Line :=
  let x := separate z
  let y := separate x.2
  let w := separate y.2
  ⟨x.1.1,y.1.1,w.1.1,w.2.1⟩

@[simp] lemma parseLine_encode (l : Line) : parseLine l.encode = l := by
  simp [Line.encode,parseLine,ones]

def program : List Line → Key
  | [] => nilKey
  | l::ls => join l.encode (program ls)

def fetch (z : Key) : ℕ → Line
  | 0 => parseLine (separate z).1
  | i+1 => fetch (separate z).2 i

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

structure Config where
  pc : ℕ
  mem : ℕ → List Bool

def initial (x : Key) : Config := ⟨0,fun i ↦ if i = 0 then bits x else []⟩

def Config.set (s : Config) (i : ℕ) (l : List Bool) : ℕ → List Bool :=
  fun j ↦ if j = i then l else s.mem j

def Line.jump (l : Line) (b : Bool) := if b then l.one else l.zero

/-- 0 and 1 halt. 2 and 3 push. 4 pops and tests the bit (false on empty).
5 branches on emptiness. 6 reads a guess or a coin. 7 and 8 use the
direct and the inner oracle respectively. Other opcodes halt rejecting. -/
def advance (l : Line) (s : Config) (coin reply : Bool) : Config :=
  match l.op with
  | 2 => ⟨l.zero,s.set l.reg (false :: s.mem l.reg)⟩
  | 3 => ⟨l.zero,s.set l.reg (true :: s.mem l.reg)⟩
  | 4 => ⟨l.jump ((s.mem l.reg).headD false),s.set l.reg (s.mem l.reg).tail⟩
  | 5 => ⟨l.jump (s.mem l.reg).isEmpty,s.mem⟩
  | 6 => ⟨l.jump coin,s.mem⟩
  | 7 | 8 => ⟨l.jump reply,s.mem⟩
  | _ => s

def Config.short (s : Config) (n : ℕ) : Prop := ∀ i, (s.mem i).length ≤ n

lemma advance_short {s : Config} {n : ℕ} (h : s.short n) (l : Line) (b a : Bool) :
    (advance l s b a).short (n+1) := by
  intro i
  have hi := h i
  have hr := h l.reg
  unfold advance
  split <;> simp [Config.set] <;> first | omega | split <;> (try simp) <;> omega

abbrev Replies := Bool → Key → Bool
abbrev Tape := ℕ → Bool

def step (r : Replies) (z : Key) (coin : Bool) (s : Config) : Config :=
  let l := fetch z s.pc
  advance l s coin (r (decide (l.op = 8)) (word (s.mem l.reg)))

def run (r : Replies) (z x : Key) (c : Tape) : ℕ → Config
  | 0 => initial x
  | t+1 => step r z (c t) (run r z x c t)

def acceptsAt (r : Replies) (z x : Key) (c : Tape) (t : ℕ) : Bool :=
  decide ((fetch z (run r z x c t).pc).op = 1)

def output (z x : Key) (t : ℕ) : Key :=
  word ((run (fun _ _ ↦ false) z x (fun _ ↦ false) t).mem 0)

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

lemma output_length (z x : Key) (t : ℕ) : (output z x t).1 ≤ x.1+t :=
  run_short _ z x _ t 0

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

end TruthMines.BooleanOracle.Oracle.Stack
