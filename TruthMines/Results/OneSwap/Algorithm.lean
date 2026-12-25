module

public import TruthMines.Results.OneSwap.Model

/-!
# The protocol

An actor exchanges its rank, proposal estimate and name for the old
slot contents. It keeps the higher-ranked estimate (ties go to the
slot), then sets its rank one above the maximum. Two consecutive
responses carrying its own name trigger a return.
-/

@[expose] public section

namespace TruthMines.Results.OneSwap

structure Token where
  rank : ℕ
  val : ℕ

def Token.bump (x y : Token) : Token :=
  ⟨max x.rank y.rank + 1, if x.rank ≤ y.rank then y.val else x.val⟩

structure Word where
  sender : ℕ
  token : Token

def Word.encode (m : Word) : ℕ := Nat.pair m.sender (Nat.pair m.token.rank m.token.val)

def decode (n : ℕ) : Word :=
  let (s,k) := Nat.unpair n
  let (r,v) := Nat.unpair k
  ⟨s,r,v⟩

@[simp] theorem decode_encode (m : Word) : decode m.encode = m := by
  simp [Word.encode,decode]

structure Local where
  token : Token
  self : Bool
  done : Bool

def Local.send (i : Name) (x : Local) : Word := ⟨i.val+1,x.token⟩

def Local.next (i : Name) (x : Local) (m : Word) : Local :=
  let mine := decide (m.sender = i.val+1)
  ⟨x.token.bump m.token, mine, x.self && mine⟩

def Local.output (x : Local) : Option ℕ := if x.done then some x.token.val else none

def blank : Word := ⟨0,0,0⟩

def start (d : ℕ) : Local := ⟨⟨1,d⟩,false,false⟩

def algorithm : Protocol Local where
  initial := blank.encode
  start := fun _ d => start d
  send := fun i x => (Local.send i x).encode
  resume := fun i x n => Local.next i x (decode n)
  output := fun _ => Local.output

/-- A decoded state. -/
structure Config where
  mem : Word
  pc : Name → Local

namespace Config

def initial (input : Input) : Config := ⟨blank,fun i => start (input i)⟩

def set (c : Config) (i : Name) (x : Local) (m : Word) : Config :=
  ⟨m,Function.update c.pc i x⟩

def fire (c : Config) (i : Name) : Config :=
  c.set i (Local.next i (c.pc i) c.mem) (Local.send i (c.pc i))

def step (c : Config) (i : Name) : Config :=
  if (c.pc i).done then c else c.fire i

def encode (c : Config) : State Local := ⟨c.mem.encode,c.pc⟩

theorem step_encode (c : Config) (i : Name) :
    algorithm.step c.encode i = (c.step i).encode := by
  simp only [Protocol.step,algorithm,encode,Local.output,step,fire,set,decode_encode]
  cases (c.pc i).done <;> rfl

@[simp] theorem fire_self (c : Config) (i : Name) :
    (c.fire i).pc i = Local.next i (c.pc i) c.mem := by simp [fire,set]

@[simp] theorem fire_other (c : Config) {i j : Name} (ne : j ≠ i) :
    (c.fire i).pc j = c.pc j := by simp [fire,set,ne]

@[simp] theorem fire_mem (c : Config) (i : Name) :
    (c.fire i).mem = Local.send i (c.pc i) := rfl

end Config

def play (input : Input) (w : List Name) : Config :=
  w.foldl Config.step (Config.initial input)

theorem play_append (input : Input) (w : List Name) (i : Name) :
    play input (w ++ [i]) = (play input w).step i := by simp [play,List.foldl_append]

theorem play_encode (input : Input) (w : List Name) :
    algorithm.run input w = (play input w).encode := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w i ih => rw [Protocol.append,play_append,ih,Config.step_encode]

theorem result_iff {input : Input} {w : List Name} {i : Name} {d : ℕ} :
    algorithm.result input w i = some d ↔
      ((play input w).pc i).done = true ∧ ((play input w).pc i).token.val = d := by
  unfold Protocol.result
  rw [play_encode]
  simp [algorithm,Config.encode,Local.output]

end TruthMines.Results.OneSwap
