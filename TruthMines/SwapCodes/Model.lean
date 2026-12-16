module

public import TruthMines.MixedHammingCodes.BinarySections

/-!
# Consensus from binary and ternary swap-only objects

A step can use a private choice, then take a local step or swap
one symbol. The new symbol is specified before the old one is
returned. There is no separate read. Safety quantifies over all
choices, and solo termination needs only one finishing sequence
of choices per worker after each prefix.
-/

@[expose] public section

namespace TruthMines.SwapCodes

open Function MixedHammingCodes.BinarySections

inductive Op (b t : ℕ) (S : Type)
  | internal (s : S)
  | bit (x : Fin b) (v : Fin 2) (f : Fin 2 → S)
  | trit (x : Fin t) (v : Fin 3) (f : Fin 3 → S)

structure State (n b t : ℕ) (S : Type) where
  mem : Word b t
  pc : Fin n → S

structure Protocol (n b t q : ℕ) (S C : Type) where
  initial : Word b t
  start : Fin n → Fin q → S
  output : Fin n → S → Option (Fin q)
  next : Fin n → S → C → Op b t S

variable {n b t q : ℕ} {S C : Type}

namespace Protocol

variable (M : Protocol n b t q S C)

def first (u : Fin n → Fin q) : State n b t S :=
  ⟨M.initial,fun i => M.start i (u i)⟩

def result (x : State n b t S) (i : Fin n) := M.output i (x.pc i)

def step (x : State n b t S) (e : Fin n × C) : State n b t S :=
  let i := e.1
  if M.result x i = none then
    match M.next i (x.pc i) e.2 with
    | .internal s => ⟨x.mem,update x.pc i s⟩
    | .bit a v f => ⟨(update x.mem.1 a v,x.mem.2),update x.pc i (f (x.mem.1 a))⟩
    | .trit a v f => ⟨(x.mem.1,update x.mem.2 a v),update x.pc i (f (x.mem.2 a))⟩
  else x

def Reached (u : Fin n → Fin q) (x : State n b t S) :=
  ∃ w : List (Fin n × C), w.foldl M.step (M.first u) = x

def solo (x : State n b t S) (i : Fin n) (w : List C) :=
  (w.map (fun c => (i,c))).foldl M.step x

/-- After a decision the corresponding process stutters. Agreement
in each reached state therefore accounts for all earlier decisions. -/
def Safe : Prop :=
  ∀ u x, M.Reached u x → ∀ i v, M.result x i = some v →
    (∃ j, u j = v) ∧ ∀ j z, M.result x j = some z → z = v

def SoloTerminating : Prop :=
  ∀ u x, M.Reached u x → ∀ i, ∃ w v, M.result (M.solo x i w) i = some v

end Protocol

end TruthMines.SwapCodes
