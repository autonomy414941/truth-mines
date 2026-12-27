module

public import TruthMines.Results.MixedHammingCodes.Statement

/-!
# Statements for Swap-Only Consensus Space Lower Bounds

Formal specification of the nondeterministic solo-terminating consensus model
on `b` binary and `t` ternary swap-only objects with `q` proposal values.
-/

@[expose] public section

namespace TruthMines.Results.SwapCodes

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

/-! ## Claims -/

/-- The tradeoff for q proposal values. Both kinds of objects
support only swaps, and the algorithm can have arbitrary private
state and private choices. -/
def Claim.lower : Prop :=
  ∀ {n b t q : ℕ} {S C : Type}, 2 ≤ n → 2 ≤ q →
    ∀ (M : Protocol n b t q S C), M.Safe → M.SoloTerminating →
    (q+1) * (q * (n-1)) ≤
      b * (((q+1)*(q+1)) / 2) + t * ((2*((q+1)*(q+1))) / 3)

/-- For binary inputs the exact coefficients are 2 per bit
and 3 per trit against a requirement of 3(n−1). -/
def Claim.binary : Prop :=
  ∀ {n b t : ℕ} {S C : Type}, 2 ≤ n →
    ∀ (M : Protocol n b t 2 S C), M.Safe → M.SoloTerminating →
    3 * (n-1) ≤ 2*b + 3*t

end TruthMines.Results.SwapCodes
