module

public import TruthMines.Results.BitConsensus.Decision
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Fin

/-!
# The protocol

Each worker collects the bits one by one. It acts only after a
fixed number of identical collects. The private vote z is the
proposal until the first swap and the last swap response afterwards.
The majority of the shared bits and z is posted to the first
disagreeing position. A unanimous collection leads to a decision.
-/

@[expose] public section

namespace TruthMines.Results.BitConsensus

open Finset Function

variable {k : ℕ} {a b d l s t u : ℕ} {i j : Worker k} {x y : Bit k} {v z : Bool}

variable {E : Trace k} {P : Finset (Worker k)} {B : Finset (Bit k)} {w : Word k}

theorem complementary (w : Word k) (v : Bool) :
    (positions w v).card + (positions w (!v)).card = 2*k := by
  simpa [positions,Bool.eq_not_iff] using
    (card_filter_add_card_filter_not (s := univ) (fun x => w x = v))

def initial (k : ℕ) : Word k := fun x => decide (x.val < k)

theorem initial_balanced (hk : 0 < k) : Trace.Balanced (initial k) := by
  have eq : positions (initial k) true = Iio (⟨k,by omega⟩ : Bit k) := by
    ext x
    simp [initial,Fin.lt_def]
  have ht : (positions (initial k) true).card = k := by rw [eq,Fin.card_Iio]
  intro v
  cases v
  · have := complementary (initial k) true
    simp only [Bool.not_true] at this
    omega
  exact ht

def majority (w : Word k) (z : Bool) : Bool :=
  if k ≤ (positions w z).card then z else !z

theorem majority_spec (w : Word k) (z : Bool) :
    k ≤ (positions w (majority w z)).card ∧
    (z ≠ majority w z → k < (positions w (majority w z)).card) := by
  unfold majority
  split
  · exact ⟨by assumption,fun h => (h rfl).elim⟩
  have := complementary w z
  exact ⟨by omega,fun _ => by omega⟩

inductive Local (k : ℕ)
  | scan (z : Bool) (n : ℕ) (w : Word k) (todo : List (Bit k)) (buf : Word k)
  | put (x : Bit k) (v : Bool)
  | done (v : Bool)

def plan (z : Bool) (w : Word k) : Local k :=
  let v := majority w z
  let D := positions w (!v)
  if e : D.Nonempty then .put (D.min' e) v else .done v

def collect (z : Bool) (n : ℕ) (w : Word k) : Local k :=
  .scan z n w (List.finRange (2*k)) (fun _ => false)

def fresh (k : ℕ) (z : Bool) : Local k := collect z 0 (fun _ => false)

def finish (z : Bool) (n : ℕ) (w buf : Word k) : Local k :=
  if n = 0 ∨ w = buf then
    if rounds k ≤ n + 1 then plan z buf else collect z (n+1) buf
  else fresh k z

def first (hk : 0 < k) : Bit k := ⟨0,by omega⟩

/-- At the end of a pass a dummy single-bit read pays for the
local comparison. Its result has no effect on the protocol. -/
def next (hk : 0 < k) : Local k → Op k (Local k)
  | .scan z n w [] buf => .read (first hk) (fun _ => finish z n w buf)
  | .scan z n w (x::xs) buf => .read x (fun r => .scan z n w xs (update buf x r))
  | .put x v => .swap x v (fresh k)
  | .done v => .done v

def protocol (hk : 0 < k) : Protocol k (Local k) :=
  ⟨initial k,fresh k,next hk⟩

end TruthMines.Results.BitConsensus
