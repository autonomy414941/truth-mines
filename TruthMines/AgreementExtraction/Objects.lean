module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Basic

/-!
# Sequential specifications and sets of calls with incompatible solo replies
-/

@[expose] public noncomputable section

namespace TruthMines.AgreementExtraction

open scoped Classical
open Finset Function

/-- A call specifies both the port and the proposal. Histories put the newest call first. -/
abbrev History (P V : Type) := List (P × V)

/-- The reply at every prefix may depend on all preceding arguments and ports. -/
abbrev Table (P V : Type) := History P V → P × V → V

variable {P V I : Type} {k : ℕ}

def answers (f : Table P V) : History P V → Finset V
  | [] => ∅
  | a :: h => insert (f h a) (answers f h)

/-- The sequential specification of a deterministic linearizable set agreement
object. In particular there is no one-call restriction on a port. -/
structure DLSA (f : Table P V) (k : ℕ) : Prop where
  valid : ∀ h a, f h a = a.2 ∨ ∃ b ∈ h, f h a = b.2
  bound : ∀ h, (answers f h).card ≤ k

theorem DLSA.first {f : Table P V} (hf : DLSA f k) (a : P × V) :
    f [] a = a.2 := by simpa using hf.valid [] a

/-- Only the actors in `active` call the instance. Other actors keep their inputs. -/
structure Test (P V I : Type) where
  init : History P V
  active : Finset I
  call : I → P × V
  apart : Set.InjOn (fun i => (call i).1) ↑active

/-- The issued calls have all obtained their initialized solo replies.
The last argument is the set of actors yet to call. -/
inductive Clean (f : Table P V) (t : Test P V I) :
    History P V → Finset I → Prop
  | init : Clean f t t.init t.active
  | issue {h s i} : Clean f t h s → i ∈ s →
      f h (t.call i) = f t.init (t.call i) →
      Clean f t (t.call i :: h) (s.erase i)

def Blocked (f : Table P V) (t : Test P V I) : Prop :=
  ∀ h, ¬Clean f t h ∅

end TruthMines.AgreementExtraction
