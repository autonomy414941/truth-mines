module

public import TruthMines.Results.EqualPower.Pairing

/-!
# Paired executions after a blind race
-/

@[expose] public section

namespace TruthMines.Results.EqualPower

open Function
open scoped Classical
open Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems SubConsensus

variable {T : Object} {P I K V : Type} {i : I}


/-- Swapping two requests preserves both replies and leaves paired memories. -/
structure Race (R : Pairing T) (i : I) (m : Mem P T I K V)
    (p : P) (c : Request P T I K V) (q : P) (d : Request P T I K V) : Prop where
  left : (c.eval p m).2 = (c.eval p (d.eval q m).1).2
  right : (d.eval q (c.eval p m).1).2 = (d.eval q m).2
  close : Close R i (d.eval q (c.eval p m).1).1 (c.eval p (d.eval q m).1).1

def Blind (T : Object) (a : T.Op) := ∀ s t, (T.run a s).2 = (T.run a t).2

def Switchable (R : Pairing T) (a b : T.Op) :=
  ∀ s : T.State, R.rel (T.run b (T.run a s).1).1 (T.run a (T.run b s).1).1

theorem race_of_blind {R : Pairing T} {a b : T.Op} (ha : Blind T a) (hb : Blind T b)
    (hs : Switchable R a b) (m : Mem P T I K V) (p q : P) (i : I) :
    Race R i m p (.use i a) q (.use i b) := by
  refine ⟨ha _ _, hb _ _,rfl,rfl,?_,?_⟩
  · intro j ne
    simp only [Call.eval,update_of_ne ne]
  · simp only [Call.eval,update_self]; exact hs _

theorem passive {a : T.Op} (e : ∀ s, (T.run a s).1 = s)
    (m : Mem P T I K V) (p : P) (i : I) :
    ((Call.use i a).eval p m).1 = m := by
  simp only [Call.eval,kit,e,update_eq_self]

theorem pulse_race {a b : Op} (ha : State.Silent a) (hb : State.Silent b)
    (m : Mem P device I K V) (p q : P) (i : I) :
    Race paired i m p (.use i a) q (.use i b) := by
  refine race_of_blind ?_ ?_ (fun s => State.outcomes ha hb s) _ _ _ _
  · exact fun s t => (State.silent_reply ha s).trans (State.silent_reply ha t).symm
  · exact fun s t => (State.silent_reply hb s).trans (State.silent_reply hb t).symm

def BlindCmd : Command → Prop
  | .base o => State.Silent o
  | .enroll _ => True
  | .reveal => False

theorem blind_cmd {a : Command} (ha : BlindCmd a) : Blind product a := by
  rintro ⟨s,_⟩ ⟨t,_⟩
  cases a with
  | base o => exact (State.silent_reply ha s).trans (State.silent_reply ha t).symm
  | enroll => rfl
  | reveal => contradiction

theorem test_cmd (a : Command) :
    BlindCmd a ∨ (∀ s, (product.run a s).1 = s) := by
  cases a with
  | base o => cases o <;> first | exact .inl trivial | exact .inr (fun _ => rfl)
  | enroll => exact .inl trivial
  | reveal => exact .inr (fun _ => rfl)

theorem joint_race {a b : Command} (ha : BlindCmd a) (hb : BlindCmd b) :
    Switchable pairedProduct a b ∨ (∃ u v, a = .enroll u ∧ b = .enroll v) := by
  cases a <;> cases b <;> try contradiction
  · exact .inl (fun s => ⟨State.outcomes ha hb s.1,rfl⟩)
  · exact .inl (fun _ => ⟨.inr rfl,rfl⟩)
  · exact .inl (fun _ => ⟨.inr rfl,rfl⟩)
  · exact .inr ⟨_,_,rfl,rfl⟩

end TruthMines.Results.EqualPower
