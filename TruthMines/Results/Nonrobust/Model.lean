module

public import TruthMines.Results.Nonrobust.Leaders

/-!
# The protocol state determined by the schedule and the three elections
-/

@[expose] public noncomputable section

namespace TruthMines.Results.Nonrobust

open scoped Classical
open Finset Function Core.Distributed.SharedMemory Core.Distributed.WaitFreeSystems
open Core.Distributed.SharedMemory.Config

namespace Mixed
variable {l w : List Actor} {p q a b : Actor} {u : Actor → Bool} {v : Bool → Bool}

def votersCell (v : Bool → Bool) (l : List Actor) (i : Bool) :=
  if (voters l i).Nonempty then State.voting (v i) (voters l i) else State.poll

def book (f : Actor → Label) (m : Marks) : Book := (fun r => (r,f r)) '' m

def entry (a : Actor) (m : Marks) (c : Book) (s : Marks) : State :=
  if m.Nonempty then State.live a m c s else .fresh

def checks (a b : Actor) (l : List Actor) : State :=
  entry a (reached l 2) (book (fun r => block r b.rest.2.1) (reached l 5)) (reached l 7)

def supplies (b : Actor) (l : List Actor) : State :=
  entry b (reached l 3) (book (fun _ => 0) (reached l 4)) (reached l 6)

def cells (v : Bool → Bool) (a b : Actor) (l : List Actor) : Slot → State
  | .vote i => votersCell v l i
  | .check => checks a b l
  | .source => supplies b l

def regs (v : Bool → Bool) (l : List Actor) (i : Bool) : Bool :=
  if (∃ h : Half, (⟨i,h⟩ : Actor) ∈ reached l 1) then v i else false

def memory (v : Bool → Bool) (a b : Actor) (l : List Actor) : Memory Actor kit :=
  ⟨cells v a b l,regs v l,fun _ => []⟩

def code (u : Actor → Bool) (v : Bool → Bool) (a b p : Actor) : ℕ → PC
  | 0 => .elect (u p)
  | 1 => .publish (v p.win)
  | 2 => .startX
  | 3 => .startY
  | 4 => .askY
  | 5 => .sendX (offer .Y b p)
  | 6 => .askAgain (offer .Y b p) (offer .X a p).1
  | 7 => .pay (face p a.rest.1 b.rest.2.1)
  | 8 => .read a.win
  | _ => .halt (v a.win)

def model (u : Actor → Bool) (v : Bool → Bool) (a b : Actor) (l : List Actor) : View :=
  ⟨memory v a b l,fun p => code u v a b p (l.count p)⟩

theorem empty (u : Actor → Bool) (v : Bool → Bool) (a b : Actor) :
    model u v a b [] = protocol.init u := by
  have he (j : ℕ) : reached [] j = ∅ := by ext; simp [reached]
  have hv (i : Bool) : voters [] i = ∅ := by ext; simp [voters,he]
  have e : cells v a b [] = initCell := by
    funext j
    cases j <;> simp [cells,initCell,votersCell,hv,checks,supplies,entry,he]
  have r : regs v [] = fun _ => false := by funext i; simp [regs,he]
  unfold model memory; rw [e,r]; rfl

theorem reserved (f : Actor → Label) (m : Marks) (p : Actor) :
    Reserved (book f m) p ↔ p ∈ m := by
  constructor
  · rintro ⟨z,j,hj,e⟩
    exact (show j = p from congrArg Prod.fst e) ▸ hj
  · exact fun hp => ⟨_,p,hp,rfl⟩

theorem fresh (h : l.count p = 0) : p.rest ∉ voters l p.win := by
  change ¬ 0 < l.count ⟨p.win,p.rest⟩
  rw [show (⟨p.win,p.rest⟩ : Actor) = p from rfl,h]; exact Nat.not_lt_zero _

theorem vote_step (h : l.count p = 0) (hs : Firsts (l ++ [p]) u v a b) :
    applyOp .X (.mark (vote p (u p))) (votersCell v l p.win) =
      (votersCell v (l ++ [p]) p.win,v p.win,0) := by
  have hv : voters (l ++ [p]) p.win = insert p.rest (voters l p.win) := by simp [turnout,h]
  have hn : (voters (l ++ [p]) p.win).Nonempty := by rw [hv]; exact ⟨_,.inl rfl⟩
  unfold votersCell
  rw [ite_eq_left hn,hv]
  split
  · simp [applyOp,vote,fresh h]
  next he =>
    obtain ⟨j,hj,hv'⟩ := hs.vote _ hn
    rw [hv] at hj
    rw [Set.not_nonempty_iff_eq_empty.mp he] at hj ⊢
    obtain rfl : j = p.rest := by simpa using hj
    have eq : u p = v p.win := hv'
    simp [applyOp,vote,eq]

theorem same_check (a b : Actor) (l : List Actor) (p : Actor) (h : l.count p ≠ 2)
    (t : l.count p ≠ 5) (k : l.count p ≠ 7) :
    checks a b (l ++ [p]) = checks a b l := by simp [checks,grow,h,t,k]

theorem same_supply (b : Actor) (l : List Actor) (p : Actor) (h : l.count p ≠ 3)
    (t : l.count p ≠ 4) (k : l.count p ≠ 6) :
    supplies b (l ++ [p]) = supplies b l := by simp [supplies,grow,h,t,k]

theorem same_vote (v : Bool → Bool) (l : List Actor) (p : Actor) (i : Bool)
    (h : ¬ (l.count p = 0 ∧ i = p.win)) :
    votersCell v (l ++ [p]) i = votersCell v l i := by
  simp only [votersCell,turnout,ite_eq_right h]

theorem same_registers (v : Bool → Bool) (l : List Actor) (p : Actor) (h : l.count p ≠ 1) :
    regs v (l ++ [p]) = regs v l := by funext j; simp [regs,grow,h]

end Mixed

end TruthMines.Results.Nonrobust
