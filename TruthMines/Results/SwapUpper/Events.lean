module

public import TruthMines.Results.SwapUpper.Program

/-!
# Concrete transitions

Each event below describes one instruction, including the update
of its process state. In particular a probe and a restoration are
separate events with arbitrary interference allowed between them.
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

def raw (c : Config n q l) (i : Fin n) (x : Addr n l) (b : Bool) (s : Phase n q l) :
    Config n q l := ⟨update c.mem x b,c.flags,update c.pc i s⟩

def flag (c : Config n q l) (i j : Fin n) (b : Bool) (s : Phase n q l) :
    Config n q l := ⟨c.mem,update c.flags j b,update c.pc i s⟩

inductive Event (B : Book n q l) (a : Input n q) (c : Config n q l) (i : Fin n) :
    Config n q l → Prop
  | zero {x xs u} (p : c.pc i = .scan (x::xs) u) (e : c.mem x = false) :
    Event B a c i (raw c i x false (.tell x (jobs i) xs (update u x false)))
  | one {x xs u} (p : c.pc i = .scan (x::xs) u) (e : c.mem x = true) :
    Event B a c i (raw c i x false (.restore x xs (update u x true)))
  | restore {x xs u} (p : c.pc i = .restore x xs u) :
    Event B a c i (raw c i x true (.tell x (jobs i) xs u))
  | ping {x j js xs u} (p : c.pc i = .tell x (j::js) xs u) :
    Event B a c i (flag c i j true (.tell x js xs u))
  | again {x xs u} (p : c.pc i = .tell x [] xs u) (e : c.flags i = false) :
    Event B a c i (flag c i i false (.scan xs u))
  | retry (p : (∃ x xs u, c.pc i = .tell x [] xs u) ∨ ∃ u, c.pc i = .scan [] u)
      (e : c.flags i = true) : Event B a c i (flag c i i false (fresh n q l))
  | clean {u : Bank n l} {s : Phase n q l} (p : c.pc i = .scan [] u) (e : c.flags i = false)
      (plan : B.Plan (a i) u s) : Event B a c i (flag c i i false s)
  | store {x b} (p : c.pc i = .put x b) :
    Event B a c i (raw c i x b (.tell x (jobs i) univ.toList (fun _ => false)))
  | idle {v : Fin q} (p : c.pc i = .done v) : Event B a c i c

theorem event (B : Book n q l) (a : Input n q) (c : Config n q l) (i : Fin n) :
    Event B a c i (B.machine.step a c i) := by
  simp only [Protocol.step,Book.machine]
  cases p : c.pc i with
  | scan xs u =>
    cases xs with
    | nil =>
      dsimp only
      cases e : c.flags i with
      | false => exact .clean p e (B.plan_spec ..)
      | true => exact .retry (.inr ⟨_,p⟩) e
    | cons x xs =>
      dsimp only
      cases e : c.mem x with
      | false => exact .zero p e
      | true => exact .one p e
  | restore => exact .restore p
  | tell x js xs u =>
    cases js with
    | nil =>
      dsimp only
      cases e : c.flags i with
      | false => exact .again p e
      | true => exact .retry (.inl ⟨_,_,_,p⟩) e
    | cons => exact .ping p
  | put => exact .store p
  | done => exact .idle p

theorem Event.other (h : Event B a c i c') (e : j ≠ i) : c'.pc j = c.pc j := by
  cases h <;> simp [raw,flag,e]

theorem Event.stays (h : Event B a c i c') (ne : j ≠ i) (e : c'.flags j = false) :
    c.flags j = false := by
  cases h <;> try exact e
  all_goals simp [flag,ne] at e; try exact e
  rename_i x r js xs u _
  by_cases eq : j = r <;> simp_all

end

end TruthMines.Results.SwapUpper
