module

public import TruthMines.Results.SwapUpper.Accuracy

/-!
# Accounting for delayed changes

One private state can authorize at most one future data write,
mark raise or mark clear. A clean collection creates such an
authorization, and the corresponding swap spends it.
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

inductive Kind
  | edit | add | clear
  deriving DecidableEq

def kind : Addr n l → Bool → Kind
  | .inl _, _ => .edit
  | .inr _, true => .add
  | .inr _, false => .clear

def Phase.cost (k : Kind) : Phase n q l → ℕ
  | .put x b => if kind x b = k then 1 else 0
  | _ => 0

def pending (c : Config n q l) (k : Kind) := ∑ i, (c.pc i).cost k

theorem pending_le (c : Config n q l) (k : Kind) : pending c k ≤ n := by
  have one (i) : (c.pc i).cost k ≤ 1 := by
    cases c.pc i <;> simp [Phase.cost]
    split <;> decide
  simpa [pending] using sum_le_sum (s := univ) (fun i _ => one i)

theorem Event.balance (h : Event B a c i c') (k : Kind) :
    pending c' k + (c.pc i).cost k = pending c k + (c'.pc i).cost k := by
  have eq : ∑ j ∈ univ.erase i, (c'.pc j).cost k = ∑ j ∈ univ.erase i, (c.pc j).cost k :=
    sum_congr rfl fun _ hj => by rw [h.other (mem_erase.mp hj).1]
  unfold pending
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun j => (c.pc j).cost k)
    (mem_univ i),eq]
  omega

inductive Effect (B : Book n q l) (d : Fin q) (c c' : Config n q l) : Prop
  | same (mem : logical c' = logical c) (bal : ∀ k, pending c' k = pending c k)
  | check {u : Bank n l} {s : Phase n q l} (mem : logical c' = logical c)
      (bal : ∀ k, pending c' k = pending c k + s.cost k)
      (close : gap u (logical c) ≤ n) (plan : B.Plan d u s)
  | spend {x : Addr n l} {b : Bool} (mem : logical c' = logical c ∨
      logical c' = update (logical c) x b)
      (bal : ∀ k, pending c' k + (if kind x b = k then 1 else 0) = pending c k)

theorem Event.effect (h : Event B a c i c') (accurate : Accurate c) :
    Effect B (a i) c c' := by
  have hb := h.balance
  have same := h.before
  cases h with
  | clean p e plan =>
    refine .check (same (by simp [p])) ?_ (accurate.final p e) plan
    intro k
    simpa [p,flag,Phase.cost] using hb k
  | store p =>
    refine .spend (store_logical p B a) ?_
    intro k
    simpa [p,raw,Phase.cost] using hb k
  | retry p _ =>
    rcases p with ⟨_,_,_,p⟩|⟨_,p⟩ <;>
      exact .same (same (by simp [p])) (fun k => by simpa [p,flag,fresh,Phase.cost] using hb k)
  | idle => exact .same rfl (fun _ => rfl)
  | zero p _ | one p _ | restore p | ping p | again p _ =>
    exact .same (same (by simp [p])) (fun k => by
      simpa [p,raw,flag,Phase.cost] using hb k)

end

end TruthMines.Results.SwapUpper
