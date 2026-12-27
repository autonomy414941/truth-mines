module

public import TruthMines.Results.SwapUpper.Descent

/-!
# Finishing an interrupted attempt

After arbitrary interference, a notification list can still be
drained and an interrupted probe can still restore its bit. A
partial collection leads either to a restart, a decision, or
one possibly stale write followed by a fresh collection.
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

variable {b : Bool} {xs : List (Addr n l)} {js : List (Fin n)}

theorem send_any (b : Bool) (x : Addr n l) (js : List (Fin n))
    (h : Finishes B i d u false (.scan xs w)) :
    Finishes B i d u b (.tell x js xs w) := by
  induction js generalizing b with
  | nil =>
    apply Finishes.check rfl
    cases b
    · exact h
    exact finishes_fresh ..
  | cons j js ih => exact .ping rfl (ih _)

theorem put_any (B : Book n q l) (i : Fin n) (d : Fin q) (u : Bank n l)
    (b : Bool) (x : Addr n l) (r : Bool) : Finishes B i d u b (.put x r) := by
  apply Finishes.swap rfl
  exact send_any _ _ _ (finishes_fresh ..)

theorem plan_any (B : Book n q l) (i : Fin n) (d : Fin q) (u w : Bank n l) :
    Finishes B i d u false (B.plan d w) := by
  have h := B.plan_spec d w
  generalize he : B.plan d w = s at *
  cases h with
  | endRun => exact .done
  | _ => exact put_any ..

theorem scan_any (B : Book n q l) (i : Fin n) (d : Fin q) (u w : Bank n l)
    (b : Bool) (xs : List (Addr n l)) : Finishes B i d u b (.scan xs w) := by
  induction xs generalizing u w b with
  | nil =>
    apply Finishes.check rfl
    cases b
    · exact plan_any ..
    exact finishes_fresh ..
  | cons x xs ih =>
    apply Finishes.swap rfl
    cases u x with
    | false => exact send_any _ _ _ (ih _ _ _)
    | true =>
      apply Finishes.swap rfl
      exact send_any _ _ _ (ih _ _ _)

theorem finishes (B : Book n q l) (i : Fin n) (d : Fin q) (u : Bank n l)
    (b : Bool) (s : Phase n q l) : Finishes B i d u b s := by
  cases s with
  | scan => exact scan_any ..
  | restore =>
    apply Finishes.swap rfl
    exact send_any _ _ _ (scan_any ..)
  | tell => exact send_any _ _ _ (scan_any ..)
  | put => exact put_any ..
  | done => exact .done

theorem obstructionFree (B : Book n q l) : B.machine.ObstructionFree := by
  intro a w i
  obtain ⟨t,v,h⟩ := (finishes B i (a i) _ _ _).realize (c := B.machine.run a w) rfl rfl rfl
  exact ⟨t,v,by rwa [Protocol.Returns,Protocol.run,List.foldl_append]⟩

end

end TruthMines.Results.SwapUpper
