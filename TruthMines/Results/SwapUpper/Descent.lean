module

public import TruthMines.Results.SwapUpper.Solo

/-!
# Solo descent from a fresh scan

When helping, every change sets a missing mark. Otherwise a step
removes a mark or decreases the distance to the process's own word.
The first regime is closed under solo changes. Its measure is
smaller than every value of the second regime's measure.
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

open Classical in
def potential (B : Book n q l) (d : Fin q) (u : Bank n l) :=
  if B.Promote d u then 6*n+1-count u
  else 6*n+2 + count u + gap (data u) (B.word d)

theorem descend {b : Bool} (h : B.Plan d u (.put x b)) :
    potential B d (update u x b) < potential B d u := by
  unfold potential
  cases h with
  | @more h y e =>
    have up := count_more e
    have le := count_le (update u (.inr y) true)
    have ready : B.Promote d (update u (.inr y) true) := by
      rcases h with high|own
      · exact .inl (high.trans up)
      exact .inr (by simpa)
    rw [ite_eq_left ready,ite_eq_left h]
    omega
  | less no e =>
    have down := count_less e
    rw [ite_eq_right no,data_mark]
    split <;> omega
  | @change no _ y e =>
    have down := gap_correct e
    rw [ite_eq_right no,count_bit,data_bit]
    split <;> omega

theorem finishes_fresh (B : Book n q l) (i : Fin n) (d : Fin q) (u : Bank n l) :
    Finishes B i d u false (fresh n q l) := by
  induction size : potential B d u using Nat.strong_induction_on generalizing u with
  | h m ih =>
    apply clean_pass (fun x hx => (hx (mem_toList.mpr (mem_univ x))).elim)
    have prep (x b) (h : B.Plan d u (.put x b)) : Finishes B i d u false (.put x b) :=
      after_put (ih _ ((descend h).trans_eq size) _ rfl)
    generalize he : B.plan d u = s
    have plan := B.plan_spec d u
    rw [he] at plan
    cases s with
    | put => exact prep _ _ plan
    | done => exact .done
    | _ => cases plan

end

end TruthMines.Results.SwapUpper
