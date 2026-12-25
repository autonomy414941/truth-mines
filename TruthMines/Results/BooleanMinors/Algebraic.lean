module

public import TruthMines.Results.BooleanMinors.Degree
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public noncomputable section

namespace TruthMines.Results.BooleanMinors

open Finset
variable {I : Type} {d : ℕ} {f : Op I}

theorem Low.coordinate (i : I) (h : Low d f) :
    Low (d+1) (fun x => x i * f x) := by
  induction d generalizing f with
  | zero =>
    have : f = fun _ => 0 := funext h
    simp [this,low_zero]
  | succ d ih =>
    intro u
    have hu : Low (d+1) (fun x => u i * f (x+u)) := by
      rcases bits (u i) with e|e
      · simp [e,low_zero]
      simpa [e] using h.shift u
    convert (ih (h u)).add hu using 1
    ext x; simp only [diff,Pi.add_apply,add_mul,mul_add]; abel

theorem monomial_degree (s : Finset I) : Low (s.card+1) (fun x : I → Bit => ∏ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using low_const (V := I → Bit) 1
  | @insert i s hi ih =>
    simpa [card_insert_of_notMem hi,prod_insert hi] using ih.coordinate i

theorem DegreeLE.low (h : DegreeLE d f) : Low (d+1) f := by
  classical
  obtain ⟨S,hS,he⟩ := h
  rw [funext he]
  clear he
  induction S using Finset.induction_on with
  | empty => simp [low_zero]
  | @insert s S hs ih =>
    have ha := (monomial_degree s).le (Nat.succ_le_succ (hS s (mem_insert_self _ _)))
    have hb := ih (fun t ht => hS t (mem_insert_of_mem ht))
    simpa [sum_insert hs] using ha.add hb

end TruthMines.Results.BooleanMinors
