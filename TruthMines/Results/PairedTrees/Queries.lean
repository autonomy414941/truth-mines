module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Bounded adaptive exposures on a finite sample space.

A successful trial can make up to n queries. At each query at least
a fraction p of the remaining outcomes have an acceptable answer.
The acceptable answers and the subsequent queries may depend on the
entire history. -/

@[expose] public noncomputable section

open scoped Classical
open Finset
namespace TruthMines.Results.PairedTrees

abbrev History (Q I : Type) := List (Q × I)

variable {Ω Q I : Type} [Fintype Ω] {eval : Ω → Q → I} {p : ℝ}

/-- Outcomes consistent with all answers in a history. -/
def pool (eval : Ω → Q → I) (h : History Q I) : Finset Ω :=
  univ.filter fun ω => ∀ r ∈ h, eval ω r.1 = r.2

@[simp] theorem mem_pool {h : History Q I} {ω : Ω} :
    ω ∈ pool eval h ↔ ∀ r ∈ h, eval ω r.1 = r.2 := by simp [pool]

theorem pool_cons (eval : Ω → Q → I) (h : History Q I) (q : Q) (i : I) :
    pool eval ((q, i) :: h) = (pool eval h).filter (fun ω => eval ω q = i) := by
  ext
  simp [and_comm]

/-- A strategy attaining the prescribed property of the final history. -/
inductive Trial (eval : Ω → Q → I) (p : ℝ) (goal : History Q I → Prop) :
    History Q I → ℕ → Prop
  | done {h n} (hg : goal h) : Trial eval p goal h n
  | ask {h n} (q : Q) (ok : Finset I)
      (mass : p * (pool eval h).card ≤
        (((pool eval h).filter (fun ω => eval ω q ∈ ok)).card : ℝ))
      (next : ∀ i ∈ ok, Trial eval p goal ((q, i) :: h) n) :
      Trial eval p goal h (n + 1)

namespace Trial

variable {g k : History Q I → Prop} {n m : ℕ} {h : History Q I}

theorem pad (ht : Trial eval p g h n) (m : ℕ) :
    Trial eval p g h (m + n) := by
  induction ht with
  | done h => exact .done h
  | ask q f mass _ ih =>
    rw [← Nat.add_assoc]
    exact .ask q f mass ih

theorem bind (ht : Trial eval p g h n)
    (step : ∀ h', h'.length ≤ h.length + n → g h' → Trial eval p k h' m) :
    Trial eval p k h (n + m) := by
  induction ht with
  | @done h n hg =>
    exact (step h (Nat.le_add_right ..) hg).pad n
  | @ask h n q f mass _ ih =>
    rw [Nat.add_right_comm n 1 m]
    refine .ask q f mass fun i hi => ih i hi ?_
    intro h' hlen
    simp only [List.length_cons] at hlen
    exact step h' (by omega)

theorem imp (ht : Trial eval p g h n) (step : ∀ h', g h' → k h') :
    Trial eval p k h n := by
  exact ht.bind (m := 0) fun h' _ hg => .done (step h' hg)

end Trial

end TruthMines.Results.PairedTrees
