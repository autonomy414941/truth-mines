module

public import TruthMines.Results.BitConsensus.Execution

/-!
# Solo runs through consecutive collects

Halting is witnessed by finitely many steps of the scheduled
worker. Starting at the top of a scan, the next pass reads the
true word. From a fresh start all passes agree, so the process
reaches the plan computed on that word.
-/

@[expose] public section

namespace TruthMines.Results.BitConsensus

open Finset Function

variable {k : ℕ} {a b d l s t u : ℕ} {i j : Worker k} {x y : Bit k} {v z : Bool}

variable {E : Trace k} {P : Finset (Worker k)} {B : Finset (Bit k)} {w : Word k}

inductive Halts (hk : 0 < k) : Word k → Local k → Prop
  | now (w : Word k) (v : Bool) : Halts hk w (.done v)
  | later {w : Word k} {c : Local k} :
      Halts hk (Local.store hk w c) (Local.advance w c) → Halts hk w c

variable {hk : 0 < k} {input : Input k} {σ : Schedule k} {c : Local k}
  {n : ℕ} {ref buf : Word k} {todo : List (Bit k)}

theorem Halts.realize (h : Halts hk w c) (mem : (trace hk input σ).mem t = w)
    (state : pc hk input σ t i = c) (solo : ∀ s ≥ t, σ s = i) :
    ∃ u ≥ t, ∃ v, (protocol hk).Returns input σ u i v := by
  induction h generalizing t with
  | now w v =>
    refine ⟨t,le_rfl,v,?_⟩
    change next hk (pc hk input σ t i) = .done v
    rw [state]
    rfl
  | @later w c _ ih =>
    have e := solo t le_rfl
    have m := tick hk input σ t
    have p := own hk input σ t
    rw [e,mem,state] at m p
    obtain ⟨u,hu,rest⟩ := ih m p (fun s hs => solo s (by omega))
    exact ⟨u,by omega,rest⟩

theorem pass (goal : Halts hk w (finish z n ref w))
    (ok : ∀ x ∉ todo, buf x = w x) :
    Halts hk w (.scan z n ref todo buf) := by
  induction todo generalizing buf with
  | nil =>
    have eq : buf = w := funext (fun x => ok x (by simp))
    subst buf
    exact .later goal
  | cons x todo ih =>
    apply Halts.later
    refine ih (buf := update buf x (w x)) ?_
    intro y hy
    by_cases e : y = x
    · simp [e]
    rw [update_of_ne e]
    exact ok y (by simp [e,hy])

theorem collect_pass (goal : Halts hk w (finish z n ref w)) :
    Halts hk w (collect z n ref) :=
  pass goal (fun x hx => (hx (List.mem_finRange x)).elim)

theorem matching (goal : Halts hk w (plan z w)) (e : n = 0 ∨ ref = w) :
    Halts hk w (collect z n ref) := by
  induction dist : rounds k - n using Nat.strong_induction_on generalizing n ref with
  | h d ih =>
    apply collect_pass
    unfold finish
    rw [ite_eq_left e]
    split
    · exact goal
    exact ih (rounds k - (n+1)) (by omega) (.inr rfl) rfl

theorem from_fresh (goal : Halts hk w (plan z w)) :
    Halts hk w (fresh k z) := matching goal (.inl rfl)

end TruthMines.Results.BitConsensus
