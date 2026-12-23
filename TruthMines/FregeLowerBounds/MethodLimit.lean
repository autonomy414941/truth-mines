module

public import TruthMines.FregeLowerBounds.ActiveSubformula

/-!
# The active-subformula method cannot exceed a quadratic bound

Formulas that are essential for a tautology `τ` (their abstraction to a variable destroys
tautologyhood) are subformulas of `τ`. A formula with `n` symbols has exactly `n` subformula
occurrences, each of size at most `n`. Consequently the quantities bounded from below by
`FregeSystem.essential_bound` never exceed `|τ|` (for lines) and `|τ|²` (for symbols):
the method that gives the known `Ω(n)` / `Ω(n²)` Frege bounds is exhausted at the quadratic
barrier (`essential_sum_le_sq`).
-/

@[expose] public section

namespace TruthMines.FregeLowerBounds

variable {B : Basis}

/-- The list of all subformula occurrences. -/
def Formula.subs : Formula B → List (Formula B)
  | .var n => [.var n]
  | .app o args => .app o args :: (List.ofFn fun i => (args i).subs).flatten

theorem Formula.subs_length (A : Formula B) : A.subs.length = A.size := by
  induction A with
  | var n => rfl
  | app o args ih =>
    simp only [Formula.subs, Formula.size, List.length_cons, List.length_flatten, List.map_ofFn]
    rw [List.sum_ofFn, add_comm]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun i _ => ih i)

theorem Formula.size_le_of_mem_subs {A C : Formula B} (h : C ∈ A.subs) : C.size ≤ A.size := by
  induction A with
  | var n =>
    rw [Formula.subs, List.mem_singleton] at h
    rw [h]
  | app o args ih =>
    simp only [Formula.subs, List.mem_cons, List.mem_flatten, List.mem_ofFn] at h
    rcases h with rfl | ⟨l, ⟨i, rfl⟩, hC⟩
    · exact le_rfl
    · calc C.size ≤ (args i).size := ih i hC
        _ ≤ ∑ j, (args j).size :=
          Finset.single_le_sum (f := fun j => (args j).size) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ i)
        _ ≤ (Formula.app o args).size := by simp [Formula.size]

/-- Abstracting a formula that is not a subformula changes nothing. -/
theorem Formula.repl_eq_self_of_not_mem_subs {A σ : Formula B} (q : ℕ) (h : σ ∉ A.subs) :
    A.repl σ q = A := by
  induction A with
  | var n =>
    have hne : Formula.var n ≠ σ := fun h' => h (by rw [← h']; exact List.mem_singleton.2 rfl)
    simp [Formula.repl, hne]
  | app o args ih =>
    have hne : Formula.app o args ≠ σ := fun h' => h (by rw [← h']; exact List.mem_cons_self)
    rw [Formula.repl_app_of_ne q hne]
    congr 1
    funext i
    refine ih i fun hi => h ?_
    simp only [Formula.subs, List.mem_cons, List.mem_flatten, List.mem_ofFn]
    exact Or.inr ⟨_, ⟨i, rfl⟩, hi⟩

/-- **Limit of the method.** For a tautology `τ`, any duplicate-free list `E` of essential
formulas has at most `|τ|` members of total size at most `|τ|²`. Hence
`FregeSystem.essential_bound` cannot yield more than a linear bound on the number of lines or a
quadratic bound on the number of symbols. -/
theorem essential_sum_le_sq {τ : Formula B} (hτ : τ.Tautology) (q : ℕ) (E : List (Formula B))
    (hE : E.Nodup) (hess : ∀ σ ∈ E, ¬ (τ.repl σ q).Tautology) :
    E.length ≤ τ.size ∧ (E.map Formula.size).sum ≤ τ.size ^ 2 := by
  have hsub : E ⊆ τ.subs := by
    intro σ hσ
    by_contra hnot
    exact hess σ hσ (by rw [Formula.repl_eq_self_of_not_mem_subs q hnot]; exact hτ)
  constructor
  · calc E.length ≤ τ.subs.length := (hE.subperm hsub).length_le
      _ = τ.size := τ.subs_length
  · calc (E.map Formula.size).sum ≤ (τ.subs.map Formula.size).sum :=
          sum_map_le_of_nodup_subset _ hE hsub
      _ ≤ (τ.subs.map fun _ => τ.size).sum :=
          List.sum_le_sum fun σ hσ => Formula.size_le_of_mem_subs hσ
      _ = τ.size ^ 2 := by simp [Formula.subs_length, sq]

end TruthMines.FregeLowerBounds
