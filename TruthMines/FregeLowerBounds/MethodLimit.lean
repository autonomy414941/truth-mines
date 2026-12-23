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

More precisely the total size of all subformula occurrences of `τ` is at most `|τ| · (depth τ + 1)`
(`Formula.sum_size_subs_le`), so for a tautology of depth `D` the method yields at most
`|τ| (D + 1)` symbols (`essential_sum_le_size_mul_depth`): the quadratic bound is an effect of
nesting depth, and for tautologies of logarithmic depth the method gives nothing beyond
`|τ| log |τ|`.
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

/-! ## The limit in terms of depth -/

/-- Depth of a formula: the number of connectives on the longest branch of its syntax tree. -/
def Formula.depth : Formula B → ℕ
  | .var _ => 0
  | .app _ args => 1 + Finset.univ.sup fun i => (args i).depth

/-- The total size of all subformula occurrences is at most `size · (depth + 1)`. -/
theorem Formula.sum_size_subs_le (A : Formula B) :
    (A.subs.map Formula.size).sum ≤ A.size * (A.depth + 1) := by
  induction A with
  | var n => simp [Formula.subs, Formula.size, Formula.depth]
  | app o args ih =>
    have hd : ∀ i, (args i).depth + 1 ≤ (Formula.app o args).depth := fun i => by
      have h : (args i).depth ≤ Finset.univ.sup fun j => (args j).depth :=
        Finset.le_sup (f := fun j => (args j).depth) (Finset.mem_univ i)
      simp only [Formula.depth]
      omega
    have h1 : (((List.ofFn fun i => (args i).subs).flatten).map Formula.size).sum =
        ∑ i, ((args i).subs.map Formula.size).sum := by
      rw [List.map_flatten, List.sum_flatten, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
      rfl
    have h2 : ∑ i, ((args i).subs.map Formula.size).sum ≤
        (∑ i, (args i).size) * (Formula.app o args).depth := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => le_trans (ih i) (Nat.mul_le_mul_left _ (hd i))
    have h3 : (Formula.app o args).size = 1 + ∑ i, (args i).size := rfl
    simp only [Formula.subs, List.map_cons, List.sum_cons]
    rw [h1, h3]
    generalize (∑ i, (args i).size) = S at h2 ⊢
    generalize (Formula.app o args).depth = D at h2 ⊢
    generalize (∑ i, ((args i).subs.map Formula.size).sum) = X at h2 ⊢
    have h4 : (1 + S) * (D + 1) = 1 + S + D + S * D := by
      rw [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one]
      omega
    rw [h4]
    omega

/-- **Limit of the method in terms of depth.** For a tautology `τ` of depth `D`, any
duplicate-free list of essential formulas has total size at most `|τ| (D + 1)`. Hence
`FregeSystem.essential_bound` gives a quadratic bound only for tautologies of linear depth, and
nothing beyond `|τ| log |τ|` for tautologies of logarithmic depth. -/
theorem essential_sum_le_size_mul_depth {τ : Formula B} (hτ : τ.Tautology) (q : ℕ)
    (E : List (Formula B)) (hE : E.Nodup) (hess : ∀ σ ∈ E, ¬ (τ.repl σ q).Tautology) :
    (E.map Formula.size).sum ≤ τ.size * (τ.depth + 1) := by
  have hsub : E ⊆ τ.subs := by
    intro σ hσ
    by_contra hnot
    exact hess σ hσ (by rw [Formula.repl_eq_self_of_not_mem_subs q hnot]; exact hτ)
  exact le_trans (sum_map_le_of_nodup_subset _ hE hsub) τ.sum_size_subs_le

end TruthMines.FregeLowerBounds
