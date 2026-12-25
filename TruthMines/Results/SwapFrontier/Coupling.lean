module

public import TruthMines.Results.SwapFrontier.Model

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Coupling two executions of an arbitrary protocol

For the converse direction we formalize the erasure argument of
Ovens. A matched process that first distinguishes two histories
has just overwritten a differing address.
-/

@[expose] public section

namespace TruthMines.Results.SwapFrontier

open Finset Function

variable {n m k : ℕ} {S : Type}

namespace Protocol

variable {P : Protocol n m S} {x y : State n m S} {i j : Fin n}
  {u v : Fin n → ℕ} {w z : List (Fin n)}

def distance (x y : Fin m → ℕ) := ∑ a, if x a = y a then 0 else 1

theorem distance_le (x y : Fin m → ℕ) : distance x y ≤ m := by
  have le : distance x y ≤ ∑ _ : Fin m, 1 := by
    refine sum_le_sum fun _ _ => ?_
    split <;> decide
  simpa using le

theorem overwrite (a : Fin m) (d : ℕ) (u v : Fin m → ℕ) :
    distance (update u a d) (update v a d) + (if u a = v a then 0 else 1) =
      distance u v := by
  unfold distance
  rw [← sum_erase_add _ _ (mem_univ a),← sum_erase_add _ (fun j =>
    if u j = v j then (0 : ℕ) else 1) (mem_univ a)]
  simp only [update_self,↓reduceIte,add_zero]
  congr 1
  exact sum_congr rfl fun j hj => by simp [update_of_ne (mem_erase.mp hj).1]

theorem coupled (P : Protocol n m S) (same : x.pc i = y.pc i) :
    distance (P.step x i).mem (P.step y i).mem ≤ distance x.mem y.mem ∧
    ((P.step x i).pc i = (P.step y i).pc i ∨
      distance (P.step x i).mem (P.step y i).mem < distance x.mem y.mem) := by
  by_cases run : P.output i (y.pc i) = none <;> simp only [step,same,run,↓reduceIte]
  · cases P.next i (y.pc i) with
    | internal => simp
    | swap a d f =>
      have h := overwrite a d x.mem y.mem
      simp only [update_self]
      by_cases e : x.mem a = y.mem a
      · rw [ite_eq_left e] at h
        exact ⟨by omega,.inl (congrArg f e)⟩
      rw [ite_eq_right e] at h
      exact ⟨by omega,.inr (by omega)⟩
  exact ⟨le_rfl,.inl trivial⟩

theorem untouched (P : Protocol n m S) (u : Fin n → ℕ) (w z : List (Fin n))
    (absent : j ∉ z) : (P.run u (w ++ z)).pc j = (P.run u w).pc j := by
  induction z using List.reverseRecOn with
  | nil => simp
  | append_singleton z i ih =>
    simp only [List.mem_append,List.mem_singleton,not_or] at absent
    rw [← List.append_assoc,append,other _ _ absent.2,ih absent.1]

theorem fresh (P : Protocol n m S) (u : Fin n → ℕ) (absent : i ∉ w) :
    (P.run u w).pc i = P.start i (u i) := by
  simpa [run,first] using P.untouched u [] w absent

theorem copy (P : Protocol n m S) (eq : ∀ i ∈ w, u i = v i) :
    (P.run u w).mem = (P.run v w).mem ∧
    ∀ j, u j = v j → (P.run u w).pc j = (P.run v w).pc j := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨rfl,fun _ e => congrArg (P.start _) e⟩
  | append_singleton w i ih =>
    obtain ⟨mem,pc⟩ := ih (fun j hj => eq j (List.mem_append_left _ hj))
    have same := pc i (eq i (by simp))
    rw [append,append]
    constructor
    · simp only [step,same,mem]
      split
      · split <;> rfl
      exact mem
    intro j e
    by_cases ne : j = i
    · subst j
      simp only [step,same,mem]
      split
      · split <;> simp
      exact same
    rw [other _ _ ne,other _ _ ne,pc _ e]

end Protocol
end TruthMines.Results.SwapFrontier
