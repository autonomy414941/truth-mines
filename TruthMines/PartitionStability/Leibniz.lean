import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
Leibniz expansion with two disjoint lists of variables for each summand.
We only differentiate once in each slot, including in small characteristic.
-/

open Finset MvPolynomial

namespace TruthMines.PartitionStability

noncomputable section

variable {V K : Type} [Field K] {n : ℕ}

def diff (x : Fin n → V) : List (Fin n) → MvPolynomial V K → MvPolynomial V K
  | [], P => P
  | i :: l, P => diff x l (pderiv (x i) P)

theorem diff_add (x : Fin n → V) (l : List (Fin n)) (P Q : MvPolynomial V K) :
    diff x l (P+Q) = diff x l P + diff x l Q := by
  induction l generalizing P Q with
  | nil => rfl
  | cons i l ih => simp only [diff,map_add,ih]

theorem diff_sum {I : Type} [Fintype I] (x : Fin n → V) (l : List (Fin n))
    (P : I → MvPolynomial V K) :
    diff x l (∑ i, P i) = ∑ i, diff x l (P i) := by
  induction l generalizing P with
  | nil => rfl
  | cons i l ih => simp only [diff,map_sum,ih]

theorem diff_factor (x : Fin n → V) (l : List (Fin n)) (P Q : MvPolynomial V K)
    (hp : ∀ i, pderiv (x i) P = 0) : diff x l (P*Q) = P * diff x l Q := by
  induction l generalizing Q with
  | nil => rfl
  | cons i l ih => simp only [diff,pderiv_mul,hp,zero_mul,zero_add,ih]

theorem diff_congr (x y : Fin n → V) (l : List (Fin n))
    (h : ∀ i ∈ l, x i = y i) (P : MvPolynomial V K) : diff x l P = diff y l P := by
  induction l generalizing P with
  | nil => rfl
  | cons i l ih =>
    rw [diff,diff,h i (by simp)]
    exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _

theorem distribute (V K : Type) [Field K] (l : List (Fin n)) (hl : l.Nodup) :
    ∃ (I : Type) (_ : Fintype I) (u v : I → List (Fin n)),
      Fintype.card I = 2 ^ l.length ∧
      (∀ a, u a ⊆ l ∧ v a ⊆ l ∧ ∀ i ∈ u a, i ∉ v a) ∧
      ∀ (x : Fin n → V) (P Q : MvPolynomial V K),
        diff x l (P*Q) = ∑ a, diff x (u a) P * diff x (v a) Q := by
  induction l with
  | nil => exact ⟨Unit,inferInstance,fun _ => [],fun _ => [],by simp,by simp,by simp [diff]⟩
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    obtain ⟨I,hI,u,v,hc,hu,he⟩ := ih hl
    refine ⟨I ⊕ I,inferInstance,Sum.elim (fun a => i :: u a) u,
      Sum.elim v (fun a => i :: v a),by simp [hc,pow_succ,mul_two],?_,?_⟩
    · rintro (a|a) <;> obtain ⟨h₁,h₂,h₃⟩ := hu a
      · refine ⟨List.cons_subset_cons _ h₁,List.subset_cons_of_subset _ h₂,?_⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl|hj
        · exact fun h => hi (h₂ h)
        · exact h₃ j hj
      · refine ⟨List.subset_cons_of_subset _ h₁,List.cons_subset_cons _ h₂,?_⟩
        intro j hj h
        rcases List.mem_cons.mp h with rfl|h
        · exact hi (h₁ hj)
        · exact h₃ j hj h
    · intro x P Q
      simp only [diff, pderiv_mul, diff_add, he, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

end
end TruthMines.PartitionStability
