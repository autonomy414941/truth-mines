import TruthMines.PartitionStability.Block
import TruthMines.PartitionStability.Leibniz

/-! Recover the original tensor entries as mixed derivatives at any point,
even after translating every coordinate variable by a constant. -/

open Finset MvPolynomial

namespace TruthMines.PartitionStability

noncomputable section

variable {V K ι ο : Type} [Field K] {n : ℕ}

def shift (e : Fin n × ι → V) (a : Fin n → ι → K) (i : Fin n) (j : ι) :=
  X (e (i,j)) + C (a i j)

theorem pderiv_away {e : Fin n × ι → V} (he : Function.Injective e)
    (a : Fin n → ι → K) (x f : Fin n → ι) (i : Fin n) (s : Finset (Fin n)) (hi : i ∉ s) :
    pderiv (e (i,x i)) (∏ j ∈ s, shift e a j (f j)) = 0 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    simp only [mem_insert,not_or] at hi
    have h : e (j,f j) ≠ e (i,x i) := fun h => hi.1 (congrArg Prod.fst (he h)).symm
    rw [prod_insert hj,pderiv_mul,ih hi.2]
    simp [shift,pderiv_X_of_ne h]

open scoped Classical in
theorem recover_word {e : Fin n × ι → V} (he : Function.Injective e)
    (a : Fin n → ι → K) (x f : Fin n → ι) (l : List (Fin n)) (hl : l.Nodup) :
    diff (fun i => e (i,x i)) l (∏ j ∈ l.toFinset, shift e a j (f j)) =
      if ∀ j ∈ l, f j = x j then 1 else 0 := by
  classical
  induction l with
  | nil => simp [diff]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hh : i ∉ l.toFinset := by simpa
    rw [diff, List.toFinset_cons, prod_insert hh, pderiv_mul, pderiv_away he a x f i _ hh,
      mul_zero, add_zero]
    by_cases h : f i = x i
    · simp [shift,h,show diff (fun i => e (i,x i)) l
        (∏ j ∈ l.toFinset, (X (e (j,f j)) + C (a j (f j)))) = _ from ih hl]
    · have hne : e (i,f i) ≠ e (i,x i) := fun hz => h (congrArg Prod.snd (he hz))
      have hz : diff (fun i => e (i,x i)) l (0 : MvPolynomial V K) = 0 := by
        simpa using diff_factor (fun i => e (i,x i)) l (0 : MvPolynomial V K) 0 (by simp)
      simp [shift,pderiv_X_of_ne hne,h,hz]

theorem recover [Fintype ι] {e : Fin n × ι → V} (he : Function.Injective e)
    (T : Tensor n ι ο K) (a : Fin n → ι → K) (x : Fin n → ι) (o : ο) :
    diff (fun i => e (i,x i)) univ.toList (polynomial T (shift e a) o) = C (T x o) := by
  classical
  have hh (f : Fin n → ι) :
      diff (fun i => e (i,x i)) univ.toList (∏ j, shift e a j (f j)) =
      if f = x then 1 else 0 := by
    simpa [funext_iff] using recover_word he a x f univ.toList univ.nodup_toList
  rw [polynomial,diff_sum]
  have hc (f : Fin n → ι) : diff (fun i => e (i,x i)) univ.toList
      (C (T f o) * ∏ j, shift e a j (f j)) = C (T f o) * (if f = x then 1 else 0) := by
    rw [diff_factor _ _ _ _ (by simp),hh]
  simp [hc]

end
end TruthMines.PartitionStability
