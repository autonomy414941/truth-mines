module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Small integer stationary weights

For a strictly positive integer matrix, eliminate one state at a
time. The new row sum is the old row sum multiplied by the number
of transitions leaving the eliminated state for the remaining set.
This bounds the size of the integers used in the extension score.
-/

@[expose] public section

open Finset

namespace TruthMines.Results.BoundedCycleReset

variable {ι : Type*}

private lemma balance_aux (s : Finset ι) (D : ι → ι → ℕ) (M : ℕ)
    (hM : 0 < M) (hp : ∀ i ∈ s, ∀ j ∈ s, 0 < D i j)
    (hr : ∀ i ∈ s, ∑ j ∈ s, D i j ≤ M) :
    ∃ z : ι → ℕ, (∀ i ∈ s, 0 < z i ∧ z i ≤ M^(4^#s)) ∧
      ∀ j ∈ s, ∑ i ∈ s, z i * D i j = z j * ∑ i ∈ s, D j i := by
  classical
  induction s using Finset.induction_on generalizing D M with
  | empty => exact ⟨fun _ => 1,by simp⟩
  | @insert k s hk ih =>
    rcases s.eq_empty_or_nonempty with he|hs
    · subst s
      exact ⟨fun _ => 1,by simp; exact Nat.one_le_iff_ne_zero.mpr (by positivity)⟩
    let b := ∑ j ∈ s, D k j
    have hb : 0 < b := sum_pos (fun j hj => hp k (mem_insert_self ..) j
      (mem_insert_of_mem hj)) hs
    have hb' : b ≤ M := by
      have := hr k (mem_insert_self ..)
      rw [sum_insert hk] at this
      exact (Nat.le_add_left _ _).trans this
    let E := fun i j => b * D i j + D i k * D k j
    have hrow (i) : ∑ j ∈ s, E i j = b * ∑ j ∈ insert k s, D i j := by
      simp only [E,sum_add_distrib,← mul_sum,sum_insert hk]
      change _ + D i k * b = _
      ring
    have he (i) (hi : i ∈ s) (j) (hj : j ∈ s) : 0 < E i j :=
      Nat.add_pos_left (Nat.mul_pos hb (hp i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))) _
    have hr' (i) (hi : i ∈ s) : ∑ j ∈ s, E i j ≤ M^2 := by
      rw [hrow,sq]
      exact Nat.mul_le_mul hb' (hr i (mem_insert_of_mem hi))
    obtain ⟨z,hz,hbal⟩ := ih E (M^2) (by positivity) he hr'
    let a := ∑ i ∈ s, z i * D i k
    let w := fun i => if i = k then a else b * z i
    have hw (i) (hi : i ∈ s) : w i = b * z i :=
      ite_eq_right (by rintro rfl; exact hk hi)
    have hwk : w k = a := ite_eq_left rfl
    have ha : 0 < a := sum_pos (fun i hi => Nat.mul_pos (hz i hi).1
      (hp i (mem_insert_of_mem hi) k (mem_insert_self ..))) hs
    have hcard : #s ≤ M := by
      calc
        #s = ∑ _i ∈ s, 1 := by simp
        _ ≤ b := sum_le_sum (fun i hi => hp _ (mem_insert_self ..) i (mem_insert_of_mem hi))
        _ ≤ M := hb'
    let U := (M^2)^(4^#s)
    have hbnd : M * (M * U) ≤ M^(4^#(insert k s)) := by
      have h : 0 < 4^#s := by positivity
      unfold U
      rw [card_insert_of_notMem hk,pow_succ 4,← mul_assoc,← sq,← pow_mul,
        ← pow_add]
      exact Nat.pow_le_pow_right hM (by omega)
    have hau : a ≤ M * (M * U) := by
      calc
        a ≤ ∑ _i ∈ s, M * U := by
          refine sum_le_sum fun i hi => ?_
          rw [mul_comm (z i)]
          have hi' := hr i (mem_insert_of_mem hi)
          rw [sum_insert hk] at hi'
          exact Nat.mul_le_mul ((Nat.le_add_right _ _).trans hi') (hz i hi).2
        _ = #s * (M * U) := by simp
        _ ≤ _ := Nat.mul_le_mul_right _ hcard
    refine ⟨w,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl|hs'
      · rw [hwk]
        exact ⟨ha,hau.trans hbnd⟩
      rw [hw i hs']
      exact ⟨Nat.mul_pos hb (hz i hs').1,
        (Nat.mul_le_mul hb' (hz i hs').2).trans
          ((Nat.le_mul_of_pos_left _ hM).trans hbnd)⟩
    intro j hj
    rw [sum_insert hk,sum_insert hk,hwk,
      sum_congr rfl (fun i hi => congrArg (· * D i j) (hw i hi))]
    rcases mem_insert.mp hj with rfl|hj
    · rw [hwk]
      simp_rw [mul_assoc b,← mul_sum]
      change _ + b * a = a * (_ + b)
      ring
    have hi := hbal j hj
    rw [hrow] at hi
    simp only [E,mul_add,sum_add_distrib] at hi
    rw [hw j hj]
    calc
      _ = (∑ i ∈ s, z i * (b * D i j)) + ∑ i ∈ s, z i * (D i k * D k j) := by
        unfold a
        rw [sum_mul,add_comm]
        congr 1 <;> apply sum_congr rfl <;> intros <;> ring
      _ = _ := by rw [hi,sum_insert hk]; ring

/-- Integer per-input weights for a matrix of positive transition counts. -/
theorem balance [Fintype ι] (D : ι → ι → ℕ) {M : ℕ}
    (hM : 0 < M) (hp : ∀ i j, 0 < D i j) (hr : ∀ i, ∑ j, D i j ≤ M) :
    ∃ z : ι → ℕ, (∀ i, 0 < z i ∧ z i ≤ M^(4^Fintype.card ι)) ∧
      ∀ j, ∑ i, z i * D i j = z j * ∑ i, D j i := by
  simpa using balance_aux univ D M hM (fun i _ j _ => hp i j) (fun i _ => hr i)

end TruthMines.Results.BoundedCycleReset
