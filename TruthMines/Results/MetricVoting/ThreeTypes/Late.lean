module

public import TruthMines.Results.MetricVoting.ThreeTypes.Triple
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Charging the pair tests to delays of individual leaders -/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.ThreeTypes

open Finset
open scoped Classical

variable {i j k v : I} {O : I → I → ℕ} {a x h b : Vec} {u : Slot → ℝ}

/-- The total nonleader weight following i on ballots where i is not first. -/
def delay (a : Vec) (u : Slot → ℝ) (i : I) : ℝ :=
  ∑ s, u s * ∑ v, a v * mark (v ≠ i ∧ s v i = true)

theorem delay_nonneg (ha : ∀ v, 0 ≤ a v) (hu : ∀ s, 0 ≤ u s) (i : I) :
    0 ≤ delay a u i :=
  sum_nonneg fun s _ => mul_nonneg (hu s)
    (sum_nonneg fun v _ => mul_nonneg (ha v) (mark_nonneg _))

theorem with_delay (ho : ∀ s, ¬Allowed O s → u s = 0)
    (ha : ∑ v, a v = 1) (x h b : Vec) (i : I) :
    leader O a x h b u i + delay a u i =
      income a x h b (place O i) + (1-a i)*total u := by
  have eq (s : Slot) (hs : Allowed O s) :
      (∑ v, a v * mark (s v i = false)) +
      (∑ v, a v * mark (v ≠ i ∧ s v i = true)) = 1-a i := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ v, (a v - if v = i then a v else 0) := by
        apply sum_congr rfl
        intro v _
        by_cases hv : v = i
        · subst v; simp [hs.1,mark]
        cases he : s v i <;> simp [hv,mark]
      _ = _ := by simp [sum_sub_distrib,ha]
  simp only [leader,delay,weight,total,mul_sum]
  rw [add_assoc,sum_comm,
    ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro s _
  by_cases hs : Allowed O s
  · rw [← eq s hs, mul_comm _ (u s)]
    simp only [mul_add,mul_sum,mul_left_comm (a _) (u _)]
  simp [ho s hs]

def basic (x h b : Vec) (s : Slot) (v : I) : ℝ :=
  ∑ i, (x i * mark (s v i = true) + (b i+h i) * mark (past s v i))

theorem income_le (ha : ∀ v, 0 ≤ a v) (hh : ∀ d, 0 ≤ h d) (x b : Vec) (s : Slot) :
    income a x h b s ≤ ∑ v, a v * basic x h b s v := by
  apply sum_le_sum
  intro v _
  apply mul_le_mul_of_nonneg_left _ (ha v)
  apply sum_le_sum
  intro i _
  have imp : (v ≠ i ∧ outPair s i) → past s v i := fun H => H.2 v H.1
  linarith only [mul_le_mul_of_nonneg_left (mark_mono imp) (hh i)]

private theorem charge (tr : Three i j k) (s : Slot) (v : I) :
    mark (past s v i) ≤ mark (v ≠ j ∧ s v j = true) + mark (v ≠ k ∧ s v k = true) := by
  by_cases h : past s v i
  · by_cases hv : v = j
    · have h₁ : v ≠ k ∧ s v k = true := ⟨hv ▸ tr.jk,h.2 k tr.ik.symm⟩
      linarith only [mark_one (past s v i),mark_nonneg (v ≠ j ∧ s v j = true),
        show mark (v ≠ k ∧ s v k = true) = 1 by simp [mark,h₁]]
    · have h₁ : v ≠ j ∧ s v j = true := ⟨hv,h.2 j tr.ij.symm⟩
      linarith only [mark_one (past s v i),mark_nonneg (v ≠ k ∧ s v k = true),
        show mark (v ≠ j ∧ s v j = true) = 1 by simp [mark,h₁]]
  rw [show mark (past s v i) = 0 by simp [mark,h]]
  exact add_nonneg (mark_nonneg _) (mark_nonneg _)

private theorem pure (s : Slot) (v i : I) :
    mark (s v i = true) ≤ (if v = i then (1:ℝ) else 0) + mark (v ≠ i ∧ s v i = true) := by
  by_cases H : v = i
  · subst v
    cases s i i <;> simp [mark]
  · simp [H]

private theorem basic_charge (tr : Three i j k) (s : Slot) (v : I)
    (hx : ∀ i, 0 ≤ x i) (hh : ∀ i, 0 ≤ h i) (hb : ∀ i, 0 ≤ b i) :
    let E := fun d => b d+h d
    let H := E i+E j+E k
    basic x h b s v ≤
      (∑ d, (if v = d then x d else 0)) +
      (x i+E j+E k)*mark (v ≠ i ∧ s v i = true) +
      (x j+H)*mark (v ≠ j ∧ s v j = true) +
      (x k+H)*mark (v ≠ k ∧ s v k = true) := by
  dsimp only [basic]
  rw [tr.sum,tr.sum]
  have hi := mul_le_mul_of_nonneg_left (pure s v i) (hx i)
  have hj := mul_le_mul_of_nonneg_left (pure s v j) (hx j)
  have hk := mul_le_mul_of_nonneg_left (pure s v k) (hx k)
  simp only [mul_add,mul_ite,mul_one,mul_zero] at hi hj hk
  have e (d : I) := add_nonneg (hb d) (hh d)
  linarith only [hi,hj,hk,
    mul_le_mul_of_nonneg_left (charge tr s v) (e i),
    mul_le_mul_of_nonneg_left (charge tr.rot s v) (e j),
    mul_le_mul_of_nonneg_left (charge tr.rot.rot s v) (e k),
    mul_nonneg (e j) (mark_nonneg (v ≠ j ∧ s v j = true)),
    mul_nonneg (e k) (mark_nonneg (v ≠ k ∧ s v k = true))]

theorem average_charge (tr : Three i j k) (ha : ∀ v, 0 ≤ a v)
    (hx : ∀ i, 0 ≤ x i) (hh : ∀ i, 0 ≤ h i) (hb : ∀ i, 0 ≤ b i) (hu : ∀ s, 0 ≤ u s) :
    let E := fun d => b d+h d
    let H := E i+E j+E k
    ∑ s, u s * income a x h b s ≤
      total u * (a i*x i+a j*x j+a k*x k) +
      (x i+E j+E k)*delay a u i + (x j+H)*delay a u j + (x k+H)*delay a u k := by
  intro E H
  have K (s : Slot) : income a x h b s ≤
      (∑ v, a v*x v) +
      (x i+E j+E k)*(∑ v, a v*mark (v ≠ i ∧ s v i = true)) +
      (x j+H)*(∑ v, a v*mark (v ≠ j ∧ s v j = true)) +
      (x k+H)*(∑ v, a v*mark (v ≠ k ∧ s v k = true)) := by
    refine le_trans (income_le ha hh x b s) ?_
    simp only [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro v _
    have hv := basic_charge tr s v hx hh hb
    simp only [sum_ite_eq,mem_univ,ite_true] at hv
    unfold H E
    linarith only [mul_le_mul_of_nonneg_left hv (ha v)]
  rw [← tr.sum (fun v => a v*x v)]
  unfold total delay
  rw [sum_mul,mul_sum (a:=x i+E j+E k),mul_sum (a:=x j+H),mul_sum (a:=x k+H),
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro s _
  have := mul_le_mul_of_nonneg_left (K s) (hu s)
  linarith only [this]

end TruthMines.MetricVoting.ThreeTypes

end
