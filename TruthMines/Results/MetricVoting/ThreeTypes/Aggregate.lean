module

public import TruthMines.Results.MetricVoting.ThreeTypes.Cutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Grouping the nonleader columns by positions relative to the leaders -/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.ThreeTypes.Prefix

open Finset
open scoped Classical

variable {J : Type} [Fintype J] {u z : J → ℝ} {a x h b : Vec} {σ : J → Slot} {O : I → I → ℕ}
  {R : J → J → Prop} {M : ℝ} {P : I → J → ℕ} {v w d : I}

def group (σ : J → Slot) (u : J → ℝ) (s : Slot) : ℝ :=
  ∑ j, if σ j = s then u j else 0

theorem group_nn (σ : J → Slot) (hu : ∀ i, 0 ≤ u i) (s : Slot) : 0 ≤ group σ u s :=
  sum_nonneg fun j _ => by split <;> simp [hu]

theorem group_allowed (ok : ∀ j, Allowed O (σ j)) (u : J → ℝ)
    (s : Slot) (hn : ¬Allowed O s) : group σ u s = 0 := by
  have ne (j : J) : σ j ≠ s := fun hr => hn (hr ▸ ok j)
  simp [group,ne]

theorem total_group (σ : J → Slot) (u : J → ℝ) : ThreeTypes.total (group σ u) = mass u := by
  unfold ThreeTypes.total group
  rw [sum_comm]
  simp [mass]

theorem regroup (σ : J → Slot) (u : J → ℝ) (g : Slot → ℝ) :
    ∑ s, group σ u s * g s = value (fun j => g (σ j)) u := by
  simp only [group,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp [value]

theorem weight_group (σ : J → Slot) (u : J → ℝ) (q : Slot → Prop) :
    weight (group σ u) q = amount u (fun j => q (σ j)) :=
  regroup σ u (fun s => mark (q s))

def ranks (a : Vec) (P : I → J → ℕ) (u : J → ℝ) (j : J) : ℝ :=
  ∑ i, a i * start u (P i) j

theorem average (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1) (hu : ∀ j, 0 ≤ u j)
    {r : J → ℝ} (test : ∀ j, M ≤ ranks a P u j + r j) :
    mass u * M ≤ (mass u)^2/2 + value r u := by
  have h : value (ranks a P u) u ≤ (mass u)^2/2 := by
    unfold value ranks
    simp only [mul_sum,mul_left_comm (u _) (a _)]
    rw [sum_comm]
    simp only [← mul_sum]
    calc
      _ ≤ ∑ i, a i*((mass u)^2/2) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (first_moment hu (P i)) (ha i)
      _ = _ := by rw [← sum_mul,hs,one_mul]
  refine le_trans ?_ (add_le_add_left h _)
  unfold mass value
  rw [sum_mul,← sum_add_distrib]
  exact sum_le_sum fun j _ => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (test j) (hu j)

private theorem loss (σ : J → Slot) (u z : J → ℝ) (R : J → J → Prop)
    (a x h b : Vec) (v d : I) :
    value (fun j => income a x h b (σ j) + a v * incoming z R j -
      a v * b d * mark (past (σ j) v d)) u =
    value (fun j => income a x h b (σ j)) u + a v * value (incoming z R) u -
      a v * b d * (mass u - amount u (fun j => ¬past (σ j) v d)) := by
  unfold value mass amount
  rw [← sum_sub_distrib,mul_sum,← sum_add_distrib,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases hj : past (σ j) v d <;> simp [mark,hj] <;> ring

theorem saved (wait : Wait (P v) (P w) (P d) R) (hv : Function.Injective (P v))
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (hu : ∀ j, 0 ≤ u j) (hz : ∀ j, 0 ≤ z j) (eq : mass z = b d)
    (test : ∀ j, target ref a x h b (mass u) ≤ ranks a P u j +
      (income a x h b (σ j) + a v * incoming z R j - a v * b d * mark (past (σ j) v d))) :
    a v * value (cut u (P v) (P w)) z ≤
      surplus a x h b (group σ u) + a v * b d * amount u (fun j => ¬past (σ j) v d) := by
  have h₁ := average ha hs hu test
  rw [loss σ u z R a x h b v d] at h₁
  have h₂ := wait.total hu hv hz
  rw [eq] at h₂
  unfold surplus
  rw [total_group,regroup]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ (ha v)]

theorem check (tr : Three v w d) (wait : Wait (P v) (P w) (P d) R)
    (hinj : ∀ i, Function.Injective (P i))
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (hu : ∀ j, 0 ≤ u j) (hz : ∀ j, 0 ≤ z j) (eq : mass z = b d) (le : ∀ j, z j ≤ u j)
    (hp : Initial (P w) (fun j => front (σ j) w))
    (hq : Initial (P v) (fun j => σ j v d = false))
    {c : ℝ} (hc : 0 ≤ c) (ac : a v ≤ a d+c) (bc : 17*a w+3*c ≤ 7)
    (test : ∀ j, target ref a x h b (mass u) ≤ ranks a P u j +
      (income a x h b (σ j) + a v * incoming z R j - a v * b d * mark (past (σ j) v d))) :
    PrefixCheck a x h b (group σ u) v w d c := by
  let B := (∑ i, a i*x i) + a v*x w
  let m := target ref a x h b (mass u) - B - a d*mass u
  let err (s : Slot) := mark (front s w ∧ s v d = false) *
    max 0 (income a x h b s - B - a v*b d*mark (past s v d))
  let e (j : J) := err (σ j)
  have he (j : J) : 0 ≤ e j := mul_nonneg (mark_nonneg _) (le_max_left _ _)
  have step (j : J) (h₁ : front (σ j) w) (h₂ : σ j v d = false) :
      m ≤ a v*start u (P v) j + a w*start u (P w) j + a d*(start u (P d) j - mass u) +
        a v*incoming z R j + e j := by
    have low : income a x h b (σ j) - B - a v*b d*mark (past (σ j) v d) ≤ e j := by
      simp only [e,err,mark,h₁,h₂,true_and,ite_true,one_mul]
      exact le_max_right _ _
    have hi := test j
    unfold ranks at hi
    rw [tr.sum] at hi
    unfold m
    linarith only [hi,low]
  have low := cutoff wait (hinj v) (hinj w) (hinj d) hu hz le he hp hq
    (ha v) (ha w) (ha d) ((tr.sum a).symm.trans hs) hc ac bc step
  dsimp only at low
  rw [eq] at low
  have high := saved wait (hinj v) ha hs hu hz eq test
  unfold PrefixCheck
  dsimp only
  rw [total_group,weight_group,weight_group,weight_group]
  have er : (∑ s, group σ u s * mark (front s w ∧ s v d = false) *
      max 0 (income a x h b s - B - a v*b d*mark (past s v d))) = value e u := by
    simp only [mul_assoc (group σ u _)]
    exact regroup σ u err
  rw [er]
  exact low.trans (by linarith only [high])

end TruthMines.MetricVoting.ThreeTypes.Prefix

end
