module

public import TruthMines.Results.MetricVoting.ThreeTypes.Receipts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The bound for an eligible prefix, before cutting off exceptional slots -/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.ThreeTypes.Prefix

open Finset
open scoped Classical

variable {J : Type} [Fintype J] {u y z t e : J → ℝ} {v w d : J → ℕ} {R : J → J → Prop}
  {α β γ m c : ℝ}

theorem value_mono (he : ∀ i, 0 ≤ e i) (le : ∀ i, t i ≤ u i) :
    value e t ≤ value e u :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (le i) (he i)

theorem value_scale (a : ℝ) (s y : J → ℝ) :
    value (fun i => a*s i) y = a*value s y := by
  unfold value
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem k_eq (β c : ℝ) :
    (1-2*β)/6 - ((1-2*β)/6 + (β+c)/2)/8 = (7-17*β-3*c)/48 := by ring

/-- Average the column bounds over initial parts in order w.
No condition on the support of z, other than z ≤ u, is needed. -/
theorem eligible (wait : Wait v w d R) (hv : Function.Injective v)
    (hw : Function.Injective w) (hd : Function.Injective d)
    (hu : ∀ i, 0 ≤ u i) (hz : ∀ i, 0 ≤ z i) (le : ∀ i, z i ≤ u i)
    (he : ∀ j, 0 ≤ e j) (f : First w u y)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hg : 0 ≤ γ) (hs : α+β+γ = 1)
    (hc : 0 ≤ c) (ac : α ≤ γ+c) (bc : 17*β+3*c ≤ 7)
    (test : ∀ j, 0 < y j →
      m ≤ α*start u v j + β*start u w j + γ*(start u d j - mass u) +
        α*incoming z R j + e j) :
    mass y * (m + (7-17*β-3*c)/48 * mass y) ≤
      α * value (cut u v w) y + 3*value e u := by
  let S := fun j => α * cut u v w j
  have E : 0 ≤ value e u := sum_nonneg fun j _ => mul_nonneg (hu j) (he j)
  rw [← k_eq,← value_scale]
  apply integrated hw f S (by linarith only [hb,hc]) (by linarith only [bc,hc]) E
  · intro t ft lt
    have low (j : J) (hp : 0 < t j) :
        m ≤ S j + (β+c)*start u w j + e j := by
      obtain ⟨enn,ew,ed⟩ := wait.point hu hz le j
      have sv : start u v j ≤ cut u v w j :=
        (le_add_of_nonneg_right (hu j)).trans (cut_ge u v w j)
      unfold S
      linarith only [test j (hp.trans_le (lt j)),mul_le_mul_of_nonneg_left sv ha,
        mul_le_mul_of_nonneg_left ed hg,mul_le_mul_of_nonneg_left ew hc,
        mul_le_mul_of_nonneg_right ac enn]
    have avg : m * mass t ≤ value S t + (β+c)*value (start u w) t + value e t := by
      unfold value mass
      simp only [mul_sum,← sum_add_distrib]
      refine sum_le_sum fun j _ => ?_
      rcases (ft.nn j).eq_or_lt with h|hp
      · simp [← h]
      linarith only [mul_le_mul_of_nonneg_left (low j hp) hp.le]
    have mom : value (start u w) t ≤ (mass t)^2/2 := ft.moment
    linarith only [avg,mul_le_mul_of_nonneg_left mom (add_nonneg hb hc),value_mono he ft.le]
  · intro t ft lt i hi
    have avg : m * mass t ≤ α*value (start u v) t + β*value (start u w) t +
        γ*(value (start u d) t - mass t * mass u) + α*value (incoming z R) t +
        value e t := by
      unfold value
      unfold mass
      rw [sum_mul]
      simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
      refine sum_le_sum fun j _ => ?_
      rcases (ft.nn j).eq_or_lt with h|hp
      · simp [← h]
      have h := test j (hp.trans_le (lt j))
      unfold mass at h
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left h hp.le]
    have vm : value (start u v) t ≤ mass t * cut u v w i - (mass t)^2/2 :=
      end_moment hu ft.nn ft.le hv fun j hj =>
        (cut_ge u v w j).trans (cut_mono u v (hi.2 j hj))
    have wm : value (start u w) t ≤ (mass t)^2/2 := ft.moment
    have dm : value (start u d) t ≤ mass t * mass u - (mass t)^2/2 :=
      end_moment hu ft.nn ft.le hd fun j _ => finish_le hu hd j
    unfold S
    rw [value_scale]
    linarith only [avg,mul_le_mul_of_nonneg_left vm ha,mul_le_mul_of_nonneg_left wm hb,
      mul_le_mul_of_nonneg_left dm hg,mul_le_mul_of_nonneg_left (wait.initial hu hv hz le ft hi) ha,
      value_mono he ft.le,congrArg (fun q : ℝ => q*(mass t)^2) hs]

end TruthMines.MetricVoting.ThreeTypes.Prefix

end
