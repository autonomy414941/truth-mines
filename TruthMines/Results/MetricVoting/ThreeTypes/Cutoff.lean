module

public import TruthMines.Results.MetricVoting.ThreeTypes.Eligible
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Cut the w-prefix where its extent on v crosses the last leader -/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.ThreeTypes.Prefix

open Finset
open scoped Classical

variable {J : Type} [Fintype J] {u y z e : J → ℝ} {v w d : J → ℕ} {R : J → J → Prop}
  {α β γ m c : ℝ}

def amount (u : J → ℝ) (q : J → Prop) : ℝ := ∑ i, u i * mark (q i)

theorem amount_nn (hu : ∀ i, 0 ≤ u i) (q : J → Prop) : 0 ≤ amount u q :=
  sum_nonneg fun i _ => mul_nonneg (hu i) (mark_nonneg _)

theorem amount_le (hu : ∀ i, 0 ≤ u i) (q : J → Prop) : amount u q ≤ mass u :=
  sum_le_sum fun i _ => mul_le_of_le_one_right (hu i) (mark_one _)

def Initial (w : J → ℕ) (q : J → Prop) : Prop := ∀ i j, w j < w i → q i → q j

private theorem to_left {q : J → Prop} (hq : Initial v q) (hv : Function.Injective v)
    (hu : ∀ i, 0 ≤ u i) (j : J) (hj : 0 < u j) (h : finish u v j ≤ amount u q) : q j := by
  by_contra hn
  have high : amount u q ≤ start u v j := by
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mark_mono ?_) (hu i)
    intro hi
    rcases lt_trichotomy (v i) (v j) with lt|eq|lt
    · exact lt
    · exact False.elim (hn (hv eq ▸ hi))
    · exact False.elim (hn (hq i j lt hi))
  unfold finish at h
  linarith

private theorem truncate (f : First w u y) (v : J → ℕ) (b : ℝ) :
    ∃ t, First w u t ∧ t ≤ y ∧ (∀ j, 0 < t j → 0 < y j ∧ cut u v w j ≤ b) ∧
      value (cut u v w) t + (mass y - mass t)*b ≤ value (cut u v w) y := by
  let t (j : J) := y j * mark (cut u v w j ≤ b)
  have le (j : J) : t j ≤ y j := mul_le_of_le_one_right (f.nn j) (mark_one _)
  have ok (j : J) (hj : 0 < t j) : 0 < y j ∧ cut u v w j ≤ b := by
    refine ⟨hj.trans_le (le j),?_⟩
    by_contra hn
    simp [t,mark,hn] at hj
  refine ⟨t,⟨fun j => mul_nonneg (f.nn j) (mark_nonneg _),
    fun j => (le j).trans (f.le j),?_⟩,le,ok,?_⟩
  · intro j i hj hi
    obtain ⟨hp,hb⟩ := ok j hj
    have := (cut_mono u v hi.le).trans hb
    simp [t,mark,this,f.full j i hp hi]
  unfold value mass
  rw [← sum_sub_distrib,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rcases le_or_gt (cut u v w i) b with h|h
  · simp [t,mark,h]
  simpa [t,mark,h.not_ge] using mul_le_mul_of_nonneg_left h.le (f.nn i)

private theorem interpolate {k U p b m : ℝ} (hk : 0 ≤ k) (hp : 0 ≤ p) (le : p ≤ U) :
    U * min (m+k*U) (b-k*U) ≤ p*(m+k*p) + (U-p)*b := by
  have h := min_le_left (m+k*U) (b-k*U)
  have h' := min_le_right (m+k*U) (b-k*U)
  linarith only [mul_le_mul_of_nonneg_left h hp,mul_le_mul_of_nonneg_left h' (sub_nonneg.mpr le),
    mul_nonneg hk (sq_nonneg (U-p))]

theorem cutoff (wait : Wait v w d R) (hv : Function.Injective v)
    (hw : Function.Injective w) (hd : Function.Injective d)
    (hu : ∀ i, 0 ≤ u i) (hz : ∀ i, 0 ≤ z i) (le : ∀ i, z i ≤ u i)
    (he : ∀ j, 0 ≤ e j) {p q : J → Prop} (hp : Initial w p) (hq : Initial v q)
    (ha : 0 ≤ α) (hb : 0 ≤ β) (hg : 0 ≤ γ) (hs : α+β+γ = 1)
    (hc : 0 ≤ c) (ac : α ≤ γ+c) (bc : 17*β+3*c ≤ 7)
    (test : ∀ j, p j → q j →
      m ≤ α*start u v j + β*start u w j + γ*(start u d j - mass u) +
        α*incoming z R j + e j) :
    let U := min (mass z) (amount u p)
    let k := (7-17*β-3*c)/48
    U * min (m+k*U) (α*amount u q-k*U) ≤ α*value (cut u v w) z + 3*value e u := by
  let U := min (mass z) (amount u p)
  let k := (7-17*β-3*c)/48
  have hk : 0 ≤ k := by unfold k; linarith only [bc]
  have low : 0 ≤ U := le_min (mass_nn hz) (amount_nn hu p)
  have high : U ≤ amount u p := min_le_right _ _
  obtain ⟨y,fy,eq⟩ := first_exists hu hw low (high.trans (amount_le hu p))
  obtain ⟨t,ft,ty,ok,rest⟩ := truncate fy v (amount u q)
  have ht (j : J) (hj : 0 < t j) := by
    obtain ⟨hy,hb⟩ := ok j hj
    exact test j (fy.inside hw p hp (eq.le.trans high) hy)
      (to_left hq hv hu j (hy.trans_le (fy.le j)) ((cut_ge u v w j).trans hb))
  have val := eligible wait hv hw hd hu hz le he ft ha hb hg hs hc ac bc ht
  have wy : value (cut u v w) y ≤ value (cut u v w) z :=
    fy.minimal _ (cut_nonneg hu v w) (fun _ _ h => cut_mono u v h) hz le
      (eq.le.trans (min_le_left _ _))
  have mt : mass t ≤ U := by
    rw [← eq]
    exact sum_le_sum fun i _ => ty i
  have interp := interpolate (b:=α*amount u q) (m:=m) hk (mass_nn ft.nn) mt
  rw [eq] at rest
  change U * min (m+k*U) (α*amount u q-k*U) ≤ _
  change mass t * (m+k*mass t) ≤ _ at val
  linarith only [interp,val,mul_le_mul_of_nonneg_left (rest.trans wy) ha]

end TruthMines.MetricVoting.ThreeTypes.Prefix

end
