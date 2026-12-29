module

public import TruthMines.Results.MetricVoting.ThreeTypes.Packing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Initial parts of an arbitrary real mass on a finite order -/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.ThreeTypes.Prefix

open Finset
open scoped Classical

variable {J : Type} [Fintype J] {u y z : J → ℝ} {w : J → ℕ} {i j : J} {a b : ℝ}

/-- The last positive coordinate may be taken only in part. -/
structure First (w : J → ℕ) (u y : J → ℝ) : Prop where
  nn : ∀ i, 0 ≤ y i
  le : ∀ i, y i ≤ u i
  full : ∀ i j, 0 < y i → w j < w i → y j = u j

def Last (w : J → ℕ) (y : J → ℝ) (i : J) : Prop :=
  0 < y i ∧ ∀ j, 0 < y j → w j ≤ w i

theorem last_exists (w : J → ℕ) (hy : 0 < mass y) : ∃ i, Last w y i := by
  obtain ⟨i,hi⟩ := exists_pos hy
  let Q := univ.filter (fun j => 0 < y j)
  obtain ⟨j,hj,h⟩ := Q.exists_max_image w ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  exact ⟨j,(mem_filter.mp hj).2,fun k hk => h k (mem_filter.mpr ⟨mem_univ _,hk⟩)⟩

theorem first_exists (hu : ∀ i, 0 ≤ u i) (hw : Function.Injective w)
    (ha : 0 ≤ a) (hle : a ≤ mass u) : ∃ y, First w u y ∧ mass y = a := by
  rcases ha.eq_or_lt with he|hp
  · exact ⟨fun _ => 0,⟨fun _ => le_rfl,hu,fun _ _ h => False.elim (lt_irrefl _ h)⟩,
      by simp [mass,← he]⟩
  obtain ⟨j,hj⟩ := last_exists w (hp.trans_le hle)
  have he : finish u w j = mass u := by
    rw [finish_eq u hw]
    apply sum_congr rfl
    intro k _
    rcases (hu k).eq_or_lt with he|hk
    · simp [← he]
    simp [mark,hj.2 k hk]
  let Q := univ.filter (fun i => a ≤ finish u w i)
  have ne : Q.Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hle.trans_eq he.symm⟩⟩
  obtain ⟨i,hi,hmin⟩ := Q.exists_min_image w ne
  have up : a ≤ start u w i + u i := (mem_filter.mp hi).2
  have dn : start u w i ≤ a := by
    let r := fun k => u k * mark (w k < w i)
    have h₁ (k : J) := mul_nonneg (hu k) (mark_nonneg (w k < w i))
    have h₂ (k : J) := mul_le_of_le_one_right (hu k) (mark_one (w k < w i))
    have h₃ (k : J) (hk : 0 < r k) : finish u w k ≤ a := by
      by_contra! h
      have h' := hmin k (mem_filter.mpr ⟨mem_univ _,h.le⟩)
      simp [r,mark,h'.not_gt] at hk
    simpa [mass,start] using pack hu h₁ h₂ hw ha (fun k _ => start_nn hu w k) h₃
  let y (j : J) := u j * mark (w j < w i) + if j = i then a - start u w i else 0
  have hi' : y i = a-start u w i := by simp [y,mark]
  have low (j : J) (h : w j < w i) : y j = u j := by
    simp [y,mark,h,mt (congrArg w) h.ne]
  have beyond (j : J) (h : w i < w j) : y j = 0 := by
    simp [y,mark,h.not_gt,mt (congrArg w) h.ne']
  refine ⟨y,⟨?_,?_,?_⟩,?_⟩
  · intro j
    rcases lt_trichotomy (w j) (w i) with h|h|h
    · rw [low j h]; exact hu j
    · rw [hw h,hi']; exact sub_nonneg.mpr dn
    · simp [beyond j h]
  · intro j
    rcases lt_trichotomy (w j) (w i) with h|h|h
    · exact (low j h).le
    · rw [hw h,hi']; linarith
    · rw [beyond j h]; exact hu j
  · intro j k hp' hk
    have hc : w j ≤ w i := le_of_not_gt fun h => hp'.ne' (beyond j h)
    exact low k (hk.trans_le hc)
  · simp [mass,y,sum_add_distrib,start]

namespace First

theorem starts (f : First w u y) (hi : 0 < y i) : start y w i = start u w i := by
  apply sum_congr rfl
  intro j _
  by_cases h : w j < w i
  · rw [f.full i j hi h]
  simp [mark,h]

theorem moment (f : First w u y) : ∑ i, y i * start u w i ≤ (mass y)^2 / 2 := by
  refine le_trans (le_of_eq ?_) (first_moment f.nn w)
  apply sum_congr rfl
  intro i _
  rcases (f.nn i).eq_or_lt with he|hi
  · simp [← he]
  rw [f.starts hi]

theorem inside (f : First w u y) (hw : Function.Injective w) (p : J → Prop)
    (hp : ∀ i j, w j < w i → p i → p j)
    (hm : mass y ≤ ∑ j, u j * mark (p j)) (hi : 0 < y i) : p i := by
  by_contra h
  have lt : ∑ j, u j * mark (p j) < mass y := by
    refine sum_lt_sum ?_ ⟨i,mem_univ _,by simpa [mark,h] using hi⟩
    intro j _
    by_cases hj : p j
    · have hji : w j < w i := by
        rcases lt_trichotomy (w j) (w i) with he|he|he
        · exact he
        · exact False.elim (h ((hw he) ▸ hj))
        · exact False.elim (h (hp j i he hj))
      simp [mark,hj,f.full i j hi hji]
    simpa [mark,hj] using f.nn j
  exact lt.not_ge hm

theorem minimal (f : First w u y) (S : J → ℝ)
    (hs : ∀ i, 0 ≤ S i) (hm : ∀ i j, w i ≤ w j → S i ≤ S j)
    (hz : ∀ i, 0 ≤ z i) (hz' : ∀ i, z i ≤ u i) (le : mass y ≤ mass z) :
    ∑ i, y i * S i ≤ ∑ i, z i * S i := by
  by_cases hp : 0 < mass y
  · obtain ⟨l,hl⟩ := last_exists w hp
    have h : (∑ i, (y i*S i - y i*S l)) ≤ ∑ i, (z i*S i - z i*S l) := by
      refine sum_le_sum fun i _ => ?_
      rcases lt_trichotomy (w i) (w l) with hi|hi|hi
      · have hy := f.full l i hl.1 hi
        linarith only [mul_nonneg (sub_nonneg.mpr ((hz' i).trans_eq hy.symm))
          (sub_nonneg.mpr (hm i l hi.le))]
      · rw [le_antisymm (hm i l hi.le) (hm l i hi.ge)]
        simp
      · have hy : y i = 0 := le_antisymm (le_of_not_gt fun hh => hi.not_ge (hl.2 i hh)) (f.nn i)
        rw [hy]
        linarith only [mul_nonneg (hz i) (sub_nonneg.mpr (hm l i hi.le))]
    simp only [sum_sub_distrib,← sum_mul] at h
    unfold mass at le
    linarith only [h,mul_le_mul_of_nonneg_right le (hs l)]
  apply sum_le_sum
  intro i hi
  have hy : y i ≤ 0 := le_trans (single_le_sum (f:=y) (fun j _ => f.nn j) hi) (le_of_not_gt hp)
  exact mul_le_mul_of_nonneg_right (hy.trans (hz i)) (hs i)

end First

end TruthMines.MetricVoting.ThreeTypes.Prefix

end
