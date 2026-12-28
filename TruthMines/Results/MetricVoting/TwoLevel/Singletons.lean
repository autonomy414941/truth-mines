module

public import TruthMines.Results.MetricVoting.TwoLevel.Deletion
public import TruthMines.Results.MetricVoting.TwoLevel.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Applying the column estimate in a subelection

Pad the deleted names with zero weight and put them last. This keeps the
original tail length in the moment bound, and can never improve a deleted
column relative to a surviving one.
-/

@[expose] public section

namespace TruthMines.MetricVoting.TwoLevel

open Finset
open Four (binary bad win)

variable {C V : Type} [Fintype C] [DecidableEq C] [Fintype V] {k : ℕ}

omit [Fintype C] in
private theorem favorite_bad {T : Finset C} {r : C → ℕ} {a : C}
    (hr : Function.Injective r) (ha : a ∈ T) (hm : ∀ i ∈ T, r a ≤ r i)
    (i : C) (hi : i ∈ T) :
    bad r T {i} = if a = i then 0 else 1 := by
  by_cases h : a = i
  · subst i
    have H : ¬ ∃ l ∈ T, l ∉ ({a} : Finset C) ∧ ∃ j ∈ ({a} : Finset C), r l < r j := by
      rintro ⟨l,hl,_,j,hj,hlt⟩
      rw [mem_singleton.mp hj] at hlt
      exact hlt.not_ge (hm _ hl)
    simp only [bad,ite_eq_right H,ite_true]
  · have H : ∃ l ∈ T, l ∉ ({i} : Finset C) ∧ ∃ j ∈ ({i} : Finset C), r l < r j :=
      ⟨a,ha,by simpa using h,i,mem_singleton_self _,lt_of_le_of_ne (hm _ hi) (hr.ne h)⟩
    simp only [bad,ite_eq_left H,ite_eq_right h]

private theorem weighted_row {T : Finset C} (w : C → ℝ)
    (hs : ∀ l, l ∉ T → w l = 0) (ht : ∑ i, w i = 1) (L : ℝ)
    {r R : C → ℕ} (hr : Function.Injective r) (hR : ∀ i ∈ T, R i = r i)
    {a : C} (ha : a ∈ T) (hm : ∀ i ∈ T, r a ≤ r i) (j : C) (hj : j ∈ T) :
    ∑ i ∈ T, w i * binary L r T {i} j = time w R j - L*(1-w a) := by
  have he (i : C) (hi : i ∈ T) :
      w i * binary L r T {i} j =
        (if R i < R j then w i else 0) - L*(w i-(if a = i then w i else 0)) := by
    simp only [binary,win,favorite_bad hr ha hm i hi,hR i hi,hR j hj,
      mem_singleton,forall_eq]
    split_ifs <;> simp <;> ring
  have H (f : C → ℝ) (hz : ∀ i, w i = 0 → f i = 0) :
      ∑ i ∈ T, f i = ∑ i, f i :=
    sum_subset (subset_univ T) fun i _ hi => hz i (hs i hi)
  have he' : ∑ i ∈ T, (if R i < R j then w i else 0) = time w R j :=
    H _ (fun i h => by simp [h])
  rw [sum_congr rfl he, sum_sub_distrib,he',← mul_sum,sum_sub_distrib,
    H w (fun _ h => h),ht,sum_ite_eq,ite_eq_left ha]

theorem singletons [Nonempty V] {D : ℝ} (hk : 0 < k) (hc : Fintype.card C = k+3)
    (hD : Family (1/(k:ℝ)) D) {P : V → C → ℕ} (hp : Valid P) :
    SingletonBound ((D-1)/2) P := by
  intro T ht w hw
  let m := ∑ i ∈ T, w i
  have hm : 0 < m := sum_pos hw ht
  let W (i : C) := if i ∈ T then w i / m else 0
  have hW (i) : 0 ≤ W i := by
    unfold W
    split
    · exact (div_pos (hw _ (by assumption)) hm).le
    · exact le_rfl
  have hs (i) (hi : i ∉ T) : W i = 0 := by simp [W,hi]
  have htotal : ∑ i, W i = 1 := by
    simp [W,div_eq_mul_inv,← sum_mul]
    exact mul_inv_cancel₀ hm.ne'
  let R (v : V) (i : C) := if i ∈ T then P v i else Fintype.card C
  have hR (v : V) (i : C) (hi : i ∈ T) : R v i = P v i := ite_eq_left hi
  choose f hf hmin using fun v : V => T.exists_min_image (P v) ht
  have hf' (v : V) (i : C) : R v (f v) ≤ R v i := by
    rw [hR v _ (hf v)]
    by_cases hi : i ∈ T
    · rw [hR v i hi]
      exact hmin v i hi
    · simpa only [R,ite_eq_right hi] using ((hp v).2 (f v)).le
  obtain ⟨j,hj⟩ := column hk hc hD W hW htotal R f hf'
  obtain ⟨l,hl,hl'⟩ : ∃ l ∈ T, ∀ v, R v l ≤ R v j := by
    by_cases h : j ∈ T
    · exact ⟨j,h,fun _ => le_rfl⟩
    obtain ⟨l,hl⟩ := ht
    exact ⟨l,hl,fun v => by simpa only [R,ite_eq_left hl,ite_eq_right h] using ((hp v).2 l).le⟩
  have hle (v : V) : time W (R v) l ≤ time W (R v) j := by
    apply sum_le_sum
    intro i _
    split_ifs with h h' <;> first | exact le_rfl | exact hW _ | exact (h' (h.trans_le (hl' v))).elim
  have hsum : ∑ i ∈ T, W i * row ((D-1)/2) P T {i} l ≤ 0 := by
    simp only [row,mul_sum]
    rw [sum_comm]
    apply le_trans _ hj
    apply sum_le_sum
    intro v _
    rw [weighted_row W hs htotal _ (hp v).1 (hR v) (hf v) (hmin v) l hl]
    exact sub_le_sub (hle v) le_rfl
  refine ⟨l,hl,?_⟩
  apply le_of_mul_le_mul_left _ (inv_pos.mpr hm)
  rw [mul_zero,mul_sum]
  apply le_trans _ hsum
  exact sum_le_sum fun i hi => by simp only [W,ite_eq_left hi,div_eq_mul_inv]; exact le_of_eq (by ring)

end TruthMines.MetricVoting.TwoLevel
