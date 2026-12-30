module

public import TruthMines.Results.MetricVoting.TwoLevel.Limit
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Four bounds from the first two columns and the second moment

The weight of a candidate is its dual multiplier. For a single voter,
count the weight strictly preceding each name. Averaging this time with
the same weights counts each pair at most once. Restricting the average to
the heaviest pair permits a deduction whenever one of the two is first.
-/

@[expose] public section

namespace TruthMines.MetricVoting.TwoLevel

open Finset
noncomputable section

variable {C V : Type} [Fintype C] [Fintype V] {k : ℕ}

def time (w : C → ℝ) (r : C → ℕ) (j : C) : ℝ :=
  ∑ i, if r i < r j then w i else 0

private theorem weighted_time (w : C → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (r : C → ℕ) :
    2 * ∑ j, w j * time w r j ≤ 1 - ∑ i, (w i)^2 := by
  classical
  have H (i j : C) :
      w j * (if r i < r j then w i else 0) + w i * (if r j < r i then w j else 0) ≤
        w i * w j - (if i = j then w i ^ 2 else 0) := by
    by_cases h : i = j
    · simp [h,sq]
    simp only [ite_eq_right h]
    split_ifs <;> first | omega | linarith [mul_nonneg (hw i) (hw j)]
  have he := sum_le_sum (s := univ) (fun j _ => sum_le_sum (s := univ) (fun i _ => H i j))
  simp only [sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true] at he
  rw [sum_comm (f := fun j i => w i * (if r j < r i then w j else 0))] at he
  simp only [← mul_sum, ← sum_mul, ht, one_mul] at he
  simpa only [two_mul, time] using he

variable [DecidableEq C]

private theorem column_bound (w : C → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (r : C → ℕ) (i j : C) (hij : i ≠ j) :
    time w r i ≤ 1 - w i - w j + (if r j < r i then w j else 0) := by
  have H (l : C) : (if r l < r i then w l else 0) ≤
      w l - (if i = l then w i else 0) - (if j = l then w j else 0) +
        (if j = l then (if r j < r i then w j else 0) else 0) := by
    by_cases h : i = l
    · subst l; simp [hij.symm]
    by_cases h' : j = l
    · subst l; simp [hij]
    simp only [ite_eq_right h,ite_eq_right h',sub_zero,add_zero]
    split <;> first | exact le_rfl | exact hw _
  simpa only [time,sum_add_distrib,sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,ht] using
    sum_le_sum (s := univ) (fun l _ => H l)

private def topPair (w : C → ℝ) (a i j : C) : ℝ :=
  if a = i then w i else if a = j then w j else 0

private theorem pair_time (w : C → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (r : C → ℕ) (a : C) (ha : ∀ l, r a ≤ r l) (i j : C) (hij : i ≠ j) :
    w i * time w r i + w j * time w r j ≤
      w i * w j + (w i + w j - topPair w a i j)*(1-w i-w j) := by
  have hz : time w r a = 0 := by simp [time,not_lt.mpr (ha _)]
  have h₁ := column_bound w hw ht r i j hij
  have h₂ := column_bound w hw ht r j i hij.symm
  have h₃ := mul_le_mul_of_nonneg_left h₁ (hw i)
  have h₄ := mul_le_mul_of_nonneg_left h₂ (hw j)
  have h₅ := mul_nonneg (hw i) (hw j)
  by_cases hai : a = i
  · subst a
    simp only [topPair,ite_true,hz]
    split at h₄ <;> linarith
  by_cases haj : a = j
  · subst a
    simp only [topPair,ite_eq_right hai,ite_true,hz]
    split at h₃ <;> linarith
  simp only [topPair,ite_eq_right hai,ite_eq_right haj]
  split at h₃ <;> split at h₄ <;> first | omega | linarith

private theorem largest (hk : 0 < k) (hc : Fintype.card C = k+3)
    (w : C → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1) :
    ∃ (i j : C) (z v : ℝ), i ≠ j ∧ 0 ≤ v ∧ 0 ≤ z ∧ 1/(k:ℝ)*v ≤ z ∧ z ≤ w j ∧
      w j ≤ w i ∧ w i+w j+z+v = 1 ∧ (∀ l, l ≠ i → l ≠ j → w l ≤ z) ∧
      w i^2+w j^2+z^2+1/(k:ℝ)*v^2 ≤ ∑ l, (w l)^2 := by
  have h₁ : (univ : Finset C).card = k+3 := by simp [hc]
  obtain ⟨i,hi,hmi⟩ := univ.exists_max_image w (card_pos.mp (by omega))
  let T := univ.erase i
  have hT : T.card = k+2 := by unfold T; rw [card_erase_of_mem hi]; omega
  obtain ⟨j,hj,hmj⟩ := T.exists_max_image w (card_pos.mp (by omega))
  let S := T.erase j
  have hS : S.card = k+1 := by unfold S; rw [card_erase_of_mem hj]; omega
  obtain ⟨a,ha,hma⟩ := S.exists_max_image w (card_pos.mp (by omega))
  let R := S.erase a
  have hR : R.card = k := by unfold R; rw [card_erase_of_mem ha]; omega
  let v := ∑ l ∈ R, w l
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  have split_sum (f : C → ℝ) : ∑ l, f l = f i+f j+f a+∑ l ∈ R, f l := by
    rw [← add_sum_erase _ f hi,← add_sum_erase _ f hj,← add_sum_erase _ f ha]
    simp only [R,S,T,add_assoc]
  refine ⟨i,j,w a,v,(mem_erase.mp hj).1.symm,sum_nonneg fun l _ => hw l,hw a,?_,
    hmj a (mem_of_mem_erase ha),hmi j (mem_univ j),(split_sum w).symm.trans ht,?_,?_⟩
  · rw [one_div,inv_mul_eq_div,div_le_iff₀ hp,mul_comm]
    have h : v ≤ ∑ _l ∈ R, w a := sum_le_sum fun l hl => hma l (mem_of_mem_erase hl)
    simpa [hR] using h
  · intro l hi' hj'
    exact hma l (mem_erase.mpr ⟨hj',mem_erase.mpr ⟨hi',mem_univ _⟩⟩)
  · rw [split_sum (fun l => w l^2)]
    apply add_le_add_right
    rw [one_div,inv_mul_eq_div,div_le_iff₀ hp]
    have h := sum_nonneg (s := R) (fun i _ => sq_nonneg ((k:ℝ)*w i - v))
    simp only [sub_sq, mul_pow, sum_add_distrib, sum_sub_distrib,← sum_mul,← mul_sum,
      sum_const, hR, nsmul_eq_mul] at h
    apply le_of_mul_le_mul_left _ hp
    unfold v at *
    linarith

/-- Every dual weighting has a column below the target, even allowing zero
weights and ties on names appended after a subelection. -/
theorem column [Nonempty V] {D : ℝ} (hk : 0 < k) (hc : Fintype.card C = k+3)
    (hD : Family (1/(k:ℝ)) D) (w : C → ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∑ i, w i = 1)
    (P : V → C → ℕ) (f : V → C) (hf : ∀ v l, P v (f v) ≤ P v l) :
    ∃ j, ∑ v, (time w (P v) j - ((D-1)/2)*(1-w (f v))) ≤ 0 := by
  obtain ⟨i,j,z,v,hij,hv,hz,hu,hzy,hyx,htot,hz',hsq⟩ := largest hk hc w hw ht
  let T (l : C) := Finset.expect Finset.univ (fun n => time w (P n) l)
  let A (n : V) : ℝ := if f n = i then 1 else 0
  let U (n : V) := topPair w (f n) i j
  let G (n : V) := w (f n)
  obtain ⟨a,_,ha⟩ := univ.exists_min_image T ⟨i,mem_univ i⟩
  have hm (l : C) := ha l (mem_univ l)
  have hg : Finset.expect Finset.univ G ≤ 1 := by
    have H := Finset.expect_le_expect (s := Finset.univ) (f := G) (g := fun _ => 1) (fun n _ =>
      (single_le_sum (s := univ) (f := w) (fun l _ => hw l) (mem_univ (f n))).trans ht.le)
    rwa [Fintype.expect_const] at H
  have h₁ : Finset.expect Finset.univ G ≤ w j+(w i-w j)*Finset.expect Finset.univ A := by
    have h (n : V) : G n ≤ w j+(w i-w j)*A n := by
      unfold G A
      split_ifs with h
      · simp [h]
      · by_cases h' : f n = j
        · simp [h']
        simpa using (hz' _ h h').trans hzy
    simpa only [Finset.expect_add_distrib,← Finset.mul_expect,Fintype.expect_const] using Finset.expect_le_expect (s := Finset.univ) (fun n _ => h n)
  have h₂ : w j*(Finset.expect Finset.univ G-z) ≤ z*(w i-w j)*Finset.expect Finset.univ A+(w j-z)*Finset.expect Finset.univ U := by
    have h (n : V) : w j*(G n-z) ≤ z*(w i-w j)*A n+(w j-z)*U n := by
      unfold G A U topPair
      split_ifs with hi hj
      · rw [hi]; exact le_of_eq (by ring)
      · rw [hj]; exact le_of_eq (by ring)
      · linarith [mul_le_mul_of_nonneg_left (hz' _ hi hj) (hw j)]
    simpa only [Finset.expect_add_distrib,Finset.expect_sub_distrib,← Finset.mul_expect,Fintype.expect_const] using Finset.expect_le_expect (s := Finset.univ) (fun n _ => h n)
  have hcol : T a ≤ (1-w i)*(1-Finset.expect Finset.univ A) := by
    have h (n : V) : time w (P n) i ≤ (1-w i)*(1-A n) := by
      have hh := column_bound w hw ht (P n) i j hij
      unfold A
      split_ifs with hi
      · rw [← hi]
        simp [time,not_lt.mpr (hf n _)]
      split at hh <;> linarith [hw j]
    apply (hm i).trans
    simpa only [← Finset.mul_expect,Finset.expect_sub_distrib,Fintype.expect_const] using Finset.expect_le_expect (s := Finset.univ) (fun n _ => h n)
  have hp : (z+v)*Finset.expect Finset.univ U ≤ w i*w j+(w i+w j)*(z+v-T a) := by
    have h (n : V) := pair_time w hw ht (P n) (f n) (hf n) i j hij
    have he (n : V) : w i*time w (P n) i+w j*time w (P n) j ≤
        w i*w j+(z+v)*(w i+w j-U n) := by
      rw [mul_comm (z+v),show z+v = 1-w i-w j by linarith]
      exact h n
    have hh := Finset.expect_le_expect (s := Finset.univ) (fun n _ => he n)
    simp only [Finset.expect_add_distrib,← Finset.mul_expect,Finset.expect_sub_distrib,Fintype.expect_const] at hh
    change w i*T i+w j*T j ≤ w i*w j+(z+v)*(w i+w j-Finset.expect Finset.univ U) at hh
    linarith only [hh,mul_le_mul_of_nonneg_left (hm i) (hw i),
      mul_le_mul_of_nonneg_left (hm j) (hw j)]
  have hM : 2*T a ≤ 1-w i^2-w j^2-z^2-1/(k:ℝ)*v^2 := by
    have h := Finset.expect_le_expect (s := Finset.univ) fun (n : V) _ => weighted_time w hw ht (P n)
    simp only [← Finset.mul_expect,Finset.expect_sum_comm,Fintype.expect_const] at h
    have H := sum_le_sum (s := univ) (fun l _ => mul_le_mul_of_nonneg_left (hm l) (hw l))
    rw [← sum_mul,ht,one_mul] at H
    unfold T at H ⊢
    linarith only [H,h,hsq]
  obtain ⟨hr,hr',hr''⟩ := inv_range hk
  have hd : 2 ≤ D := by linarith [lower_small hr.le hr' hD]
  have res := no_separation hd (family_envelope hD hr.le hr' hr'') hr hv hz hu hzy hyx
    htot hg h₁ h₂ hcol hp hM
  have bound : Finset.expect Finset.univ (fun n => time w (P n) a - ((D-1)/2)*(1-G n)) ≤ 0 := by
    rw [Finset.expect_sub_distrib,← Finset.mul_expect,Finset.expect_sub_distrib,Fintype.expect_const]
    unfold T at res
    linarith only [res]
  refine ⟨a,?_⟩
  rw [Fintype.expect_eq_sum_div_card] at bound
  simpa only [zero_mul] using (div_le_iff₀ (by positivity : 0 < (Fintype.card V : ℝ))).mp bound

end
end TruthMines.MetricVoting.TwoLevel
