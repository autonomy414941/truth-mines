module

public import TruthMines.Results.MetricVoting.TwoLevel.Limit
import TruthMines.Results.MetricVoting.SingletonWitness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharpness using a symmetric block of k candidates

Replace the last name in each of the five order types by a block.
Just two ballots per type, with the block in opposite orders, suffice.
This adds half the weight of the *other* block members to each block
column. No block member can be ranked first.
-/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.TwoLevel

open Finset SingletonWitness

variable {k : ℕ}

private def block : Names k → Fin 4 := Sum.elim Fin.castSucc (fun _ => 3)

private def rank (l : Fin 5) (d : Bool) : Names k → ℕ
  | .inl i => if orders l i.castSucc < orders l 3 then orders l i.castSucc
              else orders l i.castSucc + (k-1)
  | .inr u => orders l 3 + if d then u.val else k-1-u.val

private theorem top (l : Fin 5) : 0 < orders l 3 := by
  fin_cases l <;> decide +kernel

private theorem leading (i : Fin 3) : i.castSucc ≠ (3 : Fin 4) := by
  fin_cases i <;> decide +kernel

private theorem earlier (l : Fin 5) (d : Bool) {i j : Names k}
    (h : orders l (block i) < orders l (block j)) :
    rank l d i < rank l d j := by
  cases i <;> cases j <;> simp only [rank,block,Sum.elim_inl,Sum.elim_inr] at *
  all_goals split_ifs <;> omega

private theorem collapse (l : Fin 5) (d : Bool) {i j : Names k}
    (h : rank l d i = rank l d j) : block i = block j := by
  apply (orders_valid l).1
  rcases lt_trichotomy (orders l (block i)) (orders l (block j)) with h'|h'|h'
  · exact ((earlier l d h').ne h).elim
  · exact h'
  · exact ((earlier l d h').ne h.symm).elim

private theorem valid (hk : 0 < k) : Valid (fun q : Fin 5 × Bool => (rank q.1 q.2 : Names k → ℕ)) := by
  rintro ⟨l,d⟩
  constructor
  · intro i j h
    have hc := collapse l d h
    cases i <;> cases j <;> simp only [block,Sum.elim_inl,Sum.elim_inr,rank] at hc h
    · exact congrArg Sum.inl (Fin.ext (congrArg (Fin.val (n := 4)) hc))
    · exact (leading _ hc).elim
    · exact (leading _ hc.symm).elim
    · apply congrArg Sum.inr
      apply Fin.ext
      split_ifs at h <;> omega
  · intro j
    have h := (orders_valid l).2 (block j)
    cases j <;> simp only [block,Sum.elim_inl,Sum.elim_inr,rank,Names,
      Fintype.card_sum,Fintype.card_fin] at h ⊢
    all_goals split_ifs <;> omega

private theorem positive (l : Fin 5) (d : Bool) (i : Names k) :
    0 < rank l d i ↔ 0 < orders l (block i) := by
  have ht := top l
  cases i <;> simp only [rank,block,Sum.elim_inl,Sum.elim_inr] <;> split_ifs <;> omega

private theorem pair_gap (D : ℝ) (l : Fin 5) (i j : Names k) :
    ∑ d : Bool, gap D (rank l d) i j =
      2 * gap D (orders l) (block i) (block j) +
      (if block j = 3 ∧ block i = 3 ∧ i ≠ j then 2 else 0) := by
  simp only [Fintype.sum_bool,gap,positive]
  rcases lt_trichotomy (orders l (block i)) (orders l (block j)) with h|h|h
  · have hn : ¬ (block j = 3 ∧ block i = 3 ∧ i ≠ j) := by
      rintro ⟨hj,hi,_⟩
      rw [hj,hi] at h
      exact h.false
    rw [ite_eq_left (earlier l true h),ite_eq_left (earlier l false h),ite_eq_left h,ite_eq_right hn]
    ring
  · have he := (orders_valid l).1 h
    by_cases hij : i = j
    · subst j
      simp only [lt_self_iff_false,ne_eq,not_true_eq_false,and_false,ite_false]
      ring
    cases i <;> cases j <;> simp only [block,Sum.elim_inl,Sum.elim_inr] at he
    · exact (hij (congrArg Sum.inl (Fin.ext (congrArg (Fin.val (n := 4)) he)))).elim
    · exact (leading _ he).elim
    · exact (leading _ he.symm).elim
    · rename_i u w
      have hu : u.val ≠ w.val := fun H => hij (congrArg Sum.inr (Fin.ext H))
      simp only [hij,ne_eq,not_false_eq_true,block,Sum.elim_inr,and_self,
        rank,ite_true,Bool.false_eq_true,ite_false,lt_self_iff_false]
      have hr : k-1-u.val < k-1-w.val ↔ w.val < u.val := by omega
      simp only [Nat.add_lt_add_iff_left,hr,top,ite_true]
      rcases lt_or_gt_of_ne hu with hw|hw <;>
        rw [ite_eq_left hw,ite_eq_right hw.not_gt] <;> ring
  · have hn : ¬ (block j = 3 ∧ block i = 3 ∧ i ≠ j) := by
      rintro ⟨hj,hi,_⟩
      rw [hj,hi] at h
      exact h.false
    rw [ite_eq_right (earlier l true h).not_gt,ite_eq_right (earlier l false h).not_gt,
      ite_eq_right h.not_gt,ite_eq_right hn]
    ring

private def weights (x y z u : ℝ) : Names k → ℝ :=
  Sum.elim ![x,y,z] (fun _ => u)

variable {v u : ℝ}

private theorem aggregate (x y z : ℝ) (hu : k*u = v) (f : Fin 4 → ℝ) :
    ∑ i : Names k, weights x y z u i * f (block i) =
      ∑ i : Fin 4, (![x,y,z,v] : Fin 4 → ℝ) i * f i := by
  rw [Fintype.sum_sum_type]
  simp only [block,weights,Sum.elim_inr,Sum.elim_inl,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,← mul_assoc,hu]
  simp [Fin.sum_univ_succ,add_assoc]

private theorem extra (x y z : ℝ) (hu : k*u = v) (j : Names k) :
    ∑ i : Names k, weights x y z u i *
      (if block j = 3 ∧ block i = 3 ∧ i ≠ j then 2 else 0) =
      2 * (if block j = 3 then v-u else 0) := by
  cases j with
  | inl i => simp [block,leading]
  | inr w =>
    have h (i : Fin k) : u * (if i ≠ w then 2 else 0) =
        2*u - (if i = w then 2*u else 0) := by
      by_cases ht : i = w <;> simp [ht,mul_comm]
    rw [Fintype.sum_sum_type]
    simp only [block,weights,Sum.elim_inr,Sum.elim_inl,leading,false_and,true_and,
      ite_true,ite_false,mul_zero,sum_const_zero,zero_add,ne_eq,Sum.inr.injEq]
    simp only [← ne_eq,h,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,sum_ite_eq',mem_univ,ite_true]
    linear_combination 2 * hu

private theorem expand_pair (x y z D : ℝ) (hu : k*u = v) (l : Fin 5) (j : Names k) :
    ∑ d : Bool, ∑ i, weights x y z u i * gap D (rank l d) i j =
      2 * (∑ i, (![x,y,z,v] : Fin 4 → ℝ) i * gap D (orders l) i (block j)) +
      2 * (if block j = 3 then v-u else 0) := by
  rw [sum_comm]
  simp only [← mul_sum,pair_gap,mul_add,sum_add_distrib,extra x y z hu j]
  rw [← aggregate x y z hu (fun i => gap D (orders l) i (block j))]
  simp only [mul_left_comm _ (2 : ℝ),mul_sum]

private theorem expand (x y z a b c D : ℝ) (hu : k*u = v) (j : Names k) :
    ∑ q : Fin 5 × Bool, freq a b c q.1 *
      ∑ i, weights x y z u i * gap D (rank q.1 q.2) i j =
    2 * (a+b) * (2 * column x y z v a b c (block j) +
      (if block j = 3 then v-u else 0) + (1-D)*((1-a)*x+(1-b)*y+(a+b)*z+v)) := by
  have hf : ∑ l, freq a b c l = a+b := by norm_num [freq,Fin.sum_univ_succ]; ring
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum,expand_pair x y z D hu,mul_add,sum_add_distrib,
    mul_left_comm _ (2 : ℝ)]
  rw [evaluate,← sum_mul,hf]
  ring

private theorem necessary_max {D : ℝ} (hk : 0 < k) (hd : Strict k D) :
    Family (1/(k:ℝ)) (max D 0) := by
  intro x y z v a b c hv hz hu hy hx ht ha hb hab hc hcu hac e₁ e₂ e₃
  have hr := (inv_range hk).1
  let r := 1/(k:ℝ)
  have h : Point x y z v r a b c := ⟨⟨hr.le,hu,hv,hz,hy,hx,ht⟩,e₁,e₂,e₃⟩
  have hq : ∀ l : Fin 5 × Bool, 0 ≤ freq a b c l.1 :=
    fun l => freq_nonneg ha hb hab hcu hac l.1
  have hw : ∀ i : Names k, 0 ≤ weights x y z (r*v) i := by
    rintro (i|u)
    · fin_cases i <;> norm_num [weights] <;> linarith
    · exact mul_nonneg hr.le hv
  have he : (k:ℝ)*(r*v) = v := by
    rw [← mul_assoc,show (k:ℝ)*r = 1 from mul_div_cancel₀ _ (by positivity),one_mul]
  obtain ⟨j,hj⟩ := family_test (C := Names k) hd _ (valid hk) _ hw _ hq
  rw [expand x y z a b c (max D 0) he,
    equal_columns h.total h.pos.1 h.pos.2 h.ea h.eb h.ec] at hj
  have hp : 0 < 2*(a+b) := by linarith [h.bounds.1]
  have H := nonpos_of_mul_nonpos_right hj hp
  change _ - r*v^2 ≤ _
  linear_combination H + (max D 0 - 1) * ht

theorem necessary {D : ℝ} (hk : 0 < k) (hd : Strict k D) : Family (1/(k:ℝ)) D := by
  have H := necessary_max hk hd
  obtain ⟨h,h',_⟩ := inv_range hk
  have hp := lower_small h.le h' H
  rcases le_total 0 D with he|he
  · rwa [max_eq_left he] at H
  rw [max_eq_right he] at hp
  linarith

end TruthMines.MetricVoting.TwoLevel
