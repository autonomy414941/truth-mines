module

public import TruthMines.Results.MetricVoting.ThreeTypes.Ballots
import TruthMines.Results.MetricVoting.ThreeTypes.Types
import TruthMines.Results.MetricVoting.SingletonWitness
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Singleton lower bounds from three scored lists

Break ties to give strict rankings. Real frequencies are valid because a
strict separating system survives finite replication of the same three
lists. The metric perturbation is that of SingletonWitness.
-/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.ThreeTypes.Witness

open Finset SingletonWitness
open scoped Classical

variable {C : Type} [Fintype C] [Nonempty C] {D : ℝ} {a : Vec}
  {w : C → ℝ} {X : I → C} {S : I → C → ℝ}

def tally (w r : C → ℝ) (j : C) : ℝ := ∑ i, w i * mark (r i < r j)

omit [Nonempty C] in
private theorem lists (top : ∀ i j, X i ≠ j → S i (X i) < S i j) :
    ∃ P : I → C → ℕ, Valid P ∧ (∀ i, P i (X i) = 0) ∧
      ∀ i j k, S i j < S i k → P i j < P i k := by
  let e := Fintype.equivFin C
  let r (i : I) (j : C) := toLex (S i j,e j)
  have inj (i : I) : Function.Injective (r i) := fun j k h =>
    e.injective (congrArg (fun p => (ofLex p).2) h)
  have lt (i : I) (j k : C) (h : S i j < S i k) : r i j < r i k :=
    Prod.Lex.left _ _ h
  refine ⟨fun i => compress (r i),fun i => compress_valid (inj i),
    fun i => ?_,fun i j k h => compress_lt.mpr (lt i j k h)⟩
  have hn (j : C) : ¬ r i j < r i (X i) := by
    by_cases h : X i = j
    · simp [h]
    exact (lt _ _ _ (top i j h)).not_gt
  simp [compress,hn]

private theorem column (h : Equidistant D) {P : I → C → ℕ} (hP : Valid P)
    (hw : ∀ i, 0 ≤ w i) (ha : ∀ i, 0 ≤ a i) :
    ∃ j, ∑ i, a i * ∑ k, w k * gap (max D 2) (P i) k j ≤ 0 := by
  refine real_weights (fun i j => ∑ k, w k * gap (max D 2) (P i) k j) ?_ a ha
  intro n
  let Q (v : Σ i, Fin (n i)) := P v.1
  have hQ : Valid Q := fun v => hP v.1
  have small : (univ.image Q).card ≤ 3 := by
    have sub : univ.image Q ⊆ univ.image P := by
      intro r hr
      obtain ⟨v,_,rfl⟩ := mem_image.mp hr
      exact mem_image_of_mem P (mem_univ v.1)
    exact (card_le_card sub).trans (card_image_le.trans (by simp [I]))
  obtain ⟨j,hj⟩ := profile_test (D:=max D 2) w hw Q hQ (by
    intro hn
    have nn (d : MetricSpace ((Σ i, Fin (n i)) ⊕ C)) (a : C) : 0 ≤ cost d a := by
      let : MetricSpace ((Σ i, Fin (n i)) ⊕ C) := d
      exact sum_nonneg fun _ _ => dist_nonneg
    rcases small.eq_or_lt with he|hl
    · obtain ⟨p,hp⟩ := h C _ Q hQ he
      exact ⟨p,fun d hd e a => (hp d hd e a).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (nn d a))⟩
    obtain ⟨p,hp⟩ := two_rankings hQ (Nat.le_of_lt_succ hl)
    exact ⟨p,fun d hd _ a => (hp d.toPseudoMetricSpace
      (fun i j k e => (hd i j k e).le) a).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (nn d a))⟩)
  rw [max_eq_left (show 0 ≤ max D 2 from le_trans (by norm_num) (le_max_right _ _))] at hj
  exact ⟨j,by simpa only [Q,Fintype.sum_sigma,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul] using hj⟩

omit [Nonempty C] in
private theorem on_list {R : C → ℕ} {f : C → ℝ} {i : C}
    (hw : ∀ k, 0 ≤ w k) (tot : ∑ k, w k = 1)
    (inj : Function.Injective R) (top : R i = 0)
    (lt : ∀ j k, f j < f k → R j < R k) (j : C) :
    2*tally w f j + (1-D)*(1-w i) ≤ ∑ k, w k * gap D R k j := by
  have eq : 1 - w i = ∑ k, w k * mark (0 < R k) := by
    have e (k : C) : w k * mark (0 < R k) = w k - if k = i then w k else 0 := by
      by_cases h : k = i
      · simp [mark,h,top]
      have hp : 0 < R k := Nat.pos_of_ne_zero (fun he => h (inj (he.trans top.symm)))
      simp [mark,h,hp]
    simp [e,sum_sub_distrib,tot]
  rw [eq]
  unfold tally
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  have e : gap D R k j = 2*mark (R k < R j) + (1-D)*mark (0 < R k) := by
    simp [gap,mark,mul_ite]
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left (mark_mono (lt k j)) (hw k)]

theorem required (h : Equidistant D) (hw : ∀ k, 0 ≤ w k) (tot : ∑ k, w k = 1)
    (ha : ∀ i, 0 ≤ a i) (hs : ∑ i, a i = 1)
    (top : ∀ i j, X i ≠ j → S i (X i) < S i j) :
    ∃ j, 2*(∑ i, a i * tally w (S i) j) ≤ (max D 2 - 1)*(1-∑ i, a i*w (X i)) := by
  obtain ⟨P,hP,ht,hlt⟩ := lists top
  obtain ⟨j,hj⟩ := column h hP hw ha
  refine ⟨j,?_⟩
  have H := (sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left
    (on_list (D:=max D 2) hw tot (hP i).1 (ht i) (hlt i) j) (ha i))).trans hj
  simp only [mul_add,mul_left_comm (a _) (2:ℝ),mul_left_comm (a _) (1-max D 2),
    sum_add_distrib,← mul_sum] at H
  have e : ∑ i, a i * (1-w (X i)) = 1 - ∑ i, a i*w (X i) := by
    simp [mul_sub,sum_sub_distrib,hs]
  rw [e] at H
  linarith

end TruthMines.MetricVoting.ThreeTypes.Witness

end
