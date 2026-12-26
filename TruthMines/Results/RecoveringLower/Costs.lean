module

public import TruthMines.Results.RecoveringLower.Weights

/-!
# Tilting the close pairs and the surviving triples in opposite directions
-/

@[expose] public section

noncomputable section

namespace TruthMines.RecoveringLower

open Finset Real
open scoped Classical BigOperators

variable {k t : ℕ}

private theorem bits {x : Word k t} (hx : Balanced x) (b : Bool) {c : ℝ} (hc : 0 < c) :
    ∏ j, bit c b (x.2 j) = exp (t/2 * log c) := by
  rw [← hx b,exp_nat_mul,exp_log hc,pop,← prod_const,prod_filter]
  rfl

private theorem gaps (x y : Bits t) {c : ℝ} (hc : 0 < c) :
    ∏ j, gap c (x j) (y j) = exp (dist x y * log c) := by
  rw [exp_nat_mul,exp_log hc,dist,← prod_const,prod_filter]
  rfl

theorem close_cost {p : ℝ} (hp : 0 ≤ p) :
    charge p (edges (@close k t)) ≤
      2^k * (2*(1+z))^t * p^2 / exp (cutoff t * log z) := by
  rw [← rear₂_sum,← front₂_sum]
  apply tensor_bound _ (fun a ↦ by unfold front₂; split <;> norm_num)
    (fun a ↦ by unfold rear₂ gap; split <;> norm_num [z]) _ hp
  rintro a ⟨he,hd⟩
  have hz : 0 < z := by norm_num [z]
  unfold tensor
  have h (i : Fin k) : front₂ (fun l ↦ (a l).1 i) = 1 := ite_eq_left (congrFun he i)
  simp_rw [h,prod_const_one,one_mul]
  change _ ≤ ∏ i, gap z ((a 0).2 i) ((a 1).2 i)
  rw [gaps _ _ hz,exp_le_exp]
  exact mul_le_mul_of_nonpos_right hd (log_nonpos hz.le (by norm_num [z]))

theorem triple_cost (b : Bool) {p : ℝ} (hp : 0 ≤ p) :
    charge p (edges (@triple k t b)) ≤
      4^k * 4^t * p^3 / exp (t/2 * log v + cutoff t * log w) := by
  have hf (a : Bits 3) : 0 ≤ front₃ a := by unfold front₃; split <;> norm_num
  have hg (a : Bits 3) : 0 ≤ rear₃ b a := by
    unfold rear₃ bit gap
    split_ifs <;> norm_num [v,w]
  have hw (a : Fin 3 → Word k t) (ha : triple b a) :
      exp (t/2 * log v + cutoff t * log w) ≤ tensor front₃ (rear₃ b) a := by
    obtain ⟨he,hb,hd,hs⟩ := ha
    have h (i : Fin k) : front₃ (fun l ↦ (a l).1 i) = 1 := ite_eq_left (congrFun he i)
    have h' (j : Fin t) : rear₃ b (fun l ↦ (a l).2 j) =
        bit v b ((a 0).2 j) * gap w ((a 1).2 j) ((a 2).2 j) := ite_eq_left (hs j)
    unfold tensor
    simp_rw [h,h',prod_const_one,one_mul]
    rw [prod_mul_distrib,bits hb b (show 0 < v by norm_num [v]),
      gaps _ _ (show 0 < w by norm_num [w]),← exp_add,exp_le_exp]
    exact add_le_add_right (mul_le_mul_of_nonneg_right hd (log_nonneg (by norm_num [w]))) _
  simpa only [front₃_sum,rear₃_sum] using tensor_bound _ hf hg hw hp

theorem quad_cost (b : Bool) {p : ℝ} (hp : 0 ≤ p) :
    charge p (edges (@quad k t b)) ≤
      6^k * (1+(2*u+u^2)^2)^t * p^4 / exp (2*t * log u) := by
  have hf (a : Bits 4) : 0 ≤ front₄ a := by unfold front₄; split <;> norm_num
  have hg (a : Bits 4) : 0 ≤ rear₄ b a := by
    unfold rear₄
    split
    · exact prod_nonneg fun _ _ ↦ by unfold bit; split <;> norm_num [u]
    exact le_rfl
  have hw (a : Fin 4 → Word k t) (ha : quad b a) :
      exp (2*t * log u) ≤ tensor front₄ (rear₄ b) a := by
    obtain ⟨he,hs,hb⟩ := ha
    have h (i : Fin k) : front₄ (fun l ↦ (a l).1 i) = 1 := ite_eq_left (he i)
    have h' (j : Fin t) : rear₄ b (fun l ↦ (a l).2 j) =
        ∏ l, bit u b ((a l).2 j) := ite_eq_left (hs j)
    unfold tensor
    simp_rw [h,h',prod_const_one,one_mul]
    rw [prod_comm]
    simp_rw [bits (hb _) b (show 0 < u by norm_num [u])]
    rw [← exp_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    exact le_of_eq (congrArg exp (by ring))
  simpa only [front₄_sum,rear₄_sum] using tensor_bound _ hf hg hw hp

end TruthMines.RecoveringLower
