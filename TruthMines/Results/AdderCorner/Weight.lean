module

public import TruthMines.Results.AdderCorner.Counting
public import TruthMines.Results.AdderCorner.Partition
public import TruthMines.Results.AdderCorner.Transfer

/-!
# Weighted differences

Counting the differences gives a column sum at most (3/2)^n.
The logarithm of each weight sum has bounded changes, so comparison
with the full cube costs little near the corner.
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderCorner

open Finset Function Real TruthMines.Sandglass
open scoped Classical

variable {I A B : Type} [Fintype I] [Fintype B] [Nonempty B]

theorem log_changes {L : ℝ} (f : B → I → Bool → ℝ)
    (hf : ∀ b i u v, f b i u - f b i v ≤ L) :
    BoundedChanges L (fun x ↦ log (∑ b, exp (-(∑ i, f b i (x i))))) := by
  intro i x y h
  have hp (w : Word I) : 0 < ∑ b, exp (-(∑ j, f b j (w j))) :=
    sum_pos (fun _ _ ↦ exp_pos _) univ_nonempty
  rw [← log_div (hp x).ne' (hp y).ne',log_le_iff_le_exp (div_pos (hp x) (hp y)),
    div_le_iff₀ (hp y),mul_sum]
  apply sum_le_sum
  intro b _
  rw [← exp_add,exp_le_exp,← add_sum_erase _ (fun j ↦ f b j (x j)) (mem_univ i),
    ← add_sum_erase _ (fun j ↦ f b j (y j)) (mem_univ i)]
  have he : ∑ j ∈ univ.erase i, f b j (x j) = ∑ j ∈ univ.erase i, f b j (y j) :=
    sum_congr rfl fun j hj ↦ congrArg _ (h j (mem_erase.mp hj).1)
  linarith only [he,hf b i (y i) (x i)]

theorem changes (Y : B → Word I) : BoundedChanges (2 * log 2) (fun x ↦ log (weight Y x)) := by
  apply log_changes (fun b i z ↦ penalty z (Y b i))
  intro b i u v
  unfold penalty
  split_ifs <;> linarith only [log_two_gt_d9]

variable [Fintype A] {X : A → Word I} {Y : B → Word I} (h : Decodes X Y)

include h

omit [Nonempty B] in
private theorem count_weight : ∑ a, weight Y (X a) ≤ (3/2) ^ Fintype.card I := by
  let w := fun (_ : I) (z : Option Bool) ↦ if z = none then (1:ℝ) else 1/4
  have he (i : I) (u v : Bool) : exp (-penalty u v) = w i (diff u v) := by
    have hh : exp (-(2 * log 2)) = 1/4 := by
      rw [exp_neg,two_mul,exp_add,exp_log (by norm_num : (0:ℝ)<2)]
      norm_num
    cases u <;> cases v <;> simp [penalty,diff,w,hh]
  refine Eq.trans_le ?_ (h.pack w (by intro i z; unfold w; split <;> norm_num) (3/2)
    (by intro i; norm_num [w,Fintype.sum_option,Fintype.sum_bool]))
  unfold weight
  apply sum_congr rfl
  intro a _
  exact sum_congr rfl fun b _ ↦ by
    rw [← sum_neg_distrib,Real.exp_sum]
    exact prod_congr rfl fun i _ ↦ he i _ _

theorem upper_weight [Nonempty A] {t : ℝ} (ht : 0 < t) :
    (fair I).mean (fun x ↦ log (weight Y x)) + log (Fintype.card A) ≤
      Fintype.card I * log (3/2) +
      t * (Fintype.card I * log 2 - log (Fintype.card A)) +
      Fintype.card I * (2 * log 2)^2/(8*t) := by
  have hh := log_mean (fun a ↦ weight_pos Y (X a)) (count_weight h)
  rw [log_pow] at hh
  linarith only [hh,transfer X h.first ht (changes Y)]

end TruthMines.AdderCorner
