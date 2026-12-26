module

public import TruthMines.Results.BinaryMultiplyingChannel.Grouping

/-!
# Asymptotic credit from grouping

When the expected marked fraction is less than `1 / d`, the event of not
having room for all the groups is rare. Reveal the weight, use the regular
cover on the good weights and fall back to direct compression otherwise.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset Filter
open scoped Classical
open TruthMines.Core.InformationTheory.UniformAverage
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {Ω X Y : Type} {n d : ℕ}

theorem weight_real {I : Type} [Fintype I] (p : I → Prop) :
    (weight p : ℝ) = ∑ i, ind (p i) := by
  rw [weight_sum, Nat.cast_sum]
  exact sum_congr rfl fun i _ ↦ by by_cases h : p i <;> simp [h]

namespace Grouping

private def allowance (d : ℕ) (r s : ℝ) : ℝ := |s| + |r - d * s| + 1

private def reward (d : ℕ) (r s : ℝ) (j : Fin (n + 1)) : ℝ :=
  s * n + (r - d * s) * j.val - (n * allowance d r s) * ind (n < j.val * d)

private theorem fallback (r s : ℝ) (j : Fin (n + 1)) (h : n < j.val * d) :
    reward d r s j ≤ 0 := by
  rw [reward, ind_true h, mul_one, allowance]
  have h₀ : (0 : ℝ) ≤ n := by positivity
  have hh : (j.val : ℝ) ≤ n := Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
  have he := mul_le_mul (le_abs_self (r - d * s)) hh (Nat.cast_nonneg _) (abs_nonneg _)
  linarith [mul_le_mul_of_nonneg_right (le_abs_self s) h₀]

variable [Fintype Ω] [Nonempty Ω]

private theorem mean_reward (F : Ω → Prop) (n d : ℕ) (r s : ℝ) :
    avg (reward d r s ∘ (level F : Word Ω n → Fin (n + 1))) =
      n * (s + (r - d * s) * portion F - allowance d r s *
        avg (fun w : Word Ω n ↦ ind (n < (level F w).val * d))) := by
  have hm : avg (fun w : Word Ω n ↦ ((level F w).val : ℝ)) = n * portion F := by
    change avg (fun w : Word Ω n ↦ (weight (F ∘ w) : ℝ)) = _
    simp_rw [weight_real]
    exact avg_blocks (fun w ↦ ind (F w)) n
  unfold reward
  simp only [Function.comp_def, avg_sub (fun w : Word Ω n ↦
    s * n + (r - d * s) * (level F w).val) (fun w ↦
    (n * allowance d r s) * ind (n < (level F w).val * d))]
  rw [avg_add (fun _ ↦ s * n) (fun w ↦ (r - d * s) * (level F w).val), avg_const,
    avg_const_mul, avg_const_mul, hm]
  ring

private theorem too_many (F : Ω → Prop) (h : d * portion F < 1)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    avg (fun w : Word Ω n ↦ ind (n < (level F w).val * d)) < ε := by
  have ha : avg (fun w ↦ (d : ℝ) * ind (F w)) < 1 := by rw [avg_const_mul]; exact h
  filter_upwards [typical _ ha hε] with n hn
  refine lt_of_eq_of_lt ?_ hn
  congr 1
  funext w
  rw [← mul_sum, mul_one]
  change ind (n < weight (F ∘ w) * d) = ind ((n : ℝ) < d * ∑ i, ind ((F ∘ w) i))
  rw [← weight_real, mul_comm (d : ℝ), ← Nat.cast_mul, Nat.cast_lt]

variable [Fintype X] [Fintype Y] {x : Ω → X} {y : Ω → Y} {F : Ω → Prop}

omit [Nonempty Ω] in
private theorem at_weight [Nonempty (Subtype (oneMark F d))] [Nonempty (Subtype (unmarked F))]
    (h : Joint x y) (hl : Local x F) (hd : 0 < d)
    {r s : ℝ} (hr : r ≤ credit (branch (oneMark F d) (block d x))
      (branch (oneMark F d) (block d y)))
    (hs : s ≤ credit (branch (unmarked F) x) (branch (unmarked F) y))
    (j : Fin (n + 1)) (hj : Nonempty {w : Word Ω n // level F w = j}) :
    Earn (piece (level F) j (block n x)) (piece (level F) j (block n y)) (reward d r s j) := by
  by_cases he : n < j.val * d
  · exact Earn.of_le ((fallback _ _ _ he).trans ((h.block_joint n).on_piece _ j).credit_nonneg)
  have hh : reward d r s j = j.val * r + ((n : ℝ) - j.val * d) * s := by
    rw [reward, ind_false he]
    ring
  rw [hh]
  exact at_level h hl hd j hj (le_of_not_gt he) hr hs

theorem bound [Nonempty (Subtype (oneMark F d))] [Nonempty (Subtype (unmarked F))]
    (h : Joint x y) (hl : Local x F) (hd : 0 < d) (hf : d * portion F < 1)
    {r s b : ℝ} (hr : r ≤ credit (branch (oneMark F d) (block d x))
      (branch (oneMark F d) (block d y)))
    (hs : s ≤ credit (branch (unmarked F) x) (branch (unmarked F) y))
    (cap : ∀ K : Labels, credit (mark K.type x) (forget K.type y) ≤ b) :
    portion F * r + (1 - d * portion F) * s ≤ b := by
  by_contra! hbad
  have hc : 0 < allowance d r s := by unfold allowance; positivity
  have he : 0 < (s + (r - d * s) * portion F - b) / allowance d r s :=
    div_pos (by linarith) hc
  obtain ⟨n, hn, ht⟩ := ((eventually_gt_atTop 0).and (too_many F hf he)).exists
  have hl' : Local (block n x) (level F) := by
    intro w v hw
    apply Fin.ext
    exact congrArg weight (hl.block_map n w v hw)
  obtain ⟨K, hK⟩ := h.unblock hn ((h.block_joint n).earn_free (level F) hl' (reward d r s)
    (at_weight h hl hd hr hs))
  rw [mean_reward] at hK
  have h₁ := (le_of_mul_le_mul_left hK (Nat.cast_pos.mpr hn)).trans (cap K)
  linarith [(lt_div_iff₀ hc).mp ht]

end Grouping

end TruthMines.BMC
