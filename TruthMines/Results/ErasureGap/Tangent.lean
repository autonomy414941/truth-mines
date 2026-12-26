module

public import TruthMines.Results.ErasureGap.Moment
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A quantitative stability bound for the agreement entropy
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ErasureGap

open Finset Function Real
open scoped Classical

open ErasureMAC

def ceiling := 3/2 * log 2

def deviation (x : ℝ) := x * (x-1/2)^2

theorem deviation_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ deviation x :=
  mul_nonneg hx (sq_nonneg _)

variable {x : ℝ}

/-- The tangent deficit for u log u at 1 on [0,2]. -/
theorem log_price (hx : 0 ≤ x) (hu : x ≤ 2) :
    x-1+(x-1)^2/3 ≤ x*log x := by
  rcases le_total x 1 with h|h
  · linarith [quadratic hx h,sq_nonneg (x-1)]
  have he := le_log_one_add_of_nonneg (sub_nonneg.mpr h)
  rw [show 1+(x-1) = x by ring] at he
  have hh := (div_le_iff₀ (show 0 < x-1+2 by linarith)).mp he
  apply le_of_mul_le_mul_right _ (show 0 < x+1 by linarith)
  linarith [mul_le_mul_of_nonneg_left hh hx,mul_nonneg (sq_nonneg (x-1)) (sub_nonneg.mpr hu)]

theorem erasure_price (hx : 0 ≤ x) (hu : x ≤ 1) :
    negMulLog x ≤ 1/2 - (1-log 2)*x - (1-2*x)^2/6 := by
  rcases hx.eq_or_lt with he|hp
  · norm_num [← he]
  have h := log_price (show 0 ≤ 2*x by positivity) (show 2*x ≤ 2 by linarith)
  rw [log_mul (by norm_num) hp.ne'] at h
  simp only [negMulLog_def]
  linarith

theorem atom_price (hx : 0 ≤ x) (hu : x ≤ 1) :
    negMulLog (x^2) ≤ x-2*(1-log 2)*x^2-2*deviation x+majority x/6 := by
  rcases hx.eq_or_lt with he|hp
  · norm_num [← he,deviation,majority]
  unfold majority deviation
  split
  next h => linarith [cubic hp h]
  have he := log_price (show 0 ≤ 2*x by positivity) (show 2*x ≤ 2 by linarith)
  rw [log_mul (by norm_num) hp.ne'] at he
  simp only [negMulLog_def,log_pow]
  push_cast
  linarith [mul_le_mul_of_nonneg_left he hx,
    mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (1-2*x))]

variable {I : Type} [Fintype I] {p : I → ℝ}

def loss (p : I → ℝ) := (1-∑ i, p i)/4 + ∑ i, deviation (p i)

theorem loss_nonneg (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i ≤ 1) : 0 ≤ loss p :=
  add_nonneg (div_nonneg (sub_nonneg.mpr hs) (by norm_num))
    (sum_nonneg fun i _ ↦ deviation_nonneg (hp i))

theorem loss_eq (p : I → ℝ) :
    loss p = 1/4 - (∑ i, p i^2) + ∑ i, p i^3 := by
  have he (x : ℝ) : deviation x = x/4-x^2+x^3 := by unfold deviation; ring
  simp only [loss,he,sum_add_distrib,sum_sub_distrib,← sum_div]
  ring

theorem score_loss (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i ≤ 1) :
    score 2 univ p + 0.768 * loss p ≤ ceiling := by
  have hu (i) : p i ≤ 1 := (single_le_sum (fun j _ ↦ hp j) (mem_univ i)).trans hs
  have h2 := (powers_le univ p (fun i _ ↦ hp i) (show (2:ℕ) ≠ 0 by decide)).trans
    (pow_le_one₀ (sum_nonneg (fun i _ ↦ hp i)) hs)
  have he := erasure_price (sub_nonneg.mpr h2)
    (sub_le_self _ (sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hw := sum_le_sum (s := univ) (fun i _ ↦ atom_price (hp i) (hu i))
  simp only [sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_div] at hw
  have hg := mul_nonneg (show 0 ≤ 1-log 2 by linarith [log_two_lt_d9]) (surplus_sub hp hs)
  have hv : 0 ≤ ∑ i, majority (p i) := by
    apply sum_nonneg
    intro i _
    unfold majority
    split <;> first | exact le_rfl | exact sq_nonneg _
  have h1 := mul_nonneg (show 0 ≤ 1/6-(1-log 2)/2 by linarith [log_two_gt_d9])
    (sq_nonneg (1-2*(∑ i, p i^2)))
  have h3 := mul_nonneg (show 0 ≤ 1-log 2-1/6 by linarith [log_two_lt_d9]) hv
  have h4 := mul_nonneg (show 0 ≤ 4*(log 2-1/2)-0.768 by linarith [log_two_gt_d9])
    (loss_nonneg hp hs)
  have hl := loss_eq p
  have hl' := congrArg (fun x ↦ log 2 * x) hl
  have hd : loss p = (1-∑ i, p i)/4 + ∑ i, deviation (p i) := rfl
  unfold surplus at hg
  unfold ceiling score
  linarith

end TruthMines.Results.ErasureGap
