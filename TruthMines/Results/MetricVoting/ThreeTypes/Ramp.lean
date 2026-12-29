module

public import TruthMines.Results.MetricVoting.ThreeTypes.Layout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Continuous lower bounds for the prefix indicators -/

@[expose] public section

noncomputable section

namespace TruthMines.MetricVoting.ThreeTypes.Mesh

open Finset Mix MeasureTheory

variable {a t ε : ℝ} {T : Type} [Fintype T] {q w : T → ℝ}

def ramp (a t ε x : ℝ) : ℝ := min 1 (max 0 ((a*t-x)/(a*ε)))

theorem ramp_cont (a t ε : ℝ) : Continuous (ramp a t ε) := by
  unfold ramp
  fun_prop

theorem ramp_le (ha : 0 < a) (he : 0 < ε) (t x : ℝ) :
    ramp a t ε x ≤ mark (x < a*t) := by
  by_cases h : x < a*t
  · simpa only [mark,h,ite_true,ramp] using min_le_left (1:ℝ) (max 0 ((a*t-x)/(a*ε)))
  have hn := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_gt h))
    (mul_pos ha he).le
  simp [ramp,mark,h,max_eq_left hn]

theorem ramp_avg (ha : 0 < a) (he : 0 < ε) (ht : t ≤ 1) :
    t-ε ≤ mean (ramp a t ε) 0 a := by
  let f (u : ℝ) := ramp a t ε (0+(a-0)*u)
  have nn (u : ℝ) : 0 ≤ f u := le_min zero_le_one (le_max_left _ _)
  have cf : Continuous f := (ramp_cont a t ε).comp
    (show Continuous (fun u : ℝ => 0+(a-0)*u) by fun_prop)
  change t-ε ≤ ∫ u in (0:ℝ)..1, f u
  rcases le_or_gt (t-ε) 0 with hn|hn
  · exact hn.trans (intervalIntegral.integral_nonneg_of_forall zero_le_one nn)
  have h : (∫ _ in (0:ℝ)..t-ε, (1:ℝ)) ≤ ∫ u in (0:ℝ)..t-ε, f u := by
    refine intervalIntegral.integral_mono_on hn.le intervalIntegrable_const
      (cf.intervalIntegrable _ _) fun u hu => ?_
    apply le_min le_rfl
    apply le_trans _ (le_max_right _ _)
    rw [le_div_iff₀ (mul_pos ha he)]
    linarith only [mul_le_mul_of_nonneg_left hu.2 ha.le]
  simp only [intervalIntegral.integral_const,smul_eq_mul,sub_zero,mul_one] at h
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cf.intervalIntegrable 0 (t-ε)) (cf.intervalIntegrable (t-ε) 1)]
  exact h.trans (le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall
    (by linarith) nn))

def mix (q w : T → ℝ) (a ε x : ℝ) : ℝ := ∑ i, w i * ramp a (q i) ε x

theorem mix_cont (q w : T → ℝ) (a ε : ℝ) : Continuous (mix q w a ε) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul (ramp_cont a (q i) ε)

theorem mix_le (ha : 0 < a) (he : 0 < ε) (hw : ∀ i, 0 ≤ w i) (x : ℝ) :
    mix q w a ε x ≤ ∑ i, w i * mark (x < a*q i) :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ramp_le ha he _ x) (hw i)

theorem mix_avg (ha : 0 < a) (he : 0 < ε) (hq : ∀ i, q i ≤ 1) (hw : ∀ i, 0 ≤ w i) :
    (∑ i, w i * (q i-ε)) ≤ mean (mix q w a ε) 0 a := by
  let F (i : T) (u : ℝ) := w i * ramp a (q i) ε (0+(a-0)*u)
  have int (i : T) : IntervalIntegrable (F i) volume 0 1 :=
    (continuous_const.mul ((ramp_cont a (q i) ε).comp
      (show Continuous (fun u : ℝ => 0+(a-0)*u) by fun_prop))).intervalIntegrable _ _
  unfold mean mix
  rw [intervalIntegral.integral_finsetSum (f:=F) (fun i _ => int i)]
  refine sum_le_sum fun i _ => ?_
  unfold F
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (ramp_avg ha he (hq i)) (hw i)

end TruthMines.MetricVoting.ThreeTypes.Mesh

end
