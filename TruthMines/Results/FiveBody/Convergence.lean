module

public import TruthMines.Results.FiveBody.StepBound

/-!
# Convergence along each regular solution

Use the exact error recurrence only while the approximation remains in
the tube of the local variation estimate. For sufficiently small steps
its explicit solution stays inside this tube up to the endpoint.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

namespace Splitting

open Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x u : ℝ → E} {F : E → E} {h T A r t : ℝ}

def error (A h : ℝ) (k : ℕ) := A*h*((1+2*A*h)^k-1)

lemma error_succ (A h : ℝ) (k : ℕ) :
    error A h (k+1) = nextError A h (error A h k) := by
  unfold error nextError
  rw [pow_succ]
  ring

lemma error_bound (hA : 0 ≤ A) (hh : 0 ≤ h) {k : ℕ} (ht : k*h ≤ T) :
    error A h k ≤ A*h*exp (2*A*T) := by
  unfold error
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (sub_le_self _ zero_le_one).trans ?_
  calc
    _ ≤ exp (2*A*h)^k :=
      pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact add_one_le_exp _) _
    _ = exp (k*(2*A*h)) := (exp_nat_mul _ _).symm
    _ ≤ _ := exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left ht hA])

lemma Segment.iterate_bound (hs : Segment F x u T A r)
    (hh : 0 ≤ h) (hh' : h ≤ 1) (hr : A*h*exp (2*A*T) ≤ r)
    (k : ℕ) (ht : k*h ≤ T) :
    ‖(step F h)^[k] (x 0,u 0) - (x (k*h),u (k*h))‖ ≤ error A h k := by
  have hA := zero_le_one.trans hs.large
  have hT := le_trans (by positivity) ht
  have h₀ : A*h ≤ r := (le_mul_of_one_le_right (by positivity)
    (one_le_exp_iff.mpr (by positivity))).trans hr
  induction k with
  | zero => simp [error]
  | succ k ih =>
    have hk : (k : ℝ)*h ≤ T := le_trans (by gcongr; exact Nat.le_succ k) ht
    have hu := (error_bound hA hh ht).trans hr
    rw [error_succ] at hu
    rw [Function.iterate_succ_apply',error_succ, Nat.cast_succ,add_mul,one_mul]
    rw [Nat.cast_succ,add_mul,one_mul] at ht
    exact norm_prod_le_iff.mpr (hs.step_bound (by positivity) ht hh hh' h₀ hu
      (norm_prod_le_iff.mp (ih hk)))

theorem Segment.converges (hs : Segment F x u T A r) (ht : t ∈ Icc 0 T) :
    Tendsto (fun n => approx F n ((x 0,u 0),t)) atTop (𝓝 (x t,u t)) := by
  have hh : Tendsto (fun n : ℕ => t / (n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hε : Tendsto (fun n : ℕ => A*(t/(n:ℝ))*exp (2*A*T)) atTop (𝓝 0) := by
    simpa only [mul_zero,zero_mul] using
      (tendsto_const_nhds (x := A) |>.mul hh).mul (tendsto_const_nhds (x := exp (2*A*T)))
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hh.eventually_lt_const zero_lt_one,hε.eventually_lt_const hs.radius,
    hε.eventually_lt_const he,eventually_gt_atTop 0] with n hn hr he' hn'
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have ht' : (n:ℝ)*(t/n) = t := mul_div_cancel₀ _ hn0
  have hnT := ht'.le.trans ht.2
  have h₁ := div_nonneg ht.1 (Nat.cast_nonneg (α := ℝ) n)
  have h₂ := hs.iterate_bound h₁ hn.le hr.le n hnT
  rw [ht'] at h₂
  rw [dist_eq_norm]
  exact h₂.trans_lt ((error_bound (zero_le_one.trans hs.large) h₁ hnT).trans_lt he')

end Splitting
end TruthMines.FiveBody
