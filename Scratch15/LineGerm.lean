module

public import Scratch15.Conductor
public import Scratch15.Block

/-! An integral, nonnegative principal part on the critical line
produces an analytic extension near that point with the stated order. -/

@[expose] public section
noncomputable section
set_option autoImplicit false
open Filter Topology Set Metric

namespace Projection.Monodromy

def east : Set ℂ := {z : ℂ | 1 < z.re}

theorem east_open : IsOpen east := isOpen_lt continuous_const Complex.continuous_re
theorem east_convex : Convex ℝ east := convex_halfSpace_gt Complex.reLm.isLinear 1

variable {L Q : ℂ → ℂ} {z : ℂ} {n : ℕ}

theorem on_line_closure (hz : z.re = 1) : z ∈ closure east := by
  have h : ContinuousAt (fun u : ℝ => z + u) 0 := by fun_prop
  have ht : Tendsto (fun u : ℝ => z + u) (𝓝[>] 0) (𝓝 z) := by
    simpa using (h.continuousWithinAt (s := Ioi 0)).tendsto
  apply mem_closure_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp [east, hz, show 0 < u from hu]

theorem Principal.east_data (hz : z.re = 1)
    (h : Principal Q z n)
    (ha : AnalyticOnNhd ℂ L east) (hn : ∀ w ∈ east, L w ≠ 0)
    (hq : Meromorphic Q) (he : logDeriv L =ᶠ[𝓝 (2:ℂ)] Q) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧
      ∀ᶠ w in 𝓝 z, w ∈ east → logDeriv L w = n / (w - z) + g w := by
  obtain ⟨g,hg,h⟩ := h
  refine ⟨g,hg,?_⟩
  have h2 : (2:ℂ) ∈ east := by norm_num [east]
  have hh : ∀ᶠ w in 𝓝 z, w ∈ east → Q w = n / (w-z) + g w :=
    eventually_nhdsWithin_iff.mp h |>.mono fun w hw he =>
      hw (show w ≠ z by rintro rfl; exact (ne_of_gt (show 1 < w.re from he)) hz)
  filter_upwards [hg.eventually_analyticAt, hh.eventually_nhds] with w hw hw' hwe
  have hnz : w-z ≠ 0 := sub_ne_zero.mpr fun h =>
    (ne_of_gt (show 1 < w.re from hwe)) (h ▸ hz)
  have hd : ContinuousAt (logDeriv L) w :=
    (ha w hwe).deriv.continuousAt.div (ha w hwe).continuousAt (hn w hwe)
  have hd' : ContinuousAt (fun w => (n:ℂ)/(w-z) + g w) w :=
    (continuousAt_const.div (continuousAt_id.sub continuousAt_const) hnz).add hw.continuousAt
  refine EventuallyEq.eq_of_nhds ((hd.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE hd').mp ?_)
  have hp := punctured_agreement ha.meromorphicOn.logDeriv (fun w _ => hq w)
    east_convex.isPreconnected h2 hwe (he.filter_mono nhdsWithin_le_nhds)
  refine hp.trans (EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds)
  filter_upwards [hw', east_open.mem_nhds hwe] with u hu hu'
  exact hu hu'

theorem local_disk (hz : z.re = 1)
    (ha : AnalyticOnNhd ℂ L east) (hn : ∀ w ∈ east, L w ≠ 0)
    {g : ℂ → ℂ} (hg : AnalyticAt ℂ g z)
    (he : ∀ᶠ w in 𝓝 z, w ∈ east → logDeriv L w = n / (w - z) + g w) :
    ∃ (r : ℝ) (M : ℂ → ℂ), 0 < r ∧ AnalyticOnNhd ℂ M (ball z r) ∧
      EqOn L M (ball z r ∩ east) ∧ meromorphicOrderAt M z = (n : ℤ) := by
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hg.eventually_analyticAt.and he)
  have hg' : AnalyticOnNhd ℂ g (ball z r) := fun _ hw => (h hw).1
  obtain ⟨G, _, hG⟩ := hg'.differentiableOn.isExactOn_ball.with_val_at z 0
  have HG : AnalyticOnNhd ℂ G (ball z r) :=
    DifferentiableOn.analyticOnNhd
      (fun w hw => (hG w hw).differentiableAt.differentiableWithinAt) isOpen_ball
  let F (w : ℂ) := (w - z)^n * Complex.exp (G w)
  have hf : AnalyticOnNhd ℂ F (ball z r) := fun w hw =>
    AnalyticAt.mul (by fun_prop) (HG w hw).cexp'
  have hne (w : ℂ) (hw : w ∈ ball z r ∩ east) : w-z ≠ 0 :=
    sub_ne_zero.mpr fun h => (ne_of_gt (show 1 < w.re from hw.2)) (h ▸ hz)
  have hlog : EqOn (logDeriv L) (logDeriv F) (ball z r ∩ east) := by
    intro w hw
    have hh := (hG w hw.1).cexp
    have hw' := Complex.exp_ne_zero (G w)
    have hd : DifferentiableAt ℂ (fun w : ℂ => w-z) w := by fun_prop
    unfold F
    rw [(h hw.1).2 hw.2, logDeriv_fun_mul (f:=fun w => (w-z)^n)
      (g:=fun w => Complex.exp (G w)) w (pow_ne_zero _ (hne w hw)) hw'
      (hd.pow n) hh.differentiableAt, logDeriv_fun_pow hd]
    simp only [logDeriv_apply, hh.deriv, deriv_sub_const, deriv_id'',
      mul_div_cancel_left₀ _ hw', mul_one_div]
  obtain ⟨a, ha', haF⟩ := (logDeriv_eqOn_iff (ha.differentiableOn.mono inter_subset_right)
    (hf.differentiableOn.mono inter_subset_left) (isOpen_ball.inter east_open)
    ((convex_ball _ _).inter east_convex).isPreconnected
    (fun w hw => mul_ne_zero (pow_ne_zero _ (hne w hw)) (Complex.exp_ne_zero _))
    (fun w hw => hn w hw.2)).mp hlog
  have hm : AnalyticOnNhd ℂ (a • F) (ball z r) := fun w hw =>
    analyticAt_const.smul (hf w hw)
  refine ⟨r, a • F, hr, hm, haF, ?_⟩
  rw [meromorphicOrderAt_eq_int_iff (hm z (mem_ball_self hr)).meromorphicAt]
  refine ⟨fun w => a * Complex.exp (G w), analyticAt_const.mul
    (HG z (mem_ball_self hr)).cexp', mul_ne_zero ha' (Complex.exp_ne_zero _), ?_⟩
  filter_upwards with w
  simp [F, mul_left_comm]

end Projection.Monodromy
