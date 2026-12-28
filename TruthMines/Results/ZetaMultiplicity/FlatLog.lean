module

public import TruthMines.Results.ZetaMultiplicity.Probe
public import TruthMines.Results.ZetaMultiplicity.Harmonic
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Tactic.Linarith

/-!
# An analytic logarithm up to an affine function

We need bounds on high derivatives on a fixed disk. Lift the log modulus
to an analytic function and remove its value and first derivative at
the base point. The resulting function tends uniformly to zero on every
fixed disk as the radius grows and the log modulus is subquadratic.
-/

@[expose] public noncomputable section

open Complex Metric Filter InnerProductSpace Set
open scoped Topology

namespace TruthMines.ZetaMultiplicity

/-- An analytic lift of the log modulus determines the logarithmic derivative. -/
theorem derivative_of_lift {f h : ℂ → ℂ} {s : ℂ} {c : ℝ} (hf : Clear f s)
    (hh : AnalyticAt ℂ h s) (he : ∀ᶠ z in 𝓝 s, Real.log ‖f z‖ = (h z).re + c) :
    logDeriv f s = deriv h s := by
  let g (z : ℂ) := f z / exp (h z)
  have hn : ∀ᶠ z in 𝓝 s, ‖g z‖ = Real.exp c := by
    filter_upwards [he, hf.eventually] with z hz hcz
    have hu := congrArg Real.exp hz
    rw [Real.exp_log (norm_pos_iff.mpr hcz.ne), Real.exp_add] at hu
    rw [show g z = _ from rfl, norm_div, norm_exp, hu, mul_div_cancel_left₀ _
      (Real.exp_pos _).ne']
  have hm : IsLocalMax (norm ∘ g) s := by
    filter_upwards [hn] with z hz using hz.trans_le (hn.self_of_nhds.symm.le)
  have hd : AnalyticAt ℂ g s := hf.analytic.div hh.cexp (exp_ne_zero _)
  have hc : g =ᶠ[𝓝 s] fun _ => g s :=
    eventually_eq_of_isLocalMax_norm
      (hd.eventually_analyticAt.mono fun _ ha => ha.differentiableAt) hm
  have heq : f =ᶠ[𝓝 s] fun z => g s * exp (h z) := by
    filter_upwards [hc] with z hu
    exact (div_eq_iff (exp_ne_zero _)).mp hu
  have hv := (hh.differentiableAt.hasDerivAt.cexp).const_mul (g s)
  rw [logDeriv_apply, heq.deriv_eq, hv.deriv, ← mul_assoc, ← heq.eq_of_nhds,
    mul_div_cancel_left₀ _ hf.ne]

/-- On the smaller disk we may subtract a complex affine function,
with the remaining log modulus represented by a small analytic lift. -/
theorem flat_log {f : ℂ → ℂ} {R M : ℝ} (hr : 0 < R) (hm : 0 < M)
    (hf : ∀ z, AnalyticAt ℂ f z)
    (hn : ∀ z ∈ ball (0 : ℂ) (2 * R), f (z - 1) ≠ 0)
    (hb : ∀ z ∈ ball (0 : ℂ) (2 * R), Real.log ‖f (z - 1)‖ - Real.log ‖f (0 - 1)‖ ≤ M) :
    ∃ (H : ℂ → ℂ) (v : ℂ) (c : ℝ), ∀ z ∈ ball (-1 : ℂ) R,
      AnalyticAt ℂ H z ∧ ‖H z‖ ≤ 4 * (M / R ^ 2) * ‖z + 1‖ ^ 2 ∧
      Real.log ‖f z‖ = (H z + (z + 1) * v).re + c ∧
      logDeriv f z = deriv H z + v := by
  let u (z : ℂ) := Real.log ‖f (z - 1)‖
  have ha : HarmonicOnNhd u (ball 0 (2 * R)) := by
    intro z hz
    have h : AnalyticAt ℂ (fun w : ℂ => f (w - 1)) z :=
      (hf _).comp (analyticAt_id.sub analyticAt_const)
    exact h.harmonicAt_log_norm (hn z hz)
  obtain ⟨k, hk, he⟩ := ha.exists_analyticOnNhd_ball_re_eq
  let g (z : ℂ) := k z - k 0
  have hg : AnalyticOnNhd ℂ g (ball 0 (2 * R)) := fun z hz => (hk z hz).sub analyticAt_const
  have bg (z : ℂ) (hz : z ∈ ball (0 : ℂ) (2 * R)) : (g z).re = u z - u 0 :=
    (sub_re _ _).trans (congrArg₂ (· - ·) (he hz) (he (mem_ball_self (by positivity))))
  have bb : MapsTo g (ball 0 (2 * R)) {z | z.re ≤ M} :=
    fun z hz => (bg z hz).trans_le (hb z hz)
  let v := deriv g 0
  let H (z : ℂ) := g (z + 1) - (z + 1) * v
  have sm (z : ℂ) (hz : z ∈ ball (-1 : ℂ) R) : z + 1 ∈ ball (0 : ℂ) R := by
    rwa [mem_ball_zero_iff, ← sub_neg_eq_add, ← dist_eq_norm_sub]
  have lg (z : ℂ) (hz : z ∈ ball (-1 : ℂ) R) : z + 1 ∈ ball (0 : ℂ) (2 * R) :=
    ball_subset_ball (by linarith : R ≤ 2 * R) (sm z hz)
  have eq (z : ℂ) (hz : z ∈ ball (-1 : ℂ) R) :
      Real.log ‖f z‖ = (H z + (z + 1) * v).re + u 0 := by
    change _ = (g (z + 1) - _ + _).re + _
    rw [sub_add_cancel, bg _ (lg z hz), sub_add_cancel]
    simp [u]
  refine ⟨H, v, u 0, fun z hz => ?_⟩
  have hs : AnalyticAt ℂ (fun z : ℂ => z + 1) z := analyticAt_id.add analyticAt_const
  have hd : AnalyticAt ℂ H z :=
    ((hg _ (lg z hz)).comp (f := fun z => z + 1) hs).sub (hs.mul analyticAt_const)
  refine ⟨hd, affine_bound hm hr hg.differentiableOn bb (sub_self _) (sm z hz), eq z hz, ?_⟩
  have ne : Clear f z := ⟨hf z, by simpa using hn _ (lg z hz)⟩
  have hv := (hasDerivAt_id' z |>.add_const 1).mul_const v
  have hl := hd.add (hs.mul (analyticAt_const (v := v)))
  exact (derivative_of_lift ne hl (c := u 0)
    (by filter_upwards [isOpen_ball.mem_nhds hz] with w hw using eq w hw)).trans
      ((hd.differentiableAt.hasDerivAt.add hv).deriv.trans (by rw [one_mul]))

end TruthMines.ZetaMultiplicity
