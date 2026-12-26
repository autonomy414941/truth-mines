module

public import TruthMines.Results.KillingScreenRigidity.Pullback
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.KillingScreenRigidity

open TruthMines.Results.StationaryPrehorizonClosure (along ex ey along_smooth along_comm along_eq along_zero)

/-! # A radial differential inequality for circle integrals -/

open MeasureTheory intervalIntegral

abbrev period : ℝ := 2 * π
abbrev angles := Icc (0 : ℝ) period

theorem period_pos : 0 < period := mul_pos two_pos pi_pos

def mean (f : Field) (r : ℝ) := ∫ θ in (0 : ℝ)..period, f (r,θ)

def SmoothLine (f : Field) (r : ℝ) := ∀ θ, ContDiffAt ℝ ∞ f (r,θ)
def SmoothNear (f : Field) := ∀ᶠ r in 𝓝 (0 : ℝ), SmoothLine f r

variable {f w : Field} {r : ℝ}

theorem line_cont (hf : ∀ θ, ContinuousAt f (r,θ)) :
    Continuous (fun θ => f (r,θ)) :=
  continuous_iff_continuousAt.mpr fun θ =>
    (hf θ).comp (continuousAt_const.prodMk_nhds continuousAt_id)

theorem SmoothLine.cont (hf : SmoothLine f r) :
    Continuous (fun θ => f (r,θ)) := line_cont fun θ => (hf θ).continuousAt

theorem SmoothLine.dir (hf : SmoothLine f r) (v : Plane) :
    SmoothLine (along v f) r := fun θ => along_smooth (hf θ) v

theorem diff_mean (hf : ∀ᶠ s in 𝓝 r, SmoothLine f s) :
    HasDerivAt (mean f) (mean (along ex f) r) r := by
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp hf
  let I := Metric.closedBall r (ε/2)
  have hi : I ∈ 𝓝 r := Metric.closedBall_mem_nhds r (by positivity)
  have hI : ∀ s ∈ I, SmoothLine f s :=
    fun _ hs => hb (Metric.closedBall_subset_ball (by linarith) hs)
  have h0 := hf.self_of_nhds
  have hk : IsCompact (I ×ˢ uIcc (0:ℝ) period) :=
    (isCompact_closedBall _ _).prod isCompact_uIcc
  have hd : ContinuousOn (along ex f) (I ×ˢ uIcc (0:ℝ) period) :=
    fun y hy => ((hI y.1 hy.1).dir ex y.2).continuousAt.continuousWithinAt
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuousOn hd
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := I) (bound := fun _ => M) hi
    (hf.mono fun _ hs => hs.cont.aestronglyMeasurable)
    (h0.cont.intervalIntegrable 0 period)
    ((h0.dir ex).cont.aestronglyMeasurable)
    (Eventually.of_forall fun θ hθ s hs => hM (s, θ) ⟨hs, uIoc_subset_uIcc hθ⟩)
    intervalIntegrable_const
    (Eventually.of_forall fun θ _ s hs => has_x (hI s hs θ))).2

theorem SmoothNear.diff (hf : SmoothNear f) :
    ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (mean f) (mean (along ex f) r) r :=
  hf.eventually_nhds.mono fun _ h => diff_mean h

theorem mean_dy (hf : SmoothLine f r) (hp : f (r,period) = f (r,0)) :
    mean (along ey f) r = 0 := by
  have hi := (hf.dir ey).cont.intervalIntegrable (μ := volume) 0 period
  unfold mean
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => f (r,θ))
    (fun θ _ => has_y (hf θ)) hi, hp, sub_self]

theorem zero_from_mean (hf : Continuous (fun θ => f (r,θ)))
    (he : ∀ θ ∈ angles, 0 ≤ f (r,θ)) (hm : mean f r ≤ 0) (θ : ℝ) (hθ : θ ∈ angles) :
    f (r,θ) = 0 := by
  refine le_antisymm (le_of_not_gt fun ht => ?_) (he θ hθ)
  exact hm.not_gt (intervalIntegral.integral_pos period_pos hf.continuousOn
    (fun x hx => he x (Ioc_subset_Icc_self hx)) ⟨θ,hθ,ht⟩)

theorem eventually_nonpos {F G : ℝ → ℝ} {K : ℝ} (h0 : F 0 = 0)
    (hc : ContinuousAt F 0)
    (hd : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt F (G r) r ∧ G r ≤ K * F r) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), F r ≤ 0 := by
  obtain ⟨δ,hδ,hI⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hd
  let H (x : ℝ) := exp (-K * x) * F x
  have hD (x : ℝ) (hx : x ∈ Ioc 0 δ) : HasDerivAt H
      (exp (-K * x) * (-K * 1) * F x + exp (-K * x) * G x) x :=
    (((hasDerivAt_id' x).const_mul (-K)).exp).mul (hI hx).1
  have hC : ContinuousOn H (Icc 0 δ) := by
    intro x hx
    rcases hx.1.eq_or_lt with h|h
    · subst x
      exact ((continuousAt_const.mul continuousAt_id).rexp.mul hc).continuousWithinAt
    exact (hD x ⟨h,hx.2⟩).continuousAt.continuousWithinAt
  have hi : interior (Icc 0 δ) ⊆ Ioc 0 δ := by
    rw [interior_Icc]
    exact Ioo_subset_Ioc_self
  have hA : AntitoneOn H (Icc 0 δ) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 δ) hC
      (fun x hx => (hD x (hi hx)).differentiableAt.differentiableWithinAt)
    intro x hx
    rw [(hD x (hi hx)).deriv]
    linarith only [mul_le_mul_of_nonneg_left (hI (hi hx)).2 (exp_pos (-K*x)).le]
  filter_upwards [Ioc_mem_nhdsGT hδ] with x hx
  have hx' := hA (left_mem_Icc.mpr hδ.le) (Ioc_subset_Icc_self hx) hx.1.le
  simp only [H, h0, mul_zero] at hx'
  exact nonpos_of_mul_nonpos_right hx' (exp_pos _)

theorem closed_mean (hw : SmoothNear w) (hf : SmoothNear f)
    (hp : ∀ r, f (r,period) = f (r,0))
    (he : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ θ,
      along ex (fun y => y.1 * w y) (r,θ) = along ey f (r,θ)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), mean w r = 0 := by
  let b (y : Plane) := y.1 * w y
  have hb : SmoothNear b := hw.mono fun _ hs θ => contDiffAt_fst.mul (hs θ)
  have hz : mean b 0 = 0 := by simp [mean, b]
  have hc := hb.diff.self_of_nhds.continuousAt
  have hd : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt (mean b) 0 r := by
    filter_upwards [hb.diff.filter_mono nhdsWithin_le_nhds,
      hf.filter_mono nhdsWithin_le_nhds, he.filter_mono nhdsWithin_le_nhds] with r hr hf' he'
    have hm : mean (along ex b) r = mean (along ey f) r := by
      unfold mean
      exact intervalIntegral.integral_congr fun θ _ => he' θ
    rwa [hm, mean_dy hf' (hp r)] at hr
  have h₁ := eventually_nonpos (G := fun _ => 0) (K := 0) hz hc
    (hd.mono fun _ hx => ⟨hx, by simp⟩)
  have h₂ := eventually_nonpos (F := fun x => -mean b x) (G := fun _ => -0)
    (K := 0) (by simp [hz]) hc.neg (hd.mono fun _ hx => ⟨hx.neg, by simp⟩)
  filter_upwards [h₁, h₂, self_mem_nhdsWithin] with r hr hl (ht : 0 < r)
  have h : r * mean w r = 0 := by
    rw [mean, ← intervalIntegral.integral_const_mul]
    exact le_antisymm hr (neg_nonpos.mp hl)
  exact (mul_eq_zero.mp h).resolve_left ht.ne'

theorem eventual_zeros {F G D : ℝ → ℝ} {K : ℝ} (h0 : F 0 = 0)
    (hc : ContinuousAt F 0)
    (hd : ∀ᶠ r in 𝓝[>] (0 : ℝ), HasDerivAt F (G r) r ∧ 0 ≤ F r ∧
      0 ≤ D r ∧ G r ≤ K * F r - D r) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), F r = 0 ∧ D r = 0 := by
  have hle := eventually_nonpos (G := G) (K := K) h0 hc
    (hd.mono fun _ h => ⟨h.1, h.2.2.2.trans (sub_le_self _ h.2.2.1)⟩)
  have he : ∀ᶠ r in 𝓝[>] (0 : ℝ), F r = 0 :=
    (hd.and hle).mono fun _ h => le_antisymm h.2 h.1.2.1
  filter_upwards [hd, he, eventually_eventually_nhdsWithin.mpr he, self_mem_nhdsWithin]
    with r hr hz hz' (ht : 0 < r)
  have heq : F =ᶠ[𝓝 r] (fun _ => 0) := by
    rwa [nhdsWithin_eq_nhds.mpr (Ioi_mem_nhds ht)] at hz'
  have hg := hr.1.unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq heq)
  exact ⟨hz, le_antisymm (by linarith only [hr.2.2.2, hg, congrArg (K * ·) hz]) hr.2.2.1⟩

end TruthMines.Results.KillingScreenRigidity
end
