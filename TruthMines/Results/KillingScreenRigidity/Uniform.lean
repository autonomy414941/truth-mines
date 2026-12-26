module

public import TruthMines.Results.KillingScreenRigidity.Balance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open Filter Set Real
open scoped ContDiff Topology
open TruthMines.Results.SmoothExtremalKerrUniqueness

namespace TruthMines.Results.KillingScreenRigidity

open TruthMines.Results.StationaryPrehorizonClosure (along ex ey along_smooth along_comm along_eq along_zero)

/-! # Uniformity in the angle and the orientation of the frame -/

theorem uniform_bound {a b : Field} (ha : ∀ θ : ℝ, ContinuousAt a (0,θ))
    (hb : ∀ θ : ℝ, ContinuousAt b (0,θ)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), 2 * K + 1 ≤ 1 / r ∧
      ∀ θ ∈ angles, |a (r,θ)| + 1 ≤ K ∧ |b (r,θ)| ≤ K := by
  let f (q : Plane) := |a q| + 1 + |b q|
  have hc : ∀ θ : ℝ, ContinuousAt f (0,θ) :=
    fun θ => ((ha θ).abs.add continuousAt_const).add (hb θ).abs
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := period)).exists_bound_of_continuousOn
    (line_cont hc).continuousOn
  let K := max M 0 + 1
  have hu : ∀ᶠ r in 𝓝 (0:ℝ), ∀ θ ∈ angles,
      |a (r,θ)| + 1 ≤ K ∧ |b (r,θ)| ≤ K := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro θ hθ
    have ht : f (0,θ) < K := by
      have hh : f (0,θ) ≤ M := (le_abs_self _).trans (by simpa using hM θ hθ)
      unfold K
      linarith only [hh, le_max_left M 0]
    filter_upwards [(hc θ).eventually (gt_mem_nhds ht)] with q hq
    change |a q| + 1 + |b q| < K at hq
    constructor <;> linarith [abs_nonneg (a q), abs_nonneg (b q)]
  refine ⟨K, by unfold K; linarith [le_max_right M 0], ?_⟩
  filter_upwards [hu.filter_mono nhdsWithin_le_nhds,
    tendsto_inv_nhdsGT_zero.eventually (eventually_ge_atTop (2*K+1))] with r hr hx
  exact ⟨by rwa [one_div], hr⟩

theorem orientation {d : ℝ → ℝ} (hc : Continuous d) (hn : ∀ θ ∈ angles, d θ ≠ 0) :
    ∃ σ : ℝ, ∀ θ ∈ angles, σ * |d θ| = d θ := by
  rcases (hn 0 (left_mem_Icc.mpr period_pos.le)).lt_or_gt with h|h
  · refine ⟨-1, fun θ hθ => ?_⟩
    have ht : d θ < 0 := by
      by_contra! hx
      obtain ⟨φ,hφ,hz⟩ := intermediate_value_Icc hθ.1 hc.continuousOn
        (show (0:ℝ) ∈ Icc (d 0) (d θ) from ⟨h.le,hx⟩)
      exact hn φ ⟨hφ.1,hφ.2.trans hθ.2⟩ hz
    rw [abs_of_neg ht, neg_one_mul, neg_neg]
  · refine ⟨1, fun θ hθ => ?_⟩
    have ht : 0 < d θ := by
      by_contra! hx
      obtain ⟨φ,hφ,hz⟩ := intermediate_value_Icc' hθ.1 hc.continuousOn
        (show (0:ℝ) ∈ Icc (d θ) (d 0) from ⟨hx,h.le⟩)
      exact hn φ ⟨hφ.1,hφ.2.trans hθ.2⟩ hz
    rw [abs_of_pos ht, one_mul]

theorem uniform_positive {a d : Field} (ha : ∀ θ : ℝ, ContinuousAt a (0,θ))
    (hd : ∀ θ : ℝ, ContinuousAt d (0,θ)) (hp : ∀ θ : ℝ, 0 < a (0,θ))
    (hn : ∀ θ : ℝ, d (0,θ) ≠ 0) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ θ ∈ angles, 0 < a (r,θ) ∧ d (r,θ) ≠ 0 := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro θ _
  exact ((ha θ).eventually (lt_mem_nhds (hp θ))).and ((hd θ).eventually_ne (hn θ))

theorem arg_small {P : Plane → Prop} (hp : ∀ᶠ x in 𝓝 (0:Plane), P x) :
    ∀ᶠ r in 𝓝 (0:ℝ), ∀ θ : ℝ, P (arg (r,θ)) := by
  obtain ⟨ε, hε, hs⟩ := Metric.mem_nhds_iff.mp hp
  filter_upwards [Metric.ball_mem_nhds (0:ℝ) hε] with r hr θ
  apply hs
  rw [Metric.mem_ball, dist_zero_right, arg, norm_smul]
  have he : ‖ray θ‖ ≤ 1 := by
    rw [ray, Prod.norm_def, max_le_iff]
    exact ⟨abs_cos_le_one _, abs_sin_le_one _⟩
  simpa only [Metric.mem_ball, dist_zero_right] using
    lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg r) he)
      (show ‖r‖ < ε by simpa only [Metric.mem_ball, dist_zero_right] using hr)

end TruthMines.Results.KillingScreenRigidity
end
