module

public import Mathlib.Analysis.Complex.Schwarz
public import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
For uniformly bounded holomorphic functions, pointwise ultralimits are
holomorphic. The Schwarz estimate gives the local uniformity needed to
pass to the limit. The ultrafilter lets us compare two subsequences.
-/

@[expose] public section

noncomputable section
namespace TruthMines.Probability.EwensInvariantSets

open Filter Set Metric
open scoped Topology

theorem analytic_limit {U : Set ℂ} (hU : IsOpen U) (l : Ultrafilter ℕ)
    (F : ℕ → ℂ → ℂ) (hF : ∀ n, DifferentiableOn ℂ (F n) U)
    (B : ℝ) (hB : ∀ n z, z ∈ U → ‖F n z‖ ≤ B) :
    ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f U ∧
      ∀ z ∈ U, Tendsto (fun n ↦ F n z) (l : Filter ℕ) (𝓝 (f z)) := by
  have point (z : ℂ) : ∃ w : ℂ, z ∈ U →
      Tendsto (fun n ↦ F n z) (l : Filter ℕ) (𝓝 w) := by
    by_cases hz : z ∈ U
    · obtain ⟨w, _, hw⟩ := (isCompact_closedBall (0 : ℂ) B).ultrafilter_le_nhds
        (l.map (fun n ↦ F n z)) (by
          rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
          exact Eventually.of_forall fun n ↦ by
            simpa only [mem_preimage, mem_closedBall, dist_zero_right] using hB n z hz)
      rw [Ultrafilter.coe_map] at hw
      exact ⟨w, fun _ ↦ hw⟩
    · exact ⟨0, fun h ↦ (hz h).elim⟩
  choose f hf using point
  have hu : TendstoLocallyUniformlyOn F f (l : Filter ℕ) U := by
    rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
    have est (n : ℕ) (y : ℂ) (hy : y ∈ ball x r) :
        dist (F n y) (F n x) ≤ (B + B) / r * dist y x := by
      exact Complex.dist_le_div_mul_dist_of_mapsTo_ball ((hF n).mono hball)
        (fun z hz ↦ mem_closedBall.mpr <| (dist_le_norm_add_norm _ _).trans
          (add_le_add (hB n z (hball hz)) (hB n x hx))) hy
    have small : ∀ᶠ y in 𝓝 x, (B + B) / r * dist y x < ε / 3 :=
      (show Continuous (fun y ↦ (B + B) / r * dist y x) by fun_prop).continuousAt
        |>.eventually (gt_mem_nhds (by simp [hε]))
    refine ⟨ball x r ∩ {y | (B + B) / r * dist y x < ε / 3},
      mem_nhdsWithin_of_mem_nhds (inter_mem (ball_mem_nhds x hr) small), ?_⟩
    filter_upwards [Metric.tendsto_nhds.mp (hf x hx) (ε / 3) (by positivity)] with n hn
    rintro y ⟨hy, hsmall⟩
    have hy' := le_of_tendsto ((hf y (hball hy)).dist (hf x hx))
      (Eventually.of_forall fun j ↦ est j y hy)
    refine (dist_triangle4 _ (f x) (F n x) _).trans_lt ?_
    rw [dist_comm (f x), dist_comm (F n x) (F n y)]
    change (B + B) / r * dist y x < ε / 3 at hsmall
    linarith [est n y hy]
  exact ⟨f, (hu.differentiableOn (Eventually.of_forall hF) hU).analyticOnNhd hU, hf⟩

end TruthMines.Probability.EwensInvariantSets
