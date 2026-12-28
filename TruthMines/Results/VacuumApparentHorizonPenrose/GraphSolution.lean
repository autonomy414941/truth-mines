module

public import TruthMines.Results.VacuumApparentHorizonPenrose.PoleRegularity

/-!
# A smooth solution beyond both ends of the cosine interval

We solve the exact equation, including the two singular endpoints. The first
derivative is recovered from the flux. The regularity gain for all weighted
powers supplies one more derivative of the right hand side at every step.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Measure Set
open scoped ContDiff ENNReal Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces

namespace Pole

private lemma smooth_forcing (hc : AxisymmetricCoreBounds) (hg : AxisymmetricGraphBounds)
    {h : Corr} (hh : h ∈ ball) {n : ℕ} (hf : ContDiffOn ℝ n (profile h) window)
    (hw : ∀ k, ContDiffOn ℝ n (weighted (velocity h) k) window) :
    ContDiffOn ℝ n (forcing (profile h) (velocity h)) window := by
  apply window_open.contDiffOn_iff.mpr
  intro u hu
  have hu' : u ∈ Icc (-9 / 8 : ℝ) (9 / 8) := Ioo_subset_Icc_self hu
  obtain ⟨hr,hv⟩ := in_band hg hh hu'
  exact graph_smooth_of_weighted hc (hf.contDiffAt (window_open.mem_nhds hu))
    (fun i _ => (hw i).contDiffAt (window_open.mem_nhds hu)) (tilt_regular hc hr hu' hv)

theorem velocity_smooth (hc : AxisymmetricCoreBounds) (hg : AxisymmetricGraphBounds)
    {h : Corr} (hh : h ∈ ball)
    (hfix : ∀ u ∈ Icc (0 : ℝ) (9 / 8), liftH h u = update h u) :
    ContDiffOn ℝ ∞ (velocity h) window := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero =>
    rw [Nat.cast_zero, contDiffOn_zero]
    exact (velocity_cont h).continuousOn
  | succ n ih =>
    have hf := smooth_succ ih (fun u _ => profile_deriv h u)
    have hw (k : ℕ) : ContDiffOn ℝ n (weighted (velocity h) k) window := by
      unfold weighted weight
      fun_prop
    have hle : (n : WithTop ℕ∞) ≤ ↑(n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
    have hg0 := smooth_forcing hc hg hh (hf.of_le hle) hw
    have hd := fun u (hu : u ∈ window) => velocity_flux_deriv hfix hu
    have hg1 := smooth_forcing hc hg hh hf (weighted_smooth_succ ih hg0 hd)
    exact recover_slope (velocity_cont h).continuousOn hg1 hd

end Pole

/-- A graph with a smooth extension across both poles, uniform slope bounds and
    the exact angular equation. -/
structure SolvesAxGraph (f : ℝ → ℝ) : Prop where
  smooth : ContDiffOn ℝ ∞ f Pole.window
  band : ∀ u ∈ Icc (-1 : ℝ) 1, f u ∈ graphBand ∧ deriv f u ∈ slopeBand
  narrow : ∀ u ∈ Icc (-1 : ℝ) 1, -40962 / 100000 ≤ f u ∧ f u ≤ -4082 / 10000
  equation : ∀ u ∈ Icc (-1 : ℝ) 1, sphereOp f u = axGraphRhs (f u) u (deriv f u)

lemma unit_mem_window {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) : u ∈ Pole.window :=
  ⟨by linarith [hu.1],by linarith [hu.2]⟩

lemma SolvesAxGraph.smoothAt {f : ℝ → ℝ} (hf : SolvesAxGraph f)
    {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) : ContDiffAt ℝ ∞ f u :=
  hf.smooth.contDiffAt (Pole.window_open.mem_nhds (unit_mem_window hu))

open Pole in
private lemma narrow_profile {h : Corr} (hh : h ∈ ball) {u : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1) :
    -40962 / 100000 ≤ profile h u ∧ profile h u ≤ -4082 / 10000 := by
  have hsq : u ^ 2 ≤ 1 := by nlinarith [hu.1,hu.2]
  have h4 : u ^ 4 ≤ u ^ 2 := by nlinarith [sq_nonneg u]
  have h6 : u ^ 6 ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right h4 (sq_nonneg u)]
  have hseed : -409575 / 1000000 ≤ seedF u ∧ seedF u ≤ -408252 / 1000000 := by
    unfold seedF
    constructor
    · linarith only [hsq,h6,sq_nonneg (1 - u ^ 2)]
    · linarith only [h4,sq_nonneg u,pow_nonneg (sq_nonneg u) 3]
  have hd : |profile h u - seedF u| ≤ 25 / 16 * dist h 0 := by
    rcases le_total 0 u with hp|hn
    · simpa using profile_diff h 0 (u := u) ⟨hp,by linarith [hu.2]⟩
    · have h0 := profile_diff h 0 (u := -u) ⟨neg_nonneg.mpr hn,by linarith [hu.1]⟩
      rwa [profile_even,profile_even,profile_zero] at h0
  rw [abs_le] at hd
  constructor <;> linarith [hd.1,hd.2,hseed.1,hseed.2,mem_ball.mp hh]

open Pole in
theorem exists_ax_graph (hc : AxisymmetricCoreBounds) (hg : AxisymmetricGraphBounds) :
    ∃ f : ℝ → ℝ, SolvesAxGraph f := by
  obtain ⟨h,hh,hfix⟩ := exists_fixed hc hg
  have hv := velocity_smooth hc hg hh hfix
  have heq : deriv (profile h) = velocity h := funext fun u => (profile_deriv h u).deriv
  refine ⟨profile h, ?_, ?_, fun _ => narrow_profile hh, ?_⟩
  · apply contDiffOn_infty.mpr
    intro n
    have hsn := smooth_succ (contDiffOn_infty.mp hv n) (fun u _ => profile_deriv h u)
    exact hsn.of_le (by exact_mod_cast Nat.le_succ n)
  · intro u hu
    rw [heq]
    exact in_band hg hh (Ioo_subset_Icc_self (unit_mem_window hu))
  · intro u hu
    have hu' := unit_mem_window hu
    have hd := ((hv.contDiffAt (window_open.mem_nhds hu')).differentiableAt
      (by simp)).hasDerivAt
    have h1 := ((weight_deriv u).mul hd).unique (velocity_flux_deriv hfix hu')
    unfold sphereOp
    rw [heq]
    unfold forcing weight at h1
    linarith

end TruthMines.VacuumApparentHorizonPenrose
