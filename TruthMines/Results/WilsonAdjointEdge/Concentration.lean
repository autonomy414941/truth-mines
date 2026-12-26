module
public import TruthMines.Results.WilsonAdjointEdge.Moment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Concentration by an approximate minimizer of the radial moment.
No compactness of a family of rearrangements is required. -/

open MeasureTheory Metric Filter
open scoped ENNReal

namespace TruthMines.Results.WilsonAdjointEdge.Mirror
@[expose] public section
noncomputable section

structure Trial (w : X → ℝ) (P K : ℝ) (f : X → ℝ) : Prop where
  nn : ∀ x, 0 ≤ f x
  lip : ∀ x y, f x - f y ≤ K * dist x y
  outside : ∀ x, P ≤ ‖x‖ → f x = 0
  vol : volume {x | 0 < f x} ≤ volume {x | 0 < w x}
  mass_eq : (∫⁻ x, ENNReal.ofReal (f x ^ 2)) = ∫⁻ x, ENNReal.ofReal (w x ^ 2)
  lower : ∀ t, inc t f ≤ inc t w

variable {w f : X → ℝ} {P K : ℝ}

theorem Trial.cont (h : Trial w P K f) (hk : 0 < K) : Continuous f := by
  suffices LipschitzWith ⟨K, hk.le⟩ f from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq]
  refine abs_le.mpr ⟨?_, h.lip x y⟩
  change -(K * dist x y) ≤ _
  have h' := h.lip y x
  rw [dist_comm] at h'
  linarith

theorem Trial.int (h : Trial w P K f) (hk : 0 < K) : Integrable (momentFn f) := by
  have hc : Continuous (momentFn f) := (continuous_norm.pow 2).mul (h.cont hk)
  apply hc.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : X) P)
  intro z hz
  simp only [mem_closedBall, dist_zero_right]
  by_contra! hlt
  exact hz (by simp [momentFn, h.outside _ hlt.le])

theorem Trial.polar (h : Trial w P K f) (hk : 0 < K) (p : Mirror) :
    Trial w P K (p.polar f) := by
  have hf := (h.cont hk).measurable
  exact ⟨p.polar_nonneg h.nn, p.polar_lip hk.le h.lip, p.polar_vanish h.nn h.outside,
    (p.volume_polar hf).trans_le h.vol,
    (p.pair_lintegral hf (F := fun a => ENNReal.ofReal (a ^ 2)) (by fun_prop)).trans h.mass_eq,
    fun t => (p.inc_polar t hf).trans (h.lower t)⟩

theorem concentration {r ε δ : ℝ} (hw : Trial w P K w) (hk : 0 < K)
    (hr : 0 < r) (he : 0 < ε) (hd : 0 < δ)
    (hv : volume {x | 0 < w x} < volume (ball (0 : X) r)) :
    ∃ f, Trial w P K f ∧ ∀ y, r+ε ≤ ‖y‖ → f y ≤ δ := by
  let ρ := min (ε/4) (δ/4/K)
  have hp : 0 < ρ := by unfold ρ; positivity
  have hs : K * ρ ≤ δ/4 := by
    rw [mul_comm]
    exact (le_div_iff₀ hk).mp (min_le_right _ _)
  let c := ε^2/4 * (δ/2) * volume.real (ball (0 : X) ρ)
  have hc : 0 < c := by
    have hb : 0 < volume.real (ball (0 : X) ρ) :=
      ENNReal.toReal_pos (measure_ball_pos volume _ hp).ne' measure_ball_lt_top.ne
    unfold c
    positivity
  let S := moment '' {g | Trial w P K g}
  have hn : S.Nonempty := ⟨moment w, w, hw, rfl⟩
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    change Trial w P K g at hg
    exact integral_nonneg fun z => mul_nonneg (sq_nonneg _) (hg.nn z)
  obtain ⟨_, ⟨g, hg, rfl⟩, hm⟩ := exists_lt_of_csInf_lt hn
    (show sInf S < sInf S + c/2 by linarith)
  change Trial w P K g at hg
  refine ⟨g, hg, ?_⟩
  intro y hy
  by_contra! hgy
  obtain ⟨x, hx, h0⟩ : ∃ x ∈ ball (0 : X) r, g x = 0 := by
    by_contra! h
    apply (hg.vol.trans_lt hv).not_ge
    exact measure_mono fun x hx => (hg.nn x).lt_of_ne (h x hx).symm
  obtain ⟨p, hxy⟩ := exists_flip (x := x) (y := y)
    (by simp only [mem_ball, dist_zero_right] at hx; linarith)
  have hg' := hg.polar hk p
  have hlo : sInf S ≤ moment (p.polar g) := csInf_le hb ⟨_, hg', rfl⟩
  obtain ⟨hi, hint⟩ := p.gain_int (hg.int hk) (hg'.int hk)
  have hball : c ≤ ∫ z in ball x ρ, p.gain g z := by
    unfold c
    rw [← Measure.addHaar_real_ball_center volume x ρ]
    refine setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne ?_
      hi.integrableOn
    intro z hz
    exact p.gain_lower hr he hd hk.le (min_le_left _ _) hs
      (by simpa using (mem_ball.mp hx).le) (by rwa [hxy]) hg.lip h0 (by rw [hxy]; exact hgy.le) hz
  have htot := hball.trans (setIntegral_le_integral hi (Eventually.of_forall (p.gain_nn g)))
  linarith

end
end
end TruthMines.Results.WilsonAdjointEdge.Mirror
