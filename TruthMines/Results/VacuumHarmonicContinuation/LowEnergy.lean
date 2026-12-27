module

public import TruthMines.Results.VacuumHarmonicContinuation.LapseWeight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform low energy by the one-sided multiplier -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

def lowExponent (Λ : ℝ) := Λ * energyK Λ * gapK Λ

def lowWeight (g : Sym2Field4) (R Λ : ℝ) (f : ℝ → ℝ) :=
  tilt g R f (lowExponent Λ)

theorem energyK_pos {Λ : ℝ} (hl : 0 < Λ) : 0 < energyK Λ := by
  unfold energyK
  positivity

namespace Data

variable {g : Sym2Field4} {U : Set V} {p : V} {t R Λ : ℝ} {f : ℝ → ℝ}
  (b : Data g U R Λ f)
include b

theorem low_pos : 0 < lowExponent Λ := mul_pos (mul_pos b.pos (energyK_pos b.pos))
  (lt_of_lt_of_le (by norm_num) b.gap_big)

theorem low_slope (hp : p ∈ outer R) (v : Direction) (hv : causal (g p) v) :
    slope v (lowWeight g R Λ f) p ≤
      -(Λ * (energyK Λ * mag g 2 p) * lowWeight g R Λ f p * v 0) := by
  unfold lowWeight
  rw [b.tilt_slope hp b.loss.cont]
  have he := mul_le_mul_of_nonneg_left (b.causal_gap p hp v hv)
    (mul_pos (mul_pos b.pos (energyK_pos b.pos)) (tilt_pos g R f (lowExponent Λ) p)).le
  unfold lowExponent at *
  linarith only [he]

theorem low_dissipate (hp : p ∈ outer R) :
    Ddiv g (waveCurrent g 2 (lowWeight g R Λ f)) p ≤ 0 := by
  have he := current_coercive b.toPatch hp 2 (b.tilt_cont hp b.loss.cont (lowExponent Λ))
    (tilt_pos _ _ _ _ _).le (mul_nonneg (energyK_pos b.pos).le (mag_nn g 2 p))
    ((le_abs_self _).trans (low_div b.geo (b.mem hp) (b.lapse_pos hp) (b.upper hp) b.wave))
    (b.low_slope hp)
  exact he.trans_eq (by unfold mag; ring)

theorem low_deriv (ht : t ∈ times R) :
    ∃ v, HasDerivAt (waveEnergy g 2 (lowWeight g R Λ f)) v t ∧ v ≤ 0 := by
  have he := energy_rate (f := lowWeight g R Λ f) b.toPatch ht 2
    (fun _ hx => b.tilt_cont (point_outer ht hx) b.loss.cont _)
    (fun _ => (tilt_pos _ _ _ _ _).le)
    (k := fun _ => 0) continuousOn_const
    (fun _ hx => b.low_dissipate (point_outer ht (Metric.ball_subset_closedBall hx)))
  simpa [cut] using he

theorem low_bound (ht : t ∈ times R) :
    waveEnergy g 2 (lowWeight g R Λ f) t ≤ waveEnergy g 2 (lowWeight g R Λ f) (-R) := by
  let F := waveEnergy g 2 (lowWeight g R Λ f)
  have he (s : ℝ) (hs : s ∈ Icc (-R) t) := b.low_deriv (Past.start_sub ht hs)
  have hh : (∫ _ in (-R)..t, (0:ℝ)) ≤ -F t - -F (-R) := by
    refine Past.gain (f := fun s => -F s) ht.1 ?_ continuousOn_const ?_
    · intro s hs
      obtain ⟨v,hv,_⟩ := he s hs
      exact hv.neg.continuousAt.continuousWithinAt
    intro s hs
    obtain ⟨v,hv,hx⟩ := he s (Ioo_subset_Icc_self hs)
    exact ⟨-v,hv.neg,neg_nonneg.mpr hx⟩
  simp only [intervalIntegral.integral_zero] at hh
  change F t ≤ F (-R)
  linarith only [hh]

end Data

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
