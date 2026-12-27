module

public import TruthMines.Results.VacuumHarmonicContinuation.PulseCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Energy variation with a differentiable multiplier -/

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

variable {g : Sym2Field4} {U : Set V} {p : V} {t R Λ : ℝ}
  {F : Current} {f k : V → ℝ}
theorem current_rule (h : Region g U) (hp : p ∈ U) (r : ℕ)
    (hw : ContDiffAt ℝ 1 f p) :
    Ddiv g (waveCurrent g r f) p =
      density g p * (f p * divergence g (vector g (waveFlow g r)) p +
        slope (inChart g p (waveFlow g r p)) f p) := by
  have he (d : Idx) : Rate g p d f (derivAlong g p d f) := ⟨hw,rfl⟩
  unfold Ddiv waveCurrent attach waveFlow
  rw [div_weight h hp (pulse_step h hp r) he,slope_chart]
  congr 2
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem current_coercive (b : Patch g U R Λ) (hp : p ∈ outer R) (r : ℕ)
    (hw : ContDiffAt ℝ 1 f p) (hn : 0 ≤ f p) {c d : ℝ} (hc : 0 ≤ c)
    (hd : divergence g (vector g (waveFlow g r)) p ≤ d)
    (hs : ∀ v, causal (g p) v → slope v f p ≤ -(Λ*c*f p*v 0)) :
    Ddiv g (waveCurrent g r f) p ≤
      density g p * (f p*d - c * f p * mag g (r+1) p^2) := by
  rw [current_rule b.geo (b.mem hp) r hw]
  have he := hs _ (pulse_causal b.geo (b.mem hp) (b.lapse_pos hp) (T g (r+1) p))
  rw [inChart_time,pulse_time] at he
  have hu : 1 ≤ (admLapse4 g p)⁻¹ * Λ :=
    (one_le_inv_mul₀ (b.lapse_pos hp)).mpr (b.upper hp)
  rw [sub_eq_add_neg]
  refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hd hn) ?_)
    (density_nn _ _)
  unfold waveFlow mag
  linarith only [he,mul_le_mul_of_nonneg_right hu
    (mul_nonneg (mul_nonneg hc hn) (sq_nonneg (size (T g (r+1) p))))]

theorem energy_rate (b : Patch g U R Λ) (ht : t ∈ times R) (r : ℕ)
    (h : ∀ x ∈ ball t, ContDiffAt ℝ 1 f (point t x))
    (hn : ∀ om, 0 ≤ f (rim t om))
    (hk : onBall t k) (he : ∀ x ∈ openBall t,
      Ddiv g (waveCurrent g r f) (point t x) ≤ k (point t x)) :
    ∃ v, HasDerivAt (waveEnergy g r f) v t ∧ v ≤ cut t k := by
  have hi := onCut.wave b ht r h
  have hd := hi.balance b ht
  rw [wave_slice] at hd
  exact ⟨_,hd,(sub_le_self _ (wave_out b ht r hn)).trans (cut_inside (hi.cont b ht) hk he)⟩

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
