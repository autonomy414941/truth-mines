module

public import TruthMines.Results.VacuumHarmonicContinuation.LogSpeed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A clipped loss function and its two one-sided estimates -/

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

variable {g : Sym2Field4} {U : Set V} {p : V} {R Λ t s T' A C σ : ℝ}
  {x : Vec3} {f j : ℝ → ℝ} {v : Direction}

def level (g : Sym2Field4) (σ : ℝ) (j : ℝ → ℝ) (p : V) :=
  normalTrace g p + j (p 0) + σ⁻¹ / depth p

/-- Bounds needed on the clipped function for the spatial and energy weights. -/
structure Schedule (g : Sym2Field4) (R Λ T' σ : ℝ) (j : ℝ → ℝ) : Prop where
  pos : 0 < σ
  cont : ContinuousOn j (times R)
  nn : ∀ t ∈ times R, 0 ≤ j t
  lower : ∀ p ∈ strip R T', 0 < depth p →
    mag g 2 p / 4 + σ⁻¹ / depth p / 2 ≤ level g σ j p
  gap : ∀ p ∈ strip R T', 0 < depth p → ∀ v : Direction, causal (g p) v →
    mag g 2 p * v 0 ≤ gapK Λ * (slope v (logN g) p + j (p 0)*v 0) + σ⁻¹ / depth p * v 0

def capFactor (C Λ σ : ℝ) := clipFactor C ((gapK Λ)^2 + 4) σ

theorem capFactor_pos (hc : 0 < C) (Λ : ℝ) (hs : 0 < σ) : 0 < capFactor C Λ σ := by
  unfold capFactor clipFactor
  positivity

theorem Data.schedule (b : Data g U R Λ f) (h : Bounds g R C)
    (ha : Capacity g R T' A) (hs : 0 < σ) :
    Schedule g R Λ T' σ (Past.clip f (capFactor C Λ σ * A^4)) := by
  let D := (gapK Λ)^2 + 4
  let m := capFactor C Λ σ * A^4
  have hm : 0 ≤ m := mul_nonneg (capFactor_pos h.pos Λ hs).le (by positivity)
  have hx (p : V) (hp : p ∈ strip R T') (hd : 0 < depth p) :
      D * mag g 2 p ≤ m + σ⁻¹/depth p/2 := by
    rw [show σ⁻¹/depth p/2 = σ⁻¹/(2*depth p) by ring]
    exact (h.weighted ha hp hd).truncate hs (by unfold D; positivity)
  refine ⟨hs,Past.clip_cont b.loss.cont m,fun t ht => le_min (b.loss.nn t ht) hm,?_,?_⟩
  · intro p hp hd
    have hy := mag_nn g 2 p
    have he : 0 ≤ σ⁻¹ / depth p := by positivity
    unfold level Past.clip
    rcases le_total (f (p 0)) m with hh|hh
    · rw [min_eq_left hh]
      linarith only [he,b.trace p hp.1]
    rw [min_eq_right hh]
    have hu := hx p hp hd
    unfold D at hu
    linarith only [hu,(abs_le.mp (trace_le g p)).1,hy,mul_nonneg (sq_nonneg (gapK Λ)) hy]
  intro p hp hd v hv
  have hv₀ := hv.1
  have he : 0 ≤ σ⁻¹/depth p*v 0 := by positivity
  unfold Past.clip
  rcases le_total (f (p 0)) m with hh|hh
  · rw [min_eq_left hh]
    exact (b.causal_gap p hp.1 v hv).trans (le_add_of_nonneg_right he)
  rw [min_eq_right hh]
  have hu := mul_le_mul_of_nonneg_right (hx p hp hd) hv₀
  have hg := b.gap_big
  have ht := mul_le_mul_of_nonneg_left (b.log_lower hp.1 hv)
    (le_trans (by norm_num) hg)
  unfold D at hu
  linarith only [hu,ht,he,mul_nonneg (mag_nn g 2 p) hv₀,
    mul_le_mul_of_nonneg_right hg (mul_nonneg hm hv₀),mul_nonneg hm hv₀]

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
