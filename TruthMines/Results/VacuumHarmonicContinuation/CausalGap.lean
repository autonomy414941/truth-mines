module

public import TruthMines.Results.VacuumHarmonicContinuation.CriticalGap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One-sided control of the Hessian of time by the lapse -/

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

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

def gapK (Λ : ℝ) := 16*Λ^2

variable {R Λ σ : ℝ} (b : Patch g U R Λ) (hp : p ∈ outer R)

namespace Patch

include b

theorem gap_big : 4 ≤ gapK Λ := by
  unfold gapK
  nlinarith only [b.big]

include hp

theorem unscale {x : ℝ} (hx : 0 ≤ x) : x ≤ Λ^2 * ((admLapse4 g p)^2 * x) := by
  have he := (inv_le_iff_one_le_mul₀ b.pos).mp (b.lower hp)
  have hl := pow_le_pow_left₀ zero_le_one he 2
  rw [one_pow,mul_pow,mul_comm] at hl
  rw [← mul_assoc]
  exact le_mul_of_one_le_left hx hl

variable (hs : 0 ≤ σ) (hc : criticalBound g p σ)
include hs hc

theorem gap_trace :
    mag g 2 p ≤ 4 * (normalTrace g p + gapK Λ * σ) := by
  have he := b.observed_clock hp hs hc
  rw [← trace_mass b.geo (b.mem hp) b.wave] at he
  have hu : (1:ℝ) ≤ Λ^2 * (admLapse4 g p)^2 := by
    rw [← mul_pow,mul_comm]
    exact one_le_pow₀ ((inv_le_iff_one_le_mul₀ b.pos).mp (b.lower hp))
  apply le_of_mul_le_mul_left _ (pow_pos (b.lapse_pos hp) 2)
  unfold gapK
  linarith only [he,mul_le_mul_of_nonneg_right hu hs,hs]

theorem gap_unit {v : Direction} (hv : v 0 = 1) (hf : causal (g p) v) :
    mag g 2 p ≤ gapK Λ * (slope v (logN g) p + gapK Λ * σ) := by
  have hy := mag_nn g 2 p
  have he := b.observed_clock hp hs hc
  have hb := b.critical_direction hp hc hv hf
  have ht : (admLapse4 g p)^2 * mag g 2 p ≤
      16*(slope v (logN g) p + gapK Λ * σ) := by
    linarith only [he,hb,mul_le_mul_of_nonneg_right b.gap_big hs,hs]
  refine (b.unscale hp hy).trans ?_
  exact (mul_le_mul_of_nonneg_left ht (sq_nonneg Λ)).trans_eq (by unfold gapK; ring)

end Patch

theorem normalize {v : Direction} (hv : 0 < v 0) (hf : causal (g p) v) :
    causal (g p) ((v 0)⁻¹ • v) := by
  constructor
  · simp [Pi.smul_apply,inv_mul_cancel₀ hv.ne']
  rw [Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hv).le
    (mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hv).le hf.2)

theorem slope_scale (c : ℝ) (v : Direction) (f : V → ℝ) (p : V) :
    slope (c • v) f p = c * slope v f p := by
  simp only [slope,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]

theorem Patch.only_zero {v : Direction} (b : Patch g U R Λ) (hp : p ∈ outer R)
    (hv : v 0 = 0) (hf : causal (g p) v) : v = 0 := by
  have ht := b.margin.fast p hp v hf
  rw [hv,norm_le_zero_iff] at ht
  funext i
  exact Fin.cases hv (fun j => congrArg (fun y : Space => y j) ht) i

theorem Patch.gap_causal (b : Patch g U R Λ) (hp : p ∈ outer R)
    (hs : 0 ≤ σ) (hc : criticalBound g p σ) {v : Direction} (hf : causal (g p) v) :
    mag g 2 p * v 0 ≤ gapK Λ * (slope v (logN g) p + gapK Λ * σ * v 0) := by
  rcases eq_or_lt_of_le hf.1 with hv|hv
  · rw [b.only_zero hp hv.symm hf]
    simp [slope]
  have he := b.gap_unit hp hs hc (v := (v 0)⁻¹ • v)
    (by simp [inv_mul_cancel₀ hv.ne']) (normalize hv hf)
  rw [slope_scale] at he
  have hh := mul_le_mul_of_nonneg_left he hv.le
  rw [mul_left_comm (v 0) (gapK Λ),mul_add,mul_inv_cancel_left₀ hv.ne'] at hh
  linarith only [hh]

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
