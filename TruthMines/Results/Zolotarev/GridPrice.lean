module

public import TruthMines.Results.Zolotarev.Resolution

/-!
# Projection cost at the maximal grid resolution
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold (gap massBeyond axis)
open TruthMines.Core.Analysis.TransportDual TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

open TruthMines.WeightedFourier
open TruthMines.SlicingSharpness hiding axis

namespace Plates

open TruthMines.Core.Probability.ProbabilityMixtures
open TruthMines.SlicingSharpness renaming axis → along, noise → jitter, band → strata

variable {n d m p : ℕ} {h κ D : ℝ}

lemma root_power (hh : 0 < h) (d : ℕ) : (h ^ loss d)^2 = h^d := by
  rw [← Real.rpow_mul_natCast hh.le,loss,show (d:ℝ) / 2 * ↑(2:ℕ) = d by push_cast; ring,
    Real.rpow_natCast]

lemma grid_minimum (hh : 0 < h) (hk : 0 < κ) (hm : 0 < m)
    (hu : κ^d < (((m:ℝ)+1)^n)^2 * h^d) :
    κ ^ loss d ≤ (2:ℝ)^n * (m:ℝ)^n * h ^ loss d := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,root_power hh,root_power hk,← mul_pow]
  exact hu.le.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith : (m:ℝ)+1 ≤ 2*m) _) _)
    (by positivity))

def multiplier (d n : ℕ) (κ : ℝ) := tariff d * 2^n / κ ^ loss d

lemma multiplier_pos (d n : ℕ) (hk : 0 < κ) : 0 < multiplier d n κ := by
  have := tariff_pos d
  unfold multiplier
  positivity

lemma grid_price (hh : 0 < h) (hk : 0 < κ) (hm : 0 < m)
    (hu : κ^d < (((m:ℝ)+1)^n)^2 * h^d) (p : ℕ) :
    tariff d * h^p / Fintype.card (Labels n m) ≤ multiplier d n κ * h^((p:ℝ) + loss d) := by
  have ht := tariff_pos d
  rw [grid_count,Nat.cast_pow,multiplier,Real.rpow_add hh,Real.rpow_natCast,div_mul_eq_mul_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul_of_nonneg_left (grid_minimum hh hk hm hu) (by positivity :
    0 ≤ tariff d * h^p)).trans_eq ?_
  ring

lemma projected_mono {μ ν : Measure (Space d)} (h : Projected μ ν p D) {A : ℝ} (ha : D ≤ A) :
    Projected μ ν p A :=
  ⟨h.nn.trans ha,fun e he f L hf => (h.test e he f L hf).trans
    (mul_le_mul_of_nonneg_left ha hf.nonneg)⟩

end Plates

end TruthMines.Zolotarev
