module
public import TruthMines.Results.WilsonAdjointEdge.Rates
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Removal of polynomial prefactors on the logarithmic scale. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice


open Gibbs Real

variable {B K E D M Z : ℝ} {m : ℕ}

theorem scaled_lower (he : 0 < E) (he' : E < 1) (hk : 0 < K)
    (h : 0 < m) (hm : m * E^2 ≤ M) (hp : log (lowerRate B (K * √E)) ≤ 0)
    (hd : (lowerRate B (K * √E))^m / (16*(m:ℝ))^2 ≤ D) :
    0 < D ∧ ((log (lowerRate B K) - 32)*reciprocalLog E - 3)*M ≤
      log D * E^2 / |log E| := by
  have hw := reciprocal_pos he he'
  have hr := lowerRate_pos B (mul_pos hk (sqrt_pos.mpr he))
  have hd' := log_le_log (by positivity) hd
  refine ⟨lt_of_lt_of_le (by positivity) hd, ?_⟩
  rw [log_div (by positivity) (by positivity),log_pow,log_pow] at hd'
  push_cast at hd'
  have ht := log_le_sub_one_of_pos (by positivity : 0 < 16*(m:ℝ))
  have hl : (log (lowerRate B (K * √E))-32)*m ≤ log D := by linarith
  have hh := mul_le_mul_of_nonpos_left hm (show log (lowerRate B (K * √E)) - 32 ≤ 0 by linarith)
  rw [scaled_log he he']
  have hg : (log (lowerRate B K)-32)*reciprocalLog E-3 =
      (log (lowerRate B (K * √E))-32)*reciprocalLog E := by
    rw [lower_log B hk he]
    linarith [log_reciprocal he he']
  rw [hg,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ hw.le
  exact hh.trans (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hl (sq_nonneg _))

theorem unscaled_upper (h : 0 < m) (hd : 0 < D)
    (hu : D ≤ 2^m * (2^m * Real.exp Z) * (m * 3)) :
    log D ≤ (2*log 2+3)*m + Z := by
  have hh := log_le_log hd hu
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_exp] at hh
  linarith [log_le_sub_one_of_pos (by positivity : 0 < (m:ℝ)*3)]

theorem scaled_upper {x y X Y : ℝ} (he : 0 < E) (he' : E < 1)
    (hk : 0 < K) (h : 0 < m) (hm : m * E^2 ≤ M)
    (hr : 0 ≤ log (alphabet (K * √E)))
    (hx : x * E^2 = X) (hy : y * E^2 ≤ Y) (hd : 0 < D)
    (hu : D ≤ 2^m * (2^m * Real.exp
      (price B (K * √E) * x + log (alphabet (K * √E)) * y)) * (m * 3)) :
    log D * E^2 / |log E| ≤
      (2*log 2+3)*M*reciprocalLog E + (price B K*reciprocalLog E-3)*X +
        (log (alphabet K)*reciprocalLog E+1)*Y := by
  have hh := mul_le_mul_of_nonneg_right (unscaled_upper h hd hu) (sq_nonneg E)
  have h2 := log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  rw [add_mul _ _ (E^2), add_mul _ _ (E^2), mul_assoc (2*log 2+3),
    mul_assoc (price _ _), hx,
    mul_assoc (log _)] at hh
  have hv := hh.trans (add_le_add (mul_le_mul_of_nonneg_left hm
    (show 0 ≤ 2*log 2+3 by positivity)) (add_le_add le_rfl (mul_le_mul_of_nonneg_left hy hr)))
  rw [scaled_log he he']
  apply (mul_le_mul_of_nonneg_right hv (reciprocal_pos he he').le).trans
  have h1 : price B (K * √E)*reciprocalLog E = price B K*reciprocalLog E-3 := by
    rw [price_log B hk he]; linarith [log_reciprocal he he']
  have h3 : log (alphabet (K * √E))*reciprocalLog E = log (alphabet K)*reciprocalLog E+1 := by
    rw [alphabet_log hk he]; linarith [log_reciprocal he he']
  rw [← h1,← h3]
  exact le_of_eq (by ring)

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
