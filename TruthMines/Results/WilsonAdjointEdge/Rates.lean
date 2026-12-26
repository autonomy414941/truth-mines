module
public import TruthMines.Results.WilsonAdjointEdge.Counting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The logarithmic cost at cap radius proportional to the square root of energy. -/

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory Matrix
open MeasureTheory Metric Filter Set
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace TruthMines.Results.WilsonAdjointEdge
@[expose] public section
noncomputable section

namespace Lattice


open Gibbs Real

variable {E K : ℝ}

def reciprocalLog (E : ℝ) := (-log E)⁻¹

theorem reciprocal_pos (he : 0 < E) (he' : E < 1) : 0 < reciprocalLog E :=
  inv_pos.mpr (neg_pos.mpr (log_neg he he'))

theorem log_reciprocal (he : 0 < E) (he' : E < 1) : log E * reciprocalLog E = -1 := by
  rw [reciprocalLog, inv_neg,mul_neg,mul_inv_cancel₀ (log_neg he he').ne]

theorem limit_log {E : ℕ → ℝ} (he : ∀ j, 0 < E j) (ht : Tendsto E atTop (𝓝 0)) :
    Tendsto (fun j => log (E j)) atTop atBot :=
  tendsto_log_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨ht,Eventually.of_forall he⟩)

theorem limit_reciprocal {E : ℕ → ℝ} (he : ∀ j, 0 < E j) (ht : Tendsto E atTop (𝓝 0)) :
    Tendsto (fun j => reciprocalLog (E j)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_neg_atBot_atTop.comp (limit_log he ht))

theorem lower_log (B : ℝ) (hk : 0 < K) (he : 0 < E) :
    log (lowerRate B (K * √E)) = log (lowerRate B K) + 3*log E := by
  have hh : lowerRate B (K * √E) = lowerRate B K * E^3 := by
    rw [lowerRate,lowerRate,mul_pow K,sq_sqrt he.le]
    ring
  rw [hh,log_mul (lowerRate_pos _ hk).ne' (by positivity),log_pow]
  norm_num

theorem alphabet_log (hk : 0 < K) (he : 0 < E) :
    log (alphabet (K * √E)) = log (alphabet K) - log E := by
  rw [alphabet,alphabet,mul_pow,sq_sqrt he.le,show (128:ℝ) / (K^2 * E) = 128 / K^2 / E by field_simp]
  rw [log_div (by positivity) he.ne']

theorem price_log (B : ℝ) (hk : 0 < K) (he : 0 < E) :
    price B (K * √E) = price B K + 3*log E := by
  have hh : testRate B (K * √E) = testRate B K * E := by
    rw [testRate,testRate,← mul_assoc 5 K,mul_pow,sq_sqrt he.le]
    ring
  rw [price,price,alphabet_log hk he,hh,log_mul (by unfold testRate; positivity) he.ne']
  ring

theorem scaled_log {x : ℝ} (he : 0 < E) (he' : E < 1) :
    log x * E^2 / |log E| = log x * E^2 * reciprocalLog E := by
  rw [abs_of_neg (log_neg he he'),div_eq_mul_inv,reciprocalLog]

end Lattice

end
end
end TruthMines.Results.WilsonAdjointEdge
