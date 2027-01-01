module

public import TruthMines.Results.SobolevTransport.Filter
public import TruthMines.Results.SobolevTransport.Spectrum

/-!
# Transport tests paid for by localized Fourier energy
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SobolevTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open TruthMines.FourierCritical
open TruthMines.WeightedFourier

variable {d k : ℕ} [NeZero d] {h p a b D F B : ℝ} {μ ν : Measure (Space d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {W : WeightedFourier.Profile}

def constant (d : ℕ) (h B : ℝ) := cost d h 1 * √B * (2:ℝ)^loss d

lemma constant_pos (d : ℕ) [NeZero d] (h : ℝ) (hB : 0 < B) : 0 < constant d h B :=
  mul_pos (mul_pos (cost_pos _ _ one_pos) (Real.sqrt_pos.mpr hB)) (by positivity)

lemma Energy.controls (E : Energy μ ν h D) (W : WeightedFourier.Profile) (k : ℕ)
    (hp : 0 < p) (hh : 0 < h) (ha : 0 < a) (hm : loss d = a+b)
    (hb : b + h = p) (hF : 0 < F) (hD : 0 < D) (hB : 0 < B)
    (hK : ∀ ξ, ‖𝓕 (kernel (bell d)) ξ‖^2 ≤ B * decay h ξ) :
    Controls W μ ν p F k (charge W μ ν h p b a D F (constant d h B) k) := by
  intro r j hr hj hlo hle H f hH hf
  have hs := radius_pos' k
  have hx := mul_pos hs hr
  have hk : 1 ≤ 2*h+(d:ℝ) := by
    have hu : 1 ≤ (d:ℝ) := by exact_mod_cast NeZero.pos d
    linarith
  have he := filtered_window one_pos
    (mul_nonneg (Real.sqrt_nonneg B) (level_nn μ ν h (radius k*r)))
    (E.filtered hk hB hK hx) hs hr hle (radius_mono hj) hH hf
  have hc := charge_le μ ν h hp ha hm hF hD
    (mul_pos (cost_pos d h one_pos) (Real.sqrt_pos.mpr hB)) hx hj hlo
  have ht : (radius k*r)^p = (radius k*r)^b * (radius k*r)^h := by
    rw [← Real.rpow_add hx,hb]
  rw [ht,mul_assoc]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hH.le
  refine le_trans (le_of_eq ?_) (add_le_add hc le_rfl)
  ring

end TruthMines.SobolevTransport
