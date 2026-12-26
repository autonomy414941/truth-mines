module

public import TruthMines.Results.SphericalSlicing.Mixtures
public import TruthMines.Results.SphericalSlicing.LayerLaw
public import TruthMines.Results.SphericalSlicing.Smoothing

/-!
# A uniform bound on the actual circle transport cost of the mixtures
-/

@[expose] public section

open Set Metric MeasureTheory Real ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SphericalSlicing.Sharp

local notation "N" => gaussianReal 0 1

open TruthMines.PhaseOverlap.Frame

local notation "η" => NormedSpace.normalize

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "S" => sphere (0 : E) 1

def order (n : ℕ) := 2+2*n

private lemma blurred_difference {e : ℂ} (he : ‖e‖ = 1) (f : Tests ℂ)
    {ε h r : ℝ} (hε : 0 < ε) (hh : 0 ≤ h) (hh' : h ≤ ε) (hr : 0 ≤ r)
    {n : ℕ} (hn : 0 < n) :
    |delta (order n) h (blur 1 r (oddMean e f)) 0| ≤
      capCost n * cap n ε r * ((160*π) * ε) := by
  have hm := oddMean_measurable e f
  have hb (t : ℝ) : |delta 2 h (oddMean e f) t| ≤ (160*π) * ε := by
    rcases hh.eq_or_lt with heq|hp
    · simp [← heq, delta]; positivity
    exact (angular_difference e f he hp t).trans
      (mul_le_mul_of_nonneg_left hh' (by positivity))
  rw [order, delta_add, delta_blur _ _ hm (oddMean_bound e f)]
  exact smooth_cap hε hr hh hh' (delta_measurable hm 2 h) hb hn 0

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

local notation "γ" => stdGaussian E

theorem slice_example {p : E × E} (hp : Good p) (a : S) {ε : ℝ} (hε : 0 < ε)
    {n : ℕ} (hn : 0 < n) :
    sliceDist (mix a ε (order n) 0 true) (mix a ε (order n) 0 false) p ≤
      capCost n * cap n ε ‖away p a‖ * ((160*π)*ε) := by
  apply transport_le
  intro f
  have H := mix_gap a ε (order n) 0 (f := fun x => f.val (slice p x))
    (f.val.continuous.measurable.comp (measurable_slice p)) (B := 1)
    (fun x => (test_bound f _).trans (slice_bound _ x))
  obtain ⟨e,he,h⟩ := layer_law hp a f
  simp_rw [h] at H
  rw [delta_smul, zero_mul] at H
  have H' := congrArg abs H
  rw [abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^order n)] at H'
  exact (le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))).trans
    (H'.le.trans (blurred_difference he f hε (by positivity)
      (mul_le_of_le_one_right hε.le (raw_bound hp a)) (norm_nonneg _) hn))

end TruthMines.SphericalSlicing.Sharp
