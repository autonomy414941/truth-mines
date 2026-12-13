module

public import TruthMines.WeightedFourier.Estimate
public import TruthMines.WeightedFourier.Price

/-!
# Controlling all the smoothed tests with one schedule
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical TruthMines.SlicingSharpness

variable {d k : ℕ} [NeZero d] {p D F B K : ℝ} {μ ν : Measure (Space d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {W : Profile}

lemma half_pos (d : ℕ) [NeZero d] : 0 < loss d := by
  have := NeZero.pos d
  unfold FourierTransport.loss
  positivity

def schedule (W : Profile) (μ ν : Measure (Space d)) (p D F K : ℝ) (k i : ℕ) :=
  W.price μ ν p (loss d) D F K k (size (radius k) i) / size (radius k) i ^ p

theorem Cut.scales (C : Cut W (loss d / p) D F k) (hp : 0 < p) (hD : 0 < D)
    (hμ : W.Fits p μ) (hν : W.Fits p ν) (h : Angular μ ν p D) (hB : 0 < B)
    (hK : ∀ ξ, ‖𝓕 (kernel (bell d)) ξ‖^2 ≤ B * decay p ξ) :
    ScaleBounds (averaging d) (trunc μ (radius k)) (trunc ν (radius k))
      (schedule W μ ν p D F (cost d p B) k) := by
  intro i H f hH hf _
  let x := size (radius k) i
  have hk := cost_pos d p hB
  have hr := radius_pos' k
  have hx : 0 < x := size_pos hr i
  have hy : 0 < x^p := by positivity
  have hs := scale_pos (i+1)
  rw [schedule,div_mul_eq_mul_div,le_div_iff₀' hy,Profile.price]
  by_cases hh : x^p ≤ F
  · have hb := W.spectrum_nn p (loss d) k hD C.pos hx
    have hu := W.spatial_nn μ p C.pos hy
    have hv := W.spatial_nn ν p C.pos hy
    rw [low hy hh]
    refine (mul_le_mul_of_nonneg_left (inexpensive _ _ hs hf) hy.le).trans ?_
    rw [← mul_assoc,mul_comm (x^p) 2]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hH.le
  obtain ⟨j,hj,hlo,hhi,hle⟩ := C.window hp hx (size_le hr _) (lt_of_not_ge hh)
  have he := weighted_window hp h hB hK hr hs hle (radius_mono hj) hH hf
  have ho := Profile.spectrum_le hp (half_pos d) hD C.pos hx hj hlo
  have hu := hμ.outside hp C.pos hy hhi
  have hv := hν.outside hp C.pos hy hhi
  refine he.trans (mul_le_mul_of_nonneg_right ?_ hH.le)
  exact (add_le_add (mul_le_mul_of_nonneg_left ho hk.le) (mul_le_mul_of_nonneg_left
    (add_le_add hu hv) (by norm_num : (0:ℝ) ≤ 2))).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (mul_nonneg C.pos.le (band_nn C.pos.le hy))))

end TruthMines.WeightedFourier
