module

public import TruthMines.Results.WeightedFourier.Estimate
public import TruthMines.Results.WeightedFourier.Price

/-!
# Controlling all the smoothed tests with one schedule
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (band_nn low scale_pos size size_le size_pos)
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open TruthMines.FourierCritical

variable {d k : ℕ} [NeZero d] {p D F B K : ℝ} {μ ν : Measure (Space d)}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {W : Profile}

lemma half_pos (d : ℕ) [NeZero d] : 0 < loss d := by
  have := NeZero.pos d
  unfold TruthMines.Core.Analysis.FourierTransport.loss
  positivity

def schedule (W : Profile) (μ ν : Measure (Space d)) (p D F K : ℝ) (k i : ℕ) :=
  W.price μ ν p (loss d) D F K k (size (radius k) i) / size (radius k) i ^ p

def allowance (W : Profile) (μ ν : Measure (Space d)) (p F : ℝ) (k : ℕ) (v : ℝ → ℝ)
    (i : ℕ) :=
  W.rate μ ν p F v (size (radius k) i) / size (radius k) i ^ p

/-- A bound for the part of the smoothed test inside a chosen window.
The second term allows for the error outside that window. -/
def Controls (W : Profile) (μ ν : Measure (Space d)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (p F : ℝ) (k : ℕ) (v : ℝ → ℝ) : Prop :=
  ∀ {r : ℝ} {j : ℕ}, 0 < r → j < k → W.edge p F j ≤ (radius k * r)^p →
    radius k * r ≤ radius (j+1) → ∀ {H : ℝ} {f : Test d}, 0 < H → (∀ x, |f x| ≤ H) →
      (radius k*r)^p * |delta (trunc μ (radius k)) (trunc ν (radius k))
        ((averaging d).smooth r f)| ≤
        (v (radius k*r) + 2 * ((radius k*r)^p * μ.real (outer d (radius (j+1))) +
          (radius k*r)^p * ν.real (outer d (radius (j+1))))) * H

theorem Stop.scales (C : Stop W F k) (hp : 0 < p) (hμ : W.Fits p μ)
    (hν : W.Fits p ν) {v : ℝ → ℝ} (hv : ∀ x, 0 < x → 0 ≤ v x) (h : Controls W μ ν p F k v) :
    ScaleBounds (averaging d) (trunc μ (radius k)) (trunc ν (radius k))
      (allowance W μ ν p F k v) := by
  intro i H f hH hf _
  let x := size (radius k) i
  have hr := radius_pos' k
  have hx : 0 < x := size_pos hr i
  have hy : 0 < x^p := by positivity
  have hs := scale_pos (i+1)
  rw [allowance,div_mul_eq_mul_div,le_div_iff₀' hy,Profile.rate]
  by_cases hh : x^p ≤ F
  · have hb := hv x hx
    have hu := W.spatial_nn μ p C.pos hy
    have hv := W.spatial_nn ν p C.pos hy
    rw [low hy hh]
    refine (mul_le_mul_of_nonneg_left (inexpensive _ _ hs hf) hy.le).trans ?_
    rw [← mul_assoc,mul_comm (x^p) 2]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hH.le
  obtain ⟨j,hj,hlo,hhi,hle⟩ := C.window hp hx (size_le hr _) (lt_of_not_ge hh)
  have he := h hs hj hlo hle hH hf
  have hu := hμ.outside hp C.pos hy hhi
  have hv := hν.outside hp C.pos hy hhi
  refine he.trans (mul_le_mul_of_nonneg_right ?_ hH.le)
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add hu hv) (by norm_num : (0:ℝ) ≤ 2))).trans
      (le_add_of_nonneg_left (mul_nonneg (by norm_num) (mul_nonneg C.pos.le (band_nn C.pos.le hy))))

theorem Cut.scales (C : Cut W (loss d / p) D F k) (hp : 0 < p) (hD : 0 < D)
    (hμ : W.Fits p μ) (hν : W.Fits p ν) (h : Angular μ ν p D) (hB : 0 < B)
    (hK : ∀ ξ, ‖𝓕 (kernel (bell d)) ξ‖^2 ≤ B * decay p ξ) :
    ScaleBounds (averaging d) (trunc μ (radius k)) (trunc ν (radius k))
      (schedule W μ ν p D F (cost d p B) k) := by
  have hk := cost_pos d p hB
  refine C.toStop.scales hp hμ hν
    (v := fun x => cost d p B * ((2:ℝ)^loss d * W.spectrum p (loss d) D F k x)) ?_ ?_
  · intro x hx
    exact mul_nonneg hk.le (mul_nonneg (by positivity) (W.spectrum_nn _ _ _ hD C.pos hx))
  intro r j hr hj hlo hle H f hH hf
  have hs := radius_pos' k
  have he := weighted_window hp h hB hK hs hr hle (radius_mono hj) hH hf
  have ho := Profile.spectrum_le hp (half_pos d) hD C.pos (mul_pos hs hr) hj hlo
  exact he.trans (mul_le_mul_of_nonneg_right
    (add_le_add (mul_le_mul_of_nonneg_left ho hk.le) le_rfl) hH.le)

end TruthMines.WeightedFourier
