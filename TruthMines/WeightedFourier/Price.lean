module

public import TruthMines.WeightedFourier.Spatial
public import TruthMines.WeightedFourier.Frequencies

/-!
# The total of the three contributions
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

open Finset

variable {d k : ℕ} {p m D F K L : ℝ} {μ ν : Measure (Space d)}
  {W : Profile}

def Profile.price (W : Profile) (μ ν : Measure (Space d)) (p m D F K : ℝ) (k : ℕ) (x : ℝ) :=
  2 * (F * band F (x^p)) +
    (K * ((2:ℝ)^m * W.spectrum p m D F k x) +
      2 * (W.spatial μ p F (x^p) + W.spatial ν p F (x^p)))

def estimate (p m K : ℝ) := 6 * total p + K * (2:ℝ)^m * total m

lemma estimate_pos (hp : 0 < p) (hm : 0 < m) (hK : 0 < K) : 0 < estimate p m K := by
  have := total_pos hp
  have := total_pos hm
  unfold estimate
  positivity

theorem Cut.price_sum (C : Cut W (m/p) D F k) (hp : 0 < p) (hm : 0 < m) (hK : 0 < K)
    (hD : 0 < D) (hμ : W.Fits p μ) (hν : W.Fits p ν) (hL : 0 < L) (N : ℕ) :
    (∑ i ∈ range (N+1), W.price μ ν p m D F K k (size L i)) ≤ estimate p m K * F := by
  have hf := C.pos
  simp only [Profile.price,sum_add_distrib,← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (band_sum hp hf.le hL N) hf.le) (by norm_num : (0:ℝ) ≤ 2))
    (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (C.spectrum_sum hm hD hL N) (by positivity)) hK.le)
      (mul_le_mul_of_nonneg_left (add_le_add (hμ.sum hp hf hL N)
        (hν.sum hp hf hL N)) (by norm_num : (0:ℝ) ≤ 2)))).trans_eq ?_
  unfold estimate
  ring

end TruthMines.WeightedFourier
