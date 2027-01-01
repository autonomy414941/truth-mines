module

public import TruthMines.Results.WeightedFourier.Spatial
public import TruthMines.Results.WeightedFourier.Frequencies

/-!
# The total of the three contributions
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (band band_sum size total total_pos)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical
open Finset

variable {d k : ℕ} {p m D F K L : ℝ} {μ ν : Measure (Space d)}
  {W : Profile}

/-- Combine an arbitrary Fourier estimate v with the small-scale and
spatial charges. -/
def Profile.rate (W : Profile) (μ ν : Measure (Space d)) (p F : ℝ) (v : ℝ → ℝ) (x : ℝ) :=
  2 * (F * band F (x^p)) +
    (v x + 2 * (W.spatial μ p F (x^p) + W.spatial ν p F (x^p)))

lemma Profile.rate_sum {v : ℝ → ℝ} {A : ℝ} (hp : 0 < p) (hF : 0 < F)
    (hμ : W.Fits p μ) (hν : W.Fits p ν) (hL : 0 < L) (N : ℕ)
    (hv : (∑ i ∈ range (N+1), v (size L i)) ≤ A * F) :
    (∑ i ∈ range (N+1), W.rate μ ν p F v (size L i)) ≤ (6 * total p + A) * F := by
  simp only [Profile.rate,sum_add_distrib,← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (band_sum hp hF.le hL N) hF.le) (by norm_num : (0:ℝ) ≤ 2))
    (add_le_add hv (mul_le_mul_of_nonneg_left (add_le_add (hμ.sum hp hF hL N)
      (hν.sum hp hF hL N)) (by norm_num : (0:ℝ) ≤ 2)))).trans_eq ?_
  ring

def Profile.price (W : Profile) (μ ν : Measure (Space d)) (p m D F K : ℝ) (k : ℕ) :=
  W.rate μ ν p F (fun x => K * ((2:ℝ)^m * W.spectrum p m D F k x))

def estimate (p m K : ℝ) := 6 * total p + K * (2:ℝ)^m * total m

lemma estimate_pos (hp : 0 < p) (hm : 0 < m) (hK : 0 < K) : 0 < estimate p m K := by
  have := total_pos hp
  have := total_pos hm
  unfold estimate
  positivity

theorem Cut.price_sum (C : Cut W (m/p) D F k) (hp : 0 < p) (hm : 0 < m) (hK : 0 < K)
    (hD : 0 < D) (hμ : W.Fits p μ) (hν : W.Fits p ν) (hL : 0 < L) (N : ℕ) :
    (∑ i ∈ range (N+1), W.price μ ν p m D F K k (size L i)) ≤ estimate p m K * F := by
  apply Profile.rate_sum hp C.pos hμ hν hL N
  simp only [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (C.spectrum_sum hm hD hL N) (by positivity)) hK.le).trans_eq (by ring)

end TruthMines.WeightedFourier
