module

public import TruthMines.Core.Analysis.GeometricBand
public import TruthMines.Results.WeightedFourier.Profile

/-!
# Spatial losses summed against the weighted moment
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (band band_nn band_sum band_unit low size size_pos total total_pos)
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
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

namespace Profile

variable {d j : ℕ} {W : Profile} {p F y L : ℝ} {μ : Measure (Space d)}
  [IsProbabilityMeasure μ]

def charge (W : Profile) (p F y : ℝ) (x : Space d) :=
  F * W.cost p x * band (F * W.cost p x) y

def spatial (W : Profile) (μ : Measure (Space d)) (p F y : ℝ) := ∫ x, W.charge p F y x ∂μ

lemma charge_nn (W : Profile) (p : ℝ) (hF : 0 < F) (hy : 0 < y) (x : Space d) :
    0 ≤ W.charge p F y x :=
  mul_nonneg (mul_nonneg hF.le (W.cost_nn p x))
    (band_nn (mul_nonneg hF.le (W.cost_nn p x)) hy)

lemma spatial_nn (W : Profile) (μ : Measure (Space d)) (p : ℝ) (hF : 0 < F) (hy : 0 < y) :
    0 ≤ W.spatial μ p F y :=
  integral_nonneg (W.charge_nn p hF hy)

omit [IsProbabilityMeasure μ] in
lemma Fits.int (h : W.Fits p μ) (hF : 0 < F) (hy : 0 < y) :
    Integrable (W.charge p F y) μ := by
  refine (h.1.const_mul F).mono' ?_ (ae_of_all _ fun x => ?_)
  · have hc : Measurable (W.cost (d := d) p) := W.cost_meas p
    unfold charge band
    fun_prop
  rw [Real.norm_of_nonneg (W.charge_nn p hF hy x)]
  exact mul_le_of_le_one_right (mul_nonneg hF.le (W.cost_nn _ _)) (band_unit hy)

lemma Fits.outside (h : W.Fits p μ) (hp : 0 < p) (hF : 0 < F) (hy : 0 < y)
    (hj : y ≤ F * W.atLevel j * radius j ^ p) :
    y * μ.real (outer d (radius j)) ≤ W.spatial μ p F y := by
  rw [mul_comm,← smul_eq_mul,← integral_indicator_const _ (outer_measurable ..)]
  apply integral_mono ((integrable_const _).indicator (outer_measurable ..)) (h.int hF hy)
  intro x
  by_cases hx : x ∈ outer d (radius j)
  · rw [indicator_of_mem hx,charge]
    refine (low hy (hj.trans ?_)).ge
    rw [mul_assoc,mul_comm (W.atLevel j)]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (radius_pos' _).le hx hp.le) (W.level_pos j).le).trans
      (W.level_le hx)) hF.le
  rw [indicator_of_notMem hx]
  exact W.charge_nn p hF hy x

omit [IsProbabilityMeasure μ] in
lemma Fits.sum (h : W.Fits p μ) (hp : 0 < p) (hF : 0 < F) (hL : 0 < L) (N : ℕ) :
    (∑ i ∈ range (N+1), W.spatial μ p F (size L i ^ p)) ≤ F * total p := by
  have hi (i : ℕ) (_ : i ∈ range (N+1)) :=
    h.int hF (Real.rpow_pos_of_pos (size_pos hL i) p)
  unfold spatial
  rw [← integral_finsetSum _ hi]
  refine (integral_mono (integrable_finsetSum _ hi) ((h.1.const_mul F).mul_const (total p))
    (fun x => ?_)).trans ?_
  · simp only [charge,← Finset.mul_sum]
    have hn := mul_nonneg hF.le (W.cost_nn p x)
    exact mul_le_mul_of_nonneg_left (band_sum hp hn hL N) hn
  rw [integral_mul_const,integral_const_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hF.le h.2) (total_pos hp).le

end Profile

end TruthMines.WeightedFourier
