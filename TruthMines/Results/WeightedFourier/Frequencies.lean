module

public import TruthMines.Results.WeightedFourier.Windows

/-!
# A summable majorant for the Fourier contribution of all windows
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (band band_nn band_sum high size total total_pos)
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.WeightedFourier

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.FourierCritical
open Finset

variable {p m D F x L : ℝ} {k i : ℕ} {W : Profile}

def Profile.accumulate (W : Profile) (p m F : ℝ) (k : ℕ) (z : ℕ → ℝ) (x : ℝ) :=
  ∑ i ∈ range k, z i * band (W.edge p F i ^ (m/p)) (x^m)

lemma Profile.accumulate_nn (W : Profile) (p m : ℝ) (k : ℕ) {z : ℕ → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hF : 0 < F) (hx : 0 < x) :
    0 ≤ W.accumulate p m F k z x :=
  sum_nonneg fun i _ => mul_nonneg (hz i)
    (band_nn (Real.rpow_nonneg (W.edge_pos p hF i).le _) (by positivity))

lemma Profile.accumulate_le {z : ℕ → ℝ} (hz : ∀ i, 0 ≤ z i) (hF : 0 < F) (hx : 0 < x)
    (hi : i < k) : z i * band (W.edge p F i ^ (m/p)) (x^m) ≤ W.accumulate p m F k z x :=
  single_le_sum (f := fun j => z j * band (W.edge p F j ^ (m/p)) (x^m))
    (fun j _ => mul_nonneg (hz j) (band_nn
      (Real.rpow_nonneg (W.edge_pos p hF j).le _) (by positivity))) (mem_range.mpr hi)

lemma Profile.accumulate_sum (W : Profile) (p : ℝ) (k : ℕ) {z : ℕ → ℝ}
    (hz : ∀ i, 0 ≤ z i) (hF : 0 < F) (hm : 0 < m) (hL : 0 < L) (N : ℕ) :
    (∑ i ∈ range (N+1), W.accumulate p m F k z (size L i)) ≤
      (∑ j ∈ range k, z j) * total m := by
  unfold accumulate
  rw [sum_comm,Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (band_sum hm (Real.rpow_nonneg (W.edge_pos p hF j).le _) hL N) (hz _)

lemma Profile.ratio (hp : 0 < p) (hm : 0 < m) (hF : 0 < F)
    (hx : 0 < x) (he : W.edge p F i ≤ x^p) :
    (radius i / x)^m = (W.atLevel i ^ (-(m/p)) / F^(m/p)) *
      band (W.edge p F i ^ (m/p)) (x^m) := by
  have hw := W.level_pos i
  have hr := radius_pos' i
  have ha := W.edge_pos p hF i
  have hb : W.edge p F i ^ (m/p) ≤ x^m :=
    (Real.rpow_le_rpow ha.le he (by positivity : 0 ≤ m/p)).trans_eq (dimension_pow hp hx m)
  rw [Real.div_rpow hr.le hx.le,high (by positivity) hb,edge,
    Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow hF.le hw.le,
    dimension_pow hp hr,Real.rpow_neg hw.le]
  field_simp

def Profile.spectrum (W : Profile) (p m D F : ℝ) (k : ℕ) (x : ℝ) :=
  D / F^(m/p) * W.accumulate p m F k (fun i => W.atLevel i ^ (-(m/p))) x

lemma Profile.spectrum_nn (W : Profile) (p m : ℝ) (k : ℕ) (hD : 0 < D) (hF : 0 < F)
    (hx : 0 < x) : 0 ≤ W.spectrum p m D F k x :=
  mul_nonneg (by positivity) (W.accumulate_nn _ _ _
    (fun i => Real.rpow_nonneg (W.level_pos i).le _) hF hx)

lemma Profile.spectrum_le (hp : 0 < p) (hm : 0 < m) (hD : 0 < D) (hF : 0 < F)
    (hx : 0 < x) (hi : i < k) (he : W.edge p F i ≤ x^p) :
    D * (radius (i+1) / x)^m ≤ (2:ℝ)^m * W.spectrum p m D F k x := by
  have hr := radius_pos' i
  have ha := Profile.accumulate_le (W := W) (p := p) (m := m)
    (z := fun j => W.atLevel j ^ (-(m/p)))
    (fun j => Real.rpow_nonneg (W.level_pos _).le _) hF hx hi
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ D / F^(m/p))) (by positivity : 0 ≤ (2:ℝ)^m))
  rw [show radius (i+1) = 2 * radius i from pow_succ' _ _,mul_div_assoc,
    Real.mul_rpow (by norm_num) (by positivity),Profile.ratio hp hm hF hx he]
  ring

lemma Cut.spectrum_sum (C : Cut W (m/p) D F k) (hm : 0 < m) (hD : 0 < D) (hL : 0 < L)
    (N : ℕ) :
    (∑ i ∈ range (N+1), W.spectrum p m D F k (size L i)) ≤ F * total m := by
  have hf := C.pos
  simp only [Profile.spectrum,← Finset.mul_sum]
  have hs := W.accumulate_sum p k (z := fun j => W.atLevel j ^ (-(m/p)))
    (fun j => Real.rpow_nonneg (W.level_pos _).le _) hf hm hL N
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  rw [← mul_assoc,div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_right _ (total_pos hm).le
  rw [div_le_iff₀ (by positivity)]
  simpa only [Profile.partialSum,Real.rpow_add hf,Real.rpow_one] using C.budget

end TruthMines.WeightedFourier
