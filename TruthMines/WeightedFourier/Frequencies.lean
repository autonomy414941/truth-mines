module

public import TruthMines.WeightedFourier.Windows

/-!
# A summable majorant for the Fourier contribution of all windows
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

variable {p m D F x L : ℝ} {k i : ℕ} {W : Profile}

def Profile.spectrum (W : Profile) (p m D F : ℝ) (k : ℕ) (x : ℝ) :=
  D / F^(m/p) * ∑ i ∈ range k, W.atLevel i ^ (-(m/p)) *
    band (W.edge p F i ^ (m/p)) (x^m)

lemma Profile.spectrum_nn (W : Profile) (p m : ℝ) (k : ℕ) (hD : 0 < D) (hF : 0 < F)
    (hx : 0 < x) : 0 ≤ W.spectrum p m D F k x := by
  refine mul_nonneg (by positivity) (sum_nonneg fun i _ => mul_nonneg
    (Real.rpow_nonneg (W.level_pos i).le _) (band_nn ?_ (by positivity)))
  exact Real.rpow_nonneg (W.edge_pos p hF i).le _

lemma Profile.spectrum_le (hp : 0 < p) (hm : 0 < m) (hD : 0 < D) (hF : 0 < F)
    (hx : 0 < x) (hi : i < k) (he : W.edge p F i ≤ x^p) :
    D * (radius (i+1) / x)^m ≤ (2:ℝ)^m * W.spectrum p m D F k x := by
  have hw := W.level_pos i
  have hr := radius_pos' i
  have ha := W.edge_pos p hF i
  let f (j : ℕ) := W.atLevel j ^ (-(m/p)) * band (W.edge p F j ^ (m/p)) (x^m)
  have hn (j : ℕ) (_ : j ∈ range k) : 0 ≤ f j :=
    mul_nonneg (Real.rpow_nonneg (W.level_pos j).le _)
      (band_nn (Real.rpow_nonneg (W.edge_pos p hF j).le _) (by positivity))
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (single_le_sum hn (mem_range.mpr hi))
      (by positivity : 0 ≤ D / F^(m/p))) (by positivity : 0 ≤ (2:ℝ)^m))
  have hb : W.edge p F i ^ (m/p) ≤ x^m :=
    (Real.rpow_le_rpow ha.le he (by positivity : 0 ≤ m/p)).trans_eq (dimension_pow hp hx m)
  unfold f
  rw [show radius (i+1) = 2 * radius i from pow_succ' _ _,Real.div_rpow (by positivity) hx.le,
    Real.mul_rpow (by norm_num) hr.le,high (by positivity) hb,edge,
    Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow hF.le hw.le,
    dimension_pow hp hr,Real.rpow_neg hw.le]
  field_simp

lemma Cut.spectrum_sum (C : Cut W (m/p) D F k) (hm : 0 < m) (hD : 0 < D) (hL : 0 < L)
    (N : ℕ) :
    (∑ i ∈ range (N+1), W.spectrum p m D F k (size L i)) ≤ F * total m := by
  have hf := C.pos
  simp only [Profile.spectrum,← Finset.mul_sum]
  rw [sum_comm]
  have hs : (∑ j ∈ range k, ∑ i ∈ range (N+1), W.atLevel j ^ (-(m/p)) *
      band (W.edge p F j ^ (m/p)) (size L i ^ m)) ≤ W.partialSum (m/p) k * total m := by
    rw [Profile.partialSum,Finset.sum_mul]
    refine sum_le_sum fun j _ => ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left
      (band_sum hm (Real.rpow_nonneg (W.edge_pos p hf j).le _) hL N)
      (Real.rpow_nonneg (W.level_pos _).le _)
  refine (mul_le_mul_of_nonneg_left hs (by positivity)).trans ?_
  rw [← mul_assoc,div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_right _ (total_pos hm).le
  rw [div_le_iff₀ (by positivity)]
  simpa only [Real.rpow_add hf,Real.rpow_one] using C.budget

end TruthMines.WeightedFourier
