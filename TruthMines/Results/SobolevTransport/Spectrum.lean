module

public import TruthMines.Results.SobolevTransport.Stopping

/-!
# Separating the two quadratic contributions
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (band band_nn band_unit)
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

variable {d k j : ℕ} {p a b m u D F x t : ℝ} {W : WeightedFourier.Profile}

lemma reweight (hp : 0 < p) (ha : 0 < a) (hm : m = a+b)
    (hF : 0 < F) (hx : 0 < x) (he : W.edge p F j ≤ x^p) :
    x^b * (radius (j+1) / x)^m = (2:ℝ)^m *
      ((weight W b (a/p) j / F^(a/p)) * band (W.edge p F j ^ (a/p)) (x^a)) := by
  have hr := radius_pos' j
  rw [show radius (j+1) = 2 * radius j from pow_succ' _ _, mul_div_assoc,
    Real.mul_rpow (by norm_num) (by positivity),hm,Real.rpow_add (div_pos hr hx),
    WeightedFourier.Profile.ratio hp ha hF hx he,Real.div_rpow hr.le hx.le,weight]
  field_simp

lemma split_product (e z : ℝ) (u : ℝ) (hD : 0 < D) (hF : 0 < F) (ht : t ∈ Icc (0:ℝ) 1) :
    e * (z / F^u * t) ≤ F * (e/D)^2 + (D/F^u)^2 / F * (z^2 * t) := by
  let A := F*(e/D)
  let B := D/F^u * (z*t)
  have he : A*B ≤ A^2+B^2 := by nlinarith [sq_nonneg (A-B)]
  have hs : t^2 ≤ t := by simpa [sq] using mul_le_of_le_one_right ht.1 ht.2
  apply (mul_le_mul_iff_right₀ hF).mp
  calc
    _ = A * B := by unfold A B; field_simp
    _ ≤ A^2 + B^2 := he
    _ ≤ A^2 + (D/F^u)^2 * z^2 * t := by
      unfold B
      rw [mul_pow (D/F^u),mul_pow z,← mul_assoc]
      gcongr
    _ = _ := by unfold A; field_simp

def charge (W : WeightedFourier.Profile) (μ ν : Measure (Space d)) (h p b a D F K : ℝ)
    (k : ℕ) (x : ℝ) :=
  K * (F * (level μ ν h x / D)^2 + (D/F^(a/p))^2 / F *
    W.accumulate p a F k (fun j => weight W b (a/p) j ^ 2) x)

variable {h B K : ℝ} {μ ν : Measure (Space d)}

lemma charge_nn (W : WeightedFourier.Profile) (μ ν : Measure (Space d)) (h p b a D : ℝ)
    (k : ℕ) (hF : 0 < F) (hK : 0 < K) (hx : 0 < x) :
    0 ≤ charge W μ ν h p b a D F K k x := by
  have := W.accumulate_nn p a k (z := fun j => weight W b (a/p) j ^ 2)
    (fun _ => sq_nonneg _) hF hx
  unfold charge
  positivity

lemma charge_le (μ ν : Measure (Space d)) (h : ℝ)
    (hp : 0 < p) (ha : 0 < a) (hm : loss d = a+b)
    (hF : 0 < F) (hD : 0 < D) (hK : 0 < K)
    (hx : 0 < x) (hj : j < k) (he : W.edge p F j ≤ x^p) :
    x^b * (K * (level μ ν h x * (radius (j+1) / x)^loss d)) ≤
      charge W μ ν h p b a D F (K * (2:ℝ)^loss d) k x := by
  let t := band (W.edge p F j ^ (a/p)) (x^a)
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨band_nn (Real.rpow_nonneg (W.edge_pos p hF _).le _) (by positivity),
      band_unit (by positivity)⟩
  have hc := split_product (level μ ν h x) (weight W b (a/p) j) (a/p) hD hF ht
  have hv := WeightedFourier.Profile.accumulate_le (W := W) (p := p) (m := a)
    (z := fun i => weight W b (a/p) i ^ 2) (fun _ => sq_nonneg _) hF hx hj
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (hc.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hv (by positivity))))
    (by positivity : 0 ≤ K * (2:ℝ)^loss d))
  unfold t
  rw [mul_left_comm, mul_left_comm (x^b),reweight hp ha hm hF hx he]
  ring

end TruthMines.SobolevTransport
