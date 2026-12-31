module

public import TruthMines.Results.SobolevTransport.Energy

/-!
# Concentrating a smoothed Fourier error near its own scale
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SobolevTransport

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open TruthMines.FourierCritical
open TruthMines.SlicingSharpness hiding band level
open TruthMines.WeightedFourier

variable {d : ℕ} {r x : ℝ} {μ ν : Measure (Space d)} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν]

lemma multiplier {k : ℝ} (hk : 1 ≤ k) (hr : 0 < r) :
    (1+r)^(-(k+1)) * r^k ≤ min (1/r) r := by
  have ht : 0 < 1+r := by positivity
  have hu : r / (1+r) ≤ 1 := (div_le_one ht).mpr (by linarith)
  have he : (r/(1+r))^k ≤ r/(1+r) := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (by positivity) hu hk
  rw [Real.rpow_neg ht.le,Real.rpow_add ht,Real.rpow_one,mul_comm,← div_eq_mul_inv,
    ← div_div,← Real.div_rpow hr.le ht.le]
  exact le_min ((div_le_div_of_nonneg_right (he.trans hu) ht.le).trans (one_div_le_one_div_of_le hr (by linarith)))
    ((div_le_self (by positivity) (by linarith : 1 ≤ 1+r)).trans
      (he.trans (div_le_self hr.le (by linarith))))

lemma band_scaled (hx : 0 < x) (hr : 0 < r) :
    band (2/(2/x * r)) x = min (1/r) r := by
  unfold band
  congr 1 <;> field_simp

lemma residual_scaled (μ ν : Measure (Space d)) (a : ℝ) (ξ : Space d) :
    residual (μ.map (a • ·)) (ν.map (a • ·)) ξ = residual μ ν (a • ξ) := by
  simp only [TruthMines.Core.Analysis.FourierTransport.residual,error,charFun_map_smul,smul_comm a (2*π)]

lemma scaled_decay (h : ℝ) (hk : 1 ≤ 2*h+(d:ℝ)) (hx : 0 < x) (ξ : Space d) :
    decay h ξ * residual μ ν ((2/x) • ξ)^2 ≤
      (2/x)^(2*h+(d:ℝ)) * portion μ ν h x ((2/x) • ξ) := by
  rcases (norm_nonneg ξ).eq_or_lt with he|hr
  · have hn := norm_eq_zero.mp he.symm
    rw [hn,smul_zero]
    have hz : residual μ ν 0 = 0 := by simp [TruthMines.Core.Analysis.FourierTransport.residual,error]
    rw [hz,zero_pow (by decide : 2 ≠ 0),mul_zero]
    exact mul_nonneg (by positivity) (portion_nn _ _ _ hx _)
  have ha : 0 < 2/x := by positivity
  rw [portion,density,norm_smul,Real.norm_of_nonneg ha.le,band_scaled hx hr,
    Real.mul_rpow ha.le hr.le]
  have hb := multiplier hk hr
  rw [show -(2*h+(d:ℝ)+1) = -(2*h+(d+1:ℝ)) by ring] at hb
  refine le_trans (b := (min (1/‖ξ‖) ‖ξ‖ / ‖ξ‖^(2*h+(d:ℝ))) *
      residual μ ν ((2/x) • ξ)^2)
    (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mpr hb) (sq_nonneg _)) ?_
  exact le_of_eq (by field_simp)

end TruthMines.SobolevTransport
