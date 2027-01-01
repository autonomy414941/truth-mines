module

public import TruthMines.Results.Zolotarev.Smoothing

/-!
# The localized comparison at positive smoothing radii
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.Zolotarev

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.MomentSlicing hiding loss
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open scoped ContDiff

variable {d p : ℕ} {D L r R : ℝ} {μ ν : Measure (Space d)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Space d → ℝ} {g : Orth d}

private lemma compute (p d : ℕ) (D L : ℝ) (hr : 0 < r) (hR : 0 < R)
    {V : ℝ} (hv : 0 < V) :
    (2^p * (L * r^p))^2 * ((8*(R/r))^d * V) * (2^d / V * (D/r^p)^2) =
      (2^p * L * D * (16 * R / r) ^ loss d)^2 := by
  have he : ((16 * R / r) ^ loss d)^2 = (16 * R / r)^d := by
    rw [← Real.rpow_mul_natCast (by positivity),loss,Nat.cast_ofNat,
      div_mul_cancel₀ _ (by norm_num),Real.rpow_natCast]
  rw [mul_pow (2^p*L*D),he,show (16:ℝ) * R / r = (8*(R/r))*2 by ring,mul_pow (8*(R/r))]
  field_simp

theorem Good.comparison (h : Good μ ν p D r g) (hD : 0 ≤ D) (hr : 0 < r)
    (hR : 0 < R) (hf : Smooth f p L) (hs : vanishes f R) :
    |gap μ ν (average g r f)| ≤ 2^p * L * D * (16 * R / r) ^ loss d := by
  let b := bell d
  let u := rescale g r f
  have hu := hf.rescale g hr
  have hv := rescale_support hs g hr
  let F := pack (supp hv) hu.regular
  obtain ⟨he,hE⟩ := power_estimate hu (div_pos hR hr) hv
  have hk : (∫ x, ‖kernel b x‖^2) ≤ 2^d / unitVolume (Space d) := by
    simpa [b,bell] using kernel_estimate b (by norm_num [b,bell])
  have hc : Continuous (smooth b u) := (smooth_diff b hu.regular.continuous).continuous
  have hj : Continuous (fun x => (smooth b u x : ℂ)) := by fun_prop
  have ht := hj.integrable_of_hasCompactSupport (μ := volume)
    ((smooth_compact b (supp hv)).comp_left (g := Complex.ofReal) Complex.ofReal_zero)
  have he' := product_bound F hj ht (smooth_fourier b (supp hv) hu.regular)
    (powerEnergy_nn F p) (channel_nn (scaled μ r) (scaled ν r) p g)
    he h.1 (fun ξ => channel_eq _ _ _ _ ξ F)
  rw [integral_complex_ofReal,integral_complex_ofReal,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at he'
  have hn := hf.nonneg
  rw [gap,average_integral μ g hr hf.regular.continuous,average_integral ν g hr hf.regular.continuous]
  apply le_of_sq_le_sq _ (by positivity)
  exact he'.trans ((mul_le_mul hE (h.2.trans (mul_le_mul_of_nonneg_right hk (sq_nonneg _)))
    (integral_nonneg (fun _ => sq_nonneg _))
    ((integral_nonneg (fun _ => sq_nonneg _)).trans hE)).trans_eq
      (compute p d D L hr hR (unitVolume_pos _)))

end TruthMines.Zolotarev
