module

public import TruthMines.Results.CramerWold.Smoothing

/-!
# Cancelling ball volumes in the localized comparison
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap

open scoped ContDiff

variable {d : ℕ} (b : ContDiffBump (0:Space d))

lemma kernel_estimate (hb : b.rOut ≤ 2*b.rIn) :
    (∫ x, ‖kernel b x‖^2) ≤ 2^d / (b.rOut^d * unitVolume (Space d)) := by
  let C := (2:ℝ)^d / (b.rOut^d * unitVolume (Space d))
  refine (integral_mono (square_int _) (b.integrable_normed.mul_const C)
    (fun z => ?_)).trans_eq (by rw [integral_mul_const,b.integral_normed,one_mul])
  simp only [kernel,pack_eq,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (b.nonneg_normed ..),
    sq]
  apply mul_le_mul_of_nonneg_left _ (b.nonneg_normed ..)
  have he := b.normed_le_div_measure_closedBall_rOut volume 2 hb z
  rw [Measure.addHaar_real_closedBall _ _ b.rOut_pos.le,finrank_euclideanSpace_fin] at he
  exact he

variable {b} {R u D : ℝ} {μ ν : Measure (Space d)} [IsProbabilityMeasure μ]
  [IsProbabilityMeasure ν] {g : Orth d}

private lemma cancel (d : ℕ) (D : ℝ) (hR : 0 < R) (hu : 0 < u) {v : ℝ} (hv : 0 < v) :
    d * (8^2 * ((2 * (9*R))^d * v)) * (2^d / ((u^2 * R)^d * v) * D^2) ≤
      (8 * (12/u)^d * D)^2 := by
  have hd : (d:ℝ) ≤ 4^d := by
    exact_mod_cast ((Nat.lt_two_pow_self (n := d)).le.trans (Nat.pow_le_pow_left (by decide : 2 ≤ 4) d))
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd (by positivity))
    (by positivity)).trans_eq ?_
  rw [mul_pow (8 * _),mul_pow (8:ℝ),← pow_mul (12/u),mul_comm d 2,pow_mul]
  rw [show (12/u)^2 = 4 * (2 * (9 * R)) * 2 / (u^2 * R) by field_simp; ring,
    div_pow,mul_pow,mul_pow]
  field_simp
  rw [← pow_mul (2:ℝ),Nat.mul_comm d 2,pow_mul]
  simp only [mul_pow]
  ring

lemma kernel_test (hs : Spectral μ ν D) (hR : 0 < R) (hu : 0 < u)
    (hb : b.rOut ≤ 2*b.rIn) (hr : b.rOut = u^2 * R)
    (hg : (∫ ξ, weight μ ν (kernel b) g ξ^2) ≤ (∫ x, ‖kernel b x‖^2) * D^2)
    {f : Space d → ℝ} (hf : ContDiff ℝ ∞ f)
    (hl : ∀ x y, |f x - f y| ≤ 8 * dist x y) (hv : vanishes f (9*R)) :
    |(∫ x, smooth b f (back g x) ∂μ) - (∫ x, smooth b f (back g x) ∂ν)| ≤ 8 * (12/u)^d * D := by
  have hi := supp hv
  let F := pack hi hf
  have hE := energy_estimate (R := 9*R) F (by norm_num : (0:ℝ) ≤ 8)
    (fun x y => by simpa [F,← Complex.ofReal_sub] using hl x y)
    (fun x hx => by simp [F,hv x hx]) (by positivity)
  have hK := kernel_estimate b hb
  rw [hr] at hK
  have hc := (smooth_diff b hf.continuous).continuous
  have hj : Continuous (fun x => (smooth b f x:ℂ)) := by fun_prop
  have ht := hj.integrable_of_hasCompactSupport (μ := volume)
    ((smooth_compact b hi).comp_left (g := Complex.ofReal) Complex.ofReal_zero)
  have h := pairing hs hg F hj ht (smooth_fourier b hi hf)
  rw [integral_complex_ofReal,integral_complex_ofReal,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] at h
  have hn := hs.nn
  apply le_of_sq_le_sq _ (by positivity)
  exact h.trans ((mul_le_mul hE (mul_le_mul_of_nonneg_right hK (sq_nonneg _))
    (mul_nonneg (integral_nonneg (fun _ => sq_nonneg _)) (sq_nonneg _))
    ((integral_nonneg (fun _ => sq_nonneg _)).trans hE)).trans
      (cancel d D hR hu (unitVolume_pos _)))

end TruthMines.CramerWold
