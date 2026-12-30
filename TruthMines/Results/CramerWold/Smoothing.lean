module

public import TruthMines.Results.CramerWold.Pairing
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution

/-!
# Compact smoothing and error bounds on the physical side
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CramerWold

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap

open scoped Convolution ContDiff

variable {d : ℕ} {R L : ℝ} {f : Space d → ℝ}

lemma supp (hs : vanishes f R) : HasCompactSupport f := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0:Space d) R) (fun x hx => ?_)
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt (fun he => hx (hs x he))

def pack (hs : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) : 𝓢(Space d,ℂ) :=
  (hs.comp_left (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hf)

@[simp] lemma pack_eq (hs : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) (x : Space d) :
    pack hs hf x = (f x:ℂ) := rfl

variable (b : ContDiffBump (0:Space d))

def kernel : 𝓢(Space d,ℂ) :=
  pack (b.hasCompactSupport_normed (μ := volume)) b.contDiff_normed

def smooth (f : Space d → ℝ) :=
  b.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f

lemma smooth_diff (hc : Continuous f) : ContDiff ℝ ∞ (smooth b f) :=
  b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed hc.locallyIntegrable

lemma smooth_compact (hs : HasCompactSupport f) : HasCompactSupport (smooth b f) :=
  b.hasCompactSupport_normed.convolution _ hs

lemma smooth_close (hc : Continuous f) (hL : 0 ≤ L)
    (hl : ∀ x y, |f x - f y| ≤ L * dist x y) (x : Space d) :
    |smooth b f x - f x| ≤ L * b.rOut := by
  rw [← Real.dist_eq]
  apply ContDiffBump.dist_normed_convolution_le hc.aestronglyMeasurable
  intro y hy
  rw [Real.dist_eq]
  exact (hl ..).trans (mul_le_mul_of_nonneg_left (mem_ball.mp hy).le hL)

lemma smooth_zero {x : Space d} (hz : ∀ y, dist y x ≤ b.rOut → f y = 0) :
    smooth b f x = 0 := by
  have hx := hz x (by simpa using b.rOut_pos.le)
  exact (ContDiffBump.normed_convolution_eq_right (φ := b) (μ := volume)
    (g := f) fun y hy => (hz y (mem_ball.mp hy).le).trans hx.symm).trans hx

lemma smooth_support (hs : vanishes f R) : vanishes (smooth b f) (R + b.rOut) := by
  intro x hx
  refine smooth_zero b fun y hy => hs y ?_
  have h := dist_triangle x y 0
  rw [dist_zero_right,dist_zero_right,dist_comm x y] at h
  linarith

lemma smooth_lip (hc : Continuous f) (hl : ∀ x y, |f x - f y| ≤ L * dist x y)
    (x y : Space d) : |smooth b f x - smooth b f y| ≤ L * dist x y := by
  have hi := (b.hasCompactSupport_normed (μ := volume)).convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) b.continuous_normed (hc.locallyIntegrable (μ := volume))
  rw [smooth,convolution_def,convolution_def,← integral_sub (hi x) (hi y),← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono
    ((hi x).sub (hi y)).norm (b.integrable_normed.mul_const (L * dist x y)) (fun z => ?_)).trans_eq ?_)
  · change ‖b.normed volume z * f (x-z) - b.normed volume z * f (y-z)‖ ≤ _
    rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (b.nonneg_normed ..)]
    refine mul_le_mul_of_nonneg_left ?_ (b.nonneg_normed ..)
    simpa using hl (x-z) (y-z)
  rw [integral_mul_const,b.integral_normed,one_mul]

lemma smooth_fourier (hs : HasCompactSupport f) (hf : ContDiff ℝ ∞ f) (ξ : Space d) :
    𝓕 (fun x => (smooth b f x:ℂ)) ξ = 𝓕 (kernel b) ξ * 𝓕 (pack hs hf) ξ := by
  have he : (fun x => (smooth b f x:ℂ)) =
      (fun z => kernel b z) ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] (fun z => pack hs hf z) := by
    funext x
    simp [smooth,convolution_def,← integral_complex_ofReal,kernel]
  rw [he,Real.fourier_mul_convolution_eq (kernel b).integrable (pack hs hf).integrable]
  simp only [SchwartzMap.fourier_coe]

end TruthMines.CramerWold
