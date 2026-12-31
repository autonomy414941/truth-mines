module

public import TruthMines.Results.CriticalFourierDisk.Average

/-!
# Scaling the second moment of the smoothed test
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open TruthMines.SlicingSharpness hiding band level noise
open TruthMines.WeightedFourier
open Finset

variable {d : ℕ} {f : Test d} {r : ℝ}

lemma smoothed_square (hs : vanishes f 4) (hr : 0 < r) (hu : r ≤ 1) :
    (∫ x, once d (r/2) f x ^ 2) ≤ ∫ x, f x ^ 2 := by
  simp_rw [once_apply]
  refine average_square (R := 5) (by unfold Function.uncurry; fun_prop) ?_
    (fun z => (integral_sub_right_eq_self (fun x => f x ^ 2) ((r/2) • z.val)).le)
  intro z x h
  apply hs
  have he := norm_sub_norm_le x ((r/2) • z.val)
  rw [norm_smul,Real.norm_of_nonneg (by positivity)] at he
  linarith [mul_le_of_le_one_right (by positivity : 0 ≤ r/2) (disk_bound z)]

lemma view_square (hs : vanishes f 4) (hr : 0 < r) (hu : r ≤ 1) :
    (∫ x, view r f x ^ 2) ≤ (2/r)^d * ∫ x, f x ^ 2 := by
  rw [← view_eq]
  unfold zoom
  rw [Measure.integral_comp_smul volume (fun x => once d (r/2) f x ^ 2),
    smul_eq_mul,finrank_euclideanSpace_fin,abs_of_pos (by positivity),← inv_pow,inv_div]
  exact mul_le_mul_of_nonneg_left (smoothed_square hs hr hu) (by positivity)

lemma view_compact (hs : vanishes f 4) (hr : 0 < r) (hu : r ≤ 1) :
    HasCompactSupport (view r f) :=
  supp (view_support hr hu (fun x hx => hs x (by linarith)))

def spectralCost (d : ℕ) (h B : ℝ) :=
  (2:ℝ)^(h+loss d) * √(factor d h B)

lemma spectral_pos (d : ℕ) (h : ℝ) {B : ℝ} (hB : 0 < B) :
    0 < spectralCost d h B := by
  have := factor_pos d h hB
  unfold spectralCost
  positivity

lemma spectral_identity (d : ℕ) (h H D : ℝ) {B : ℝ} (hB : 0 < B) (hr : 0 < r) :
    ((2/r)^d * H^2) * (factor d h B * (D*(2/(1*r))^h)^2) =
      (spectralCost d h B * D * (H / r^(h+loss d)))^2 := by
  have he : ((2/r)^loss d)^2 = (2/r)^d := by
    rw [← Real.rpow_mul_natCast (by positivity),TruthMines.Core.Analysis.FourierTransport.loss]
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num),Real.rpow_natCast]
  rw [← he,one_mul,Real.div_rpow (by norm_num) hr.le,Real.div_rpow (by norm_num) hr.le,
    spectralCost,Real.rpow_add (by norm_num : (0:ℝ) < 2),Real.rpow_add hr]
  simp only [mul_pow,div_pow,Real.sq_sqrt (factor_pos d h hB).le]
  ring

end TruthMines.CriticalFourierDisk
