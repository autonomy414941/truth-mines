module

public import TruthMines.Results.SlicingSharpness.Shift
public import TruthMines.Core.Analysis.RadialDecay

/-!
# The angular profile of the projected distances
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.SlicingSharpness

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace

open TruthMines.Core.Analysis.RadialDecay

variable {d : ℕ} [NeZero d] (V : Submodule ℝ (Space d)) (g : Orth d)
  (p : Probe d) {R h : ℝ}

lemma contrast_near (R : ℝ) (hh : 0 < h) (k : ℕ) (x : Space d) :
    |contrast V p g R h k x| ≤ h := by
  induction k generalizing x with
  | zero => exact (contrast_zero ..).trans_eq (abs_of_pos hh)
  | succ k ih =>
    have H (y : Space d) : |∫ z, contrast V p g R h k (y + lateral R z) ∂noise d| ≤ h := by
      simpa only [Real.norm_eq_abs,probReal_univ,mul_one,one_mul] using
        norm_integral_le_of_norm_le_const (C := h) (μ := noise d)
          (f := fun z => contrast V p g R h k (y + lateral R z))
          (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact ih _)
    rw [contrast_succ,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (div_le_div_of_nonneg_right ((abs_sub ..).trans
      (add_le_add (H x) (H (x+axis d h)))) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

lemma contrast_far (hR : 0 < R) (hh : 0 < h) (hr : 0 < tilt V g) (k : ℕ) (x : Space d) :
    |contrast V p g R h k x| ≤ ((d+1:ℝ)*(h/R/tilt V g))^k*h := by
  induction k generalizing x with
  | zero => simpa [abs_of_pos hh] using contrast_zero V p g R h x
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    exact contrast_shift V g p hR hh hr k ih x

def directionalCost (d m : ℕ) := (2*((d:ℝ)+1)^2)^m

lemma directionalCost_pos (d m : ℕ) : 0 < directionalCost d m := by
  unfold directionalCost
  positivity

lemma contrast_cap (hR : 0 < R) (hh : 0 < h) (m : ℕ) (x : Space d) :
    |contrast V p g R h (2*m) x| ≤ directionalCost d m * cap m (h/R) (tilt V g) * h := by
  have he := div_pos hh hR
  have ht := tilt_nn V g
  rw [directionalCost,TruthMines.Core.Analysis.RadialDecay.cap,← div_eq_mul_inv,← div_pow]
  rcases le_total (tilt V g) (h/R) with hl | hl
  · refine (contrast_near V g p R hh ..).trans (le_mul_of_one_le_left hh.le (one_le_pow₀ ?_))
    rw [le_div_iff₀ (by positivity)]
    have hu := pow_le_pow_left₀ (div_nonneg ht he.le) ((div_le_one he).mpr hl) 2
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hr := he.trans_le hl
  refine (contrast_far V g p hR hh hr ..).trans (mul_le_mul_of_nonneg_right ?_ hh.le)
  rw [pow_mul]
  apply pow_le_pow_left₀ (sq_nonneg _)
  rw [le_div_iff₀ (by positivity),mul_pow,mul_assoc]
  have hu := pow_le_pow_left₀ (div_nonneg he.le hr.le) ((div_le_one hr).mpr hl) 2
  rw [mul_add,mul_one,← mul_pow,div_mul_div_cancel₀ hr.ne',div_self he.ne',one_pow]
  nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg ((d:ℝ)+1))]

lemma band_direction (hR : 0 < R) (hh : 0 < h) (m : ℕ) :
    direction (band d R h (2*m) true) (band d R h (2*m) false) V g ≤
      directionalCost d m * cap m (h/R) (tilt V g) * h := by
  refine ciSup_le fun p => ?_
  simpa only [contrast,readout,add_zero,mean] using
    (le_abs_self _).trans (contrast_cap V g p hR hh m 0)

end TruthMines.SlicingSharpness
