module

public import TruthMines.Results.AverageTrace.Pivot
public import TruthMines.Results.AverageTrace.Unit

/-!
# Phase information from product comparisons
-/

@[expose] public section

namespace TruthMines.Results.AverageTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real
open scoped ComplexConjugate

variable {a b c t u δ E B L : ℝ} {z v q w α β γ : ℂ}

def relative (z w : ℂ) := NormedSpace.normalize z * conj (NormedSpace.normalize w)

lemma rel_norm (hz : 0 < ‖z‖) (hw : 0 < ‖w‖) : ‖relative z w‖ = 1 := by
  rw [relative,norm_mul,Complex.norm_conj,NormedSpace.norm_normalize (norm_pos_iff.mp hz),NormedSpace.norm_normalize (norm_pos_iff.mp hw),one_mul]

lemma rel_mul (z w v q : ℂ) : relative (z*v) (w*q) = relative z w*relative v q := by
  simp only [relative,complex_normalize_mul,map_mul]
  ring

lemma rel_conj (z w : ℂ) : relative (conj z) (conj w) = conj (relative z w) := by
  simp only [relative,complex_normalize_conj,map_mul]

lemma rel_dist (hz : 0 < ‖z‖) (hw : 0 < ‖w‖) :
    ‖z‖*‖1-relative z w‖ = ‖z-(‖z‖:ℂ)*NormedSpace.normalize w‖ := by
  rw [relative,unit_dist (NormedSpace.norm_normalize (norm_pos_iff.mp hw)),norm_sub_rev (NormedSpace.normalize w),← norm_rmul _ hz.le,
    mul_sub,norm_mul_normalize]

lemma rel_companion (z : ℂ) (hw : 0 < ‖w‖) :
    ‖(‖z‖:ℂ)*NormedSpace.normalize w - w‖ = |‖z‖-‖w‖| := by
  have he : (‖z‖:ℂ)*NormedSpace.normalize w - w = ((‖z‖-‖w‖:ℝ):ℂ)*NormedSpace.normalize w := by
    rw [Complex.ofReal_sub,sub_mul,norm_mul_normalize]
  rw [he,norm_mul,NormedSpace.norm_normalize (norm_pos_iff.mp hw),mul_one,Complex.norm_real,Real.norm_eq_abs]

lemma gap_rel (hz : 0 < ‖z‖) (hw : 0 < ‖w‖) :
    ‖z-w‖ ≤ ‖z‖*‖1-relative z w‖ + |‖z‖-‖w‖| := by
  rw [rel_dist hz hw,← rel_companion _ hw]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

lemma rel_gap (hz : 0 < ‖z‖) (hw : 0 < ‖w‖) :
    ‖z‖*‖1-relative z w‖ ≤ 2*‖z-w‖ := by
  rw [rel_dist hz hw]
  refine (norm_sub_le_norm_sub_add_norm_sub _ w _).trans ?_
  rw [norm_sub_rev w ((‖z‖:ℂ)*NormedSpace.normalize w),rel_companion z hw,two_mul]
  exact add_le_add le_rfl (abs_norm_sub_norm_le z w)

lemma square_gap (h : ‖z*conj z-w*conj w‖ ≤ exp (-(200*L))) :
    |‖z‖-‖w‖| ≤ exp (-(100*L)) := by
  rw [Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at h
  apply le_of_sq_le_sq _ (exp_pos _).le
  rw [sq_abs,sq (exp _),← exp_add,show -(100*L) + -(100*L) = -(200*L) by ring]
  rcases le_total ‖z‖ ‖w‖ with hl | hl
  · nlinarith [(abs_le.mp h).1,norm_nonneg z]
  nlinarith [(abs_le.mp h).2,norm_nonneg w]

lemma amplitude (hL : 10 ≤ L) (h : exp (-L) ≤ ‖z-w‖)
    (hs : |‖z‖-‖w‖| ≤ exp (-(100*L))) : exp (-(2*L)) ≤ ‖z‖ ∧ exp (-(2*L)) ≤ ‖w‖ := by
  have ht := norm_sub_le z w
  have h₁ := times_exp (show (3:ℝ) ≤ -L - -(2*L) + 1 by linarith)
  have h₂ := exp_le_exp.mpr (show -(100*L) ≤ -(2*L) by linarith)
  constructor <;> linarith [(abs_le.mp hs).1,(abs_le.mp hs).2]

lemma small_phase (hL : 10 ≤ L) (hz : exp (-(8*L)) ≤ ‖z‖) (hw : 0 < ‖w‖)
    (h : ‖z-w‖ ≤ exp (-(200*L))) : ‖1-relative z w‖ ≤ exp (-(100*L)) := by
  have hp := (exp_pos _).trans_le hz
  apply le_of_mul_le_mul_left _ hp
  refine (rel_gap hp hw).trans ((mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hz (exp_pos _).le)
  rw [← exp_add]
  apply times_exp
  linarith

end

end TruthMines.Results.AverageTrace
