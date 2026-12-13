module

public import TruthMines.FourierTail.Admissible

/-!
# Allocate a ball of sufficient volume for each tail
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.FourierTail

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset

variable {a b : ℝ} {M : Budget a b} {d : ℕ} [NeZero d] {t g : ℕ → ℝ}

def side (M : Budget a b) (d : ℕ) (t g : ℕ → ℝ) (i : ℕ) :=
  max (t i) ((M.weight d (t i) * g i) ^ (loss d)⁻¹)

omit [NeZero d] in
lemma side_pos (M : Budget a b) (d : ℕ) (g : ℕ → ℝ) (T : Grid t) (i : ℕ) :
    0 < side M d t g i := (T.pos i).trans_le (le_max_left ..)

lemma loss_pos (d : ℕ) [NeZero d] : 0 < loss d := by
  have := NeZero.pos d
  unfold FourierTransport.loss
  positivity

namespace Admissible

variable (A : Admissible M d t g) (T : Grid t)
include A T

omit [NeZero d] in
lemma charged (i : ℕ) : 0 ≤ M.weight d (t i) * g i :=
  mul_nonneg (M.weight_pos _ (T.pos i)).le (A.nn i)

lemma side_cap (i : ℕ) : side M d t g i ≤ 1 := by
  have hi : (M.weight d (t i) * g i)^2 ≤ 1 :=
    (single_le_sum (f := fun j => (M.weight d (t j) * g j)^2)
      (fun j _ => sq_nonneg _) (mem_range.mpr (Nat.lt_succ_self i))).trans (A.square i)
  exact max_le (T.unit i) (Real.rpow_le_one (A.charged T i) (by nlinarith)
    (inv_nonneg.mpr (loss_pos d).le))

lemma side_pow (i : ℕ) :
    ((M.weight d (t i) * g i) ^ (loss d)⁻¹) ^ loss d = M.weight d (t i) * g i :=
  Real.rpow_inv_rpow (A.charged T i) (loss_pos d).ne'

lemma volume_cap (N : ℕ) : ∑ i ∈ range (N+1), side M d t g i ^ d ≤ 3 := by
  have he (i : ℕ) : side M d t g i ^ d ≤ t i + (M.weight d (t i) * g i)^2 := by
    have hu := T.pos i
    rw [side]
    rcases max_choice (t i) ((M.weight d (t i) * g i) ^ (loss d)⁻¹) with hh|hh
    · rw [hh]
      exact (pow_le_of_le_one hu.le (T.unit i) (NeZero.ne d)).trans (le_add_of_nonneg_right
        (sq_nonneg _))
    rw [hh]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left hu.le)
    conv_rhs => lhs; rw [← A.side_pow T i]
    rw [← Real.rpow_mul_natCast (Real.rpow_nonneg (A.charged T i) _),FourierTransport.loss]
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num),Real.rpow_natCast]
  refine (sum_le_sum (fun i _ => he i)).trans ?_
  rw [sum_add_distrib]
  linarith [A.square N,T.sum_le (N+1)]

lemma amplitude (i : ℕ) :
    increment g i * (t i / side M d t g i)^loss d ≤ M.value (t i)⁻¹ := by
  have hl := side_pos M d g T i
  have hs : M.weight d (t i) * g i ≤ side M d t g i ^ loss d := by
    exact (A.side_pow T i).symm.le.trans
      (Real.rpow_le_rpow (Real.rpow_nonneg (A.charged T i) _) (le_max_right ..) (loss_pos d).le)
  have he := (mul_le_mul_of_nonneg_left (A.le i) (M.weight_pos d (T.pos i)).le).trans hs
  have hm := M.pos (inv_pos.mpr (T.pos i))
  rw [Budget.weight,div_mul_eq_mul_div,div_le_iff₀ hm] at he
  rw [Real.div_rpow (T.pos i).le hl.le,← mul_div_assoc,div_le_iff₀ (by positivity)]
  exact (mul_comm ..).le.trans (he.trans_eq (mul_comm ..))

end Admissible

end TruthMines.FourierTail
