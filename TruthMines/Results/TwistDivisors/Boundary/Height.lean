module

public import TruthMines.Results.TwistDivisors.Boundary.Pairing
public import TruthMines.Results.TwistDivisors.Kernel.Bound

/-! # A logarithmic bound uniform under horizontal motion -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Boundary

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch Cross Metric

variable {L : ℕ} (b : Base L)

include b

lemma log_shift (i : Twist) {s t : ℝ} (hst : |s - t| ≤ 1) : ℓ L i s ≤ 2 * ℓ L i t := by
  have hi := q_pos i
  have ht := b.one i t
  have h : ℓ L i s ≤ Real.log (2 * ((i.q : ℝ) * (L + |t|))) := by
    have hl := b.weight
    unfold ℓ
    apply Real.log_le_log (by positivity)
    rw [mul_left_comm]
    have e := abs_add_le (s - t) t
    rw [sub_add_cancel] at e
    exact mul_le_mul_of_nonneg_left (by linarith [abs_nonneg t]) hi.le
  rw [Real.log_mul (by norm_num) (by have := b.weight; positivity)] at h
  exact h.trans (by unfold ℓ at *; linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))])

lemma log_close (i : Twist) {z w : ℂ} (hw : w ∈ closedBall z 1) :
    ℓ L i w.im ≤ 2 * ℓ L i z.im := by
  apply log_shift b
  rw [← sub_im]
  exact (abs_im_le_norm _).trans (mem_closedBall_iff_norm.mp hw)

lemma height_le (i j : Twist) (s t : ℝ) {u : ℂ} (hu : |u.im| ≤ |s| + |t|) :
    height i j u ≤ 3 * ℓ L i s * ℓ L j t := by
  have hl := b.weight
  have h₁ : Real.log (2 + |u.im|) ≤ Real.log (L + |s|) + Real.log (L + |t|) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    apply Real.log_le_log (by positivity)
    have h := mul_le_mul (add_le_add_left hl |s|) (add_le_add_left hl |t|)
      (by positivity) (by positivity)
    nlinarith [abs_nonneg t, abs_nonneg s, mul_nonneg (abs_nonneg t) (abs_nonneg s)]
  have hi := b.one i s
  have hj := b.one j t
  have hm : 1 + ℓ L i s + ℓ L j t ≤ 3 * ℓ L i s * ℓ L j t := by nlinarith
  refine le_trans ?_ hm
  rw [height_formula, add_comm |u.im|, ℓ, ℓ, Real.log_mul (q_pos i).ne' (by positivity),
    Real.log_mul (q_pos j).ne' (by positivity)]
  linarith

end TruthMines.Results.TwistDivisors.Boundary
