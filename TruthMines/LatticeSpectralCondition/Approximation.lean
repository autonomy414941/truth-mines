module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.Ring.GeomSum

/-!
# Uniform disk approximation by finite geometric series
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition

open Polynomial

/-- The disk automorphism interchanging 0 and q for 0 ≤ q < 1. -/
def flipDisk (q : ℝ) (z : ℂ) : ℂ := (q - z) / (1 - q * z)

variable {q : ℝ} {z : ℂ}

private theorem sub_ne_zero_of_norm_lt {v : ℂ} (hv : ‖v‖ < 1) : 1 - v ≠ 0 := by
  intro h
  rw [← sub_eq_zero.mp h, norm_one] at hv
  exact hv.false

theorem flip_den (hq : 0 ≤ q) (h : q * ‖z‖ < 1) : 1 - (q : ℂ) * z ≠ 0 :=
  sub_ne_zero_of_norm_lt (by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq]; exact h)

theorem flip_disk (hq : 0 ≤ q) (hq' : q < 1) (hz : ‖z‖ ≤ 1) : ‖flipDisk q z‖ ≤ 1 := by
  have hd := flip_den hq ((mul_le_of_le_one_right hq hz).trans_lt hq')
  rw [flipDisk, norm_div, div_le_iff₀ (norm_pos_iff.mpr hd), one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_sub,
    Complex.normSq_ofReal, Complex.normSq_one, map_mul, Complex.normSq_ofReal,
    one_mul, Complex.conj_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
    Complex.conj_re, Complex.normSq_eq_norm_sq]
  nlinarith [mul_nonneg (show 0 ≤ 1 - q ^ 2 by nlinarith)
    (show 0 ≤ 1 - ‖z‖ ^ 2 by nlinarith [norm_nonneg z])]

theorem flip_defect (hq : 0 ≤ q) (hq' : q < 1) (hz : ‖z‖ ≤ 1) :
    (1 - ‖flipDisk q z‖^2) * ‖1 - (q : ℂ)*z‖^2 = (1 - q^2) * (1 - ‖z‖^2) := by
  have hd := flip_den hq ((mul_le_of_le_one_right hq hz).trans_lt hq')
  rw [flipDisk, norm_div, div_pow, sub_mul, div_mul_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hd)),
    one_mul, Complex.sq_norm, Complex.sq_norm, Complex.normSq_sub, Complex.normSq_sub,
    Complex.normSq_one, map_mul, Complex.normSq_ofReal, one_mul, Complex.conj_re,
    Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.conj_re, Complex.normSq_eq_norm_sq]
  ring

theorem approx_flip (P : ℂ[X]) (hq : 0 ≤ q) (hq' : q < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℂ[X], ∀ w : ℂ, ‖w‖ ≤ 1 → ‖P.eval (flipDisk q w) - Q.eval w‖ ≤ ε := by
  obtain ⟨δ, hδ, hP⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) 2).uniformContinuousOn_of_continuous
      P.continuous.continuousOn) ε hε
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_min hδ zero_lt_one) hq'
  let Q : ℂ[X] := (C (q : ℂ) - X) * ∑ i ∈ Finset.range n, (C (q : ℂ) * X)^i
  refine ⟨P.comp Q, fun w hw => ?_⟩
  have hd := flip_den hq ((mul_le_of_le_one_right hq hw).trans_lt hq')
  have he : Q.eval w = flipDisk q w * (1 - ((q : ℂ)*w)^n) := by
    simp only [Q, eval_mul, eval_sub, eval_finsetSum, eval_pow, eval_C, eval_X]
    rw [← mul_neg_geom_sum, ← mul_assoc, flipDisk, div_mul_cancel₀ _ hd]
  have hf := flip_disk hq hq' hw
  have hb : dist (flipDisk q w) (Q.eval w) < min δ 1 := by
    rw [dist_eq_norm, he, mul_sub, mul_one, sub_sub_cancel, norm_mul, norm_pow,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hq]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity) hf)
      (lt_of_le_of_lt (pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right hq hw) _) hn)
  have hu : Q.eval w ∈ Metric.closedBall (0 : ℂ) 2 := by
    have hl := norm_sub_norm_le (Q.eval w) (flipDisk q w)
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [dist_eq_norm, norm_sub_rev] at hb
    linarith [(lt_min_iff.mp hb).2]
  rw [eval_comp, ← dist_eq_norm]
  exact (hP _ (by rw [Metric.mem_closedBall, dist_zero_right]; linarith)
    _ hu (lt_min_iff.mp hb).1).le

end TruthMines.LatticeSpectralCondition
