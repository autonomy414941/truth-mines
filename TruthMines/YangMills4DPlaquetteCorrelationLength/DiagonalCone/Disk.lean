module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.DiagonalCone.Separation
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Shortening the real spectral interval
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.DiagonalCone

open Polynomial

theorem PolynomialTest.mono {z : ℂ} {p q : ℝ}
    (h : PolynomialTest z p) (hp : p ≤ q) : PolynomialTest z q :=
  fun P a b ha hb hI hD => h P a b ha hb (fun x hx => hI x ⟨hx.1, hx.2.trans hp⟩) hD

/-- The disk automorphism interchanging 0 and q for 0 ≤ q < 1. -/
def flipDisk (q : ℝ) (z : ℂ) : ℂ := (q - z) / (1 - q * z)

variable {q : ℝ} {z : ℂ}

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

theorem flip_interval (hq : 0 ≤ q) (hq' : q < 1) {x : ℝ} (hx : x ∈ Set.Icc 0 q) :
    ∃ y : ℝ, y ∈ Set.Icc (0 : ℝ) 1 ∧ flipDisk q x = y := by
  have hd : 0 < 1 - q * x :=
    sub_pos.mpr ((mul_le_of_le_one_right hq (hx.2.trans hq'.le)).trans_lt hq')
  refine ⟨(q - x) / (1 - q * x), ⟨div_nonneg (sub_nonneg.mpr hx.2) hd.le, ?_⟩, ?_⟩
  · rw [div_le_iff₀ hd, one_mul]
    nlinarith [mul_le_of_le_one_left hx.1 hq'.le]
  · simp [flipDisk]

private theorem approx_flip (P : ℂ[X]) (hq : 0 ≤ q) (hq' : q < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : ℂ[X], ∀ w : ℂ, ‖w‖ ≤ 1 → ‖P.eval (flipDisk q w) - Q.eval w‖ ≤ ε := by
  let r := (1 + q) / 2
  have hr : 0 < r := by unfold r; linarith
  have hr' : r < 1 := by unfold r; linarith
  have hq2 : q < r^2 := by
    unfold r
    nlinarith [sq_pos_of_pos (sub_pos.mpr hq')]
  let f (v : ℂ) := P.eval (flipDisk q ((v / r) ^ 2))
  have hd : DifferentiableOn ℂ f (Metric.ball 0 1) := by
    intro v hv
    rw [Metric.mem_ball, dist_zero_right] at hv
    have hne : 1 - (q : ℂ) * (v / r)^2 ≠ 0 := by
      apply flip_den hq
      rw [norm_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le,
        div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul]
      exact (mul_le_of_le_one_right hq (by nlinarith [norm_nonneg v])).trans_lt hq2
    have hg : DifferentiableAt ℂ (fun y : ℂ => (y / r)^2) v := by fun_prop
    have hf := ((differentiableAt_const (q : ℂ)).sub hg).div
      ((differentiableAt_const (1 : ℂ)).sub (hg.const_mul (q : ℂ))) hne
    exact (P.differentiableAt.comp v hf).differentiableWithinAt
  obtain ⟨Q, hQ⟩ := exists_even_approx hd (fun v _ => by simp [f, neg_div]) hr hr' hε
  refine ⟨Q, fun w hw => ?_⟩
  obtain ⟨v, rfl, hv⟩ := disk_root hw
  have hv' := hQ v hv
  have hnr : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  simpa [f, mul_div_cancel_left₀ _ hnr] using hv'

/-- Passing a shortened real spectral interval through a Möbius transformation.
The rational composition is approximated uniformly, including at spectral endpoints. -/
theorem PolynomialTest.flip (h : PolynomialTest z q) (hq : 0 ≤ q)
    (hq' : q < 1) (hz : ‖z‖ ≤ 1) : PolynomialTest (flipDisk q z) := by
  intro P a b ha hb hI hD
  let S := {ε : ℝ | (‖P.eval (flipDisk q z)‖ - ε)^2 ≤ (a + ε) * (b + ε)}
  by_cases h0 : ‖P.eval (flipDisk q z)‖ = 0
  · rw [h0, zero_pow (by decide : 2 ≠ 0)]; exact (mul_pos ha hb).le
  have hp := (norm_nonneg _).lt_of_ne (Ne.symm h0)
  have hs : IsClosed S := isClosed_le (by fun_prop) (by fun_prop)
  have sub : Set.Ioo 0 ‖P.eval (flipDisk q z)‖ ⊆ S := by
    intro ε hε
    obtain ⟨Q, hQ⟩ := approx_flip P hq hq' hε.1
    have he (w : ℂ) (hw : ‖w‖ ≤ 1) : ‖Q.eval w‖ ≤ ‖P.eval (flipDisk q w)‖ + ε := by
      have d := norm_sub_norm_le (Q.eval w) (P.eval (flipDisk q w))
      rw [norm_sub_rev] at d
      linarith [hQ w hw]
    have hlow : ‖P.eval (flipDisk q z)‖ - ε ≤ ‖Q.eval z‖ := by
      linarith [(norm_sub_norm_le _ _).trans (hQ z hz)]
    refine (pow_le_pow_left₀ (sub_nonneg.mpr hε.2.le) hlow 2).trans
      (h Q _ _ (add_pos ha hε.1) (add_pos hb hε.1) ?_ ?_)
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := flip_interval hq hq' hx
      have hx' : ‖(x : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg hx.1]; exact hx.2.trans hq'.le
      refine (he x hx').trans (add_le_add ?_ le_rfl)
      rw [hxy]; exact hI y hy
    · exact fun w hw => (he w hw).trans (add_le_add (hD _ (flip_disk hq hq' hw)) le_rfl)
  have hcl : (0 : ℝ) ∈ closure (Set.Ioo 0 ‖P.eval (flipDisk q z)‖) := by
    rw [closure_Ioo hp.ne]; exact ⟨le_rfl, hp.le⟩
  simpa [S] using (closure_minimal sub hs hcl : (0 : ℝ) ∈ S)

end TruthMines.YangMills4DPlaquetteCorrelationLength.DiagonalCone
