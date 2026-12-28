module

public import TruthMines.Results.ZetaMultiplicity.Dual
public import TruthMines.Results.ZetaMultiplicity.Gamma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Leading coefficient of the archimedean factor -/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT NumberField
open Filter Real Topology

namespace TruthMines.ZetaMultiplicity

variable {K : Type*} [Field K] [NumberField K]

private lemma factor (w : InfinitePlace K) :
    ∃ c a : ℝ, ∀ s : ℂ, ‖(1 : Hecke K).gammaFactor w s‖ =
      exp (c + s.re * a) * ‖Complex.Gamma (((w.mult : ℝ) / 2 : ℝ) * s)‖ := by
  rcases w.isReal_or_isComplex with hw | hw
  · refine ⟨0, -log π / 2, fun s => ?_⟩
    rw [Hecke.gammaFactor, ite_eq_left hw, Hecke.parityBit_one, Nat.cast_zero, add_zero,
      Complex.Gammaℝ_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos pi_pos,
      Complex.div_ofNat_re, Complex.neg_re, Real.rpow_def_of_pos pi_pos,
      show w.mult = 1 from InfinitePlace.mult_isReal ⟨w, hw⟩]
    push_cast
    rw [show log π * (-s.re / 2) = s.re * (-log π / 2) by ring,
      show (1 : ℂ) / 2 * s = s / 2 by ring, zero_add]
  · have hn := InfinitePlace.not_isReal_iff_isComplex.mpr hw
    refine ⟨log (2 * π), -log (2 * π), fun s => ?_⟩
    rw [Hecke.gammaFactor, ite_eq_right hn, Complex.Gammaℂ_def,
      show w.mult = 2 from InfinitePlace.mult_isComplex ⟨w, hw⟩,
      norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg pi_pos.le,
      Complex.norm_ofNat, show (2 : ℂ) * π = ((2 * π : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity), Complex.neg_re,
      Real.rpow_def_of_pos (by positivity), Real.exp_add, Real.exp_log (by positivity)]
    norm_num
    rw [mul_comm (log (2 * π)) s.re]
    ring

private lemma factor_majorant (w : InfinitePlace K) {s : ℂ} (hs : 0 < s.re) :
    ‖(1 : Hecke K).gammaFactor w s‖ ≤ ‖(1 : Hecke K).gammaFactor w s.re‖ := by
  obtain ⟨c, a, h⟩ := factor w
  rw [h, h, Complex.ofReal_re, ← Complex.ofReal_mul, Complex.Gamma_ofReal, Complex.norm_real]
  have hw : 0 < (w.mult : ℝ) / 2 := by have := w.mult_pos; positivity
  rw [Real.norm_of_nonneg (Gamma_pos_of_pos (mul_pos hw hs)).le]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  simpa only [Complex.re_ofReal_mul] using
    gamma_majorant (s := (((w.mult : ℝ) / 2 : ℝ) : ℂ) * s)
      (by rw [Complex.re_ofReal_mul]; exact mul_pos hw hs)

private lemma factor_limit (w : InfinitePlace K) :
    Tendsto (fun x : ℝ => log ‖(1 : Hecke K).gammaFactor w x‖ / scale x)
      atTop (𝓝 ((w.mult : ℝ) / 2)) := by
  obtain ⟨c, a, h⟩ := factor w
  have hw : 0 < (w.mult : ℝ) / 2 := by have := w.mult_pos; positivity
  have hl := affine_limit (f := fun x => log (Gamma x)) gamma_limit hw 0
  simp only [one_mul, add_zero] at hl
  have hc := (tendsto_const_nhds (x := c)).div_atTop scale_top
  have ht := (hc.add (linear_small a)).add hl
  rw [add_zero, zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hg := Gamma_pos_of_pos (mul_pos hw hx)
  rw [h, Complex.ofReal_re, ← Complex.ofReal_mul, Complex.Gamma_ofReal,
    Complex.norm_real, Real.norm_of_nonneg hg.le, log_mul (exp_pos _).ne' hg.ne',
    log_exp, add_div, add_div]

/-- Product over all infinite places in the normalization of Tate's integral. -/
def arch (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ∏ w, (1 : Hecke K).gammaFactor w s

theorem arch_ne (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 0 < s.re) :
    arch K s ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun w _ => Hecke.gammaFactor_ne _ w hs

theorem arch_majorant (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 0 < s.re) :
    ‖arch K s‖ ≤ ‖arch K s.re‖ := by
  rw [arch, arch, norm_prod, norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun w _ => factor_majorant w hs

theorem arch_limit (K : Type*) [Field K] [NumberField K] :
    Tendsto (fun x : ℝ => log ‖arch K x‖ / scale x)
      atTop (𝓝 ((Module.finrank ℚ K : ℝ) / 2)) := by
  have hl := tendsto_finsetSum Finset.univ fun w _ => factor_limit (K := K) w
  rw [← Finset.sum_div, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [arch, norm_prod, log_prod (fun w _ => norm_ne_zero_iff.mpr
    (Hecke.gammaFactor_ne _ w (by simpa using hx))), Finset.sum_div]

theorem completed_eq (K : Type*) [Field K] [NumberField K] {s : ℂ} (hs : 0 < s.re) :
    completedZeta K s = arch K s * (1 : Hecke K).L ∅ s := by
  rw [Hecke.L_eq_arch_mul_Z (1 : Hecke K) (Hecke.invArch_ne _ hs), Hecke.invArch, Finset.prod_inv_distrib]
  exact (mul_inv_cancel_left₀ (arch_ne K hs) _).symm

end TruthMines.ZetaMultiplicity
