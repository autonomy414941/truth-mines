module

public import TruthMines.Results.ZetaMultiplicity.Archimedean
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Zeta.Trivial
import TruthMines.Core.NumberTheory.Arith.Artin.AnalyticDedekind
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
import Mathlib.Tactic.Linarith

/-! # The completed zeta function to the right of the pole -/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT Artin NumberField
open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis
open Filter Real Topology

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K]

private lemma weight_real {x : ℝ} (I : Ideal (𝓞 K)) :
    (Dedekind.weight K x I).re = (I.absNorm : ℝ) ^ (-x) := by
  rw [Dedekind.weight, ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
    ← Complex.ofReal_cpow (by positivity), Complex.ofReal_re]

private theorem majorize {s : ℂ} {x : ℝ} (hx : 1 < x) (hs : x ≤ s.re) :
    ‖dedekindZeta K s‖ ≤ ‖dedekindZeta K x‖ := by
  have ht := hx.trans_le hs
  have he := Dedekind.weight_sum K (s := x) (by simpa using hx)
  apply le_trans _ (Complex.re_le_norm _)
  apply (Dedekind.weight_sum K ht).norm_le_of_bounded (Complex.hasSum_re he)
  intro I
  rw [weight_real K, Dedekind.weight, Complex.norm_natCast_cpow_of_re_ne_zero _
    (by rw [Complex.neg_re]; linarith), Complex.neg_re]
  by_cases hn : I.absNorm = 0
  · rw [hn, Nat.cast_zero, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn)
    (neg_le_neg hs)

private theorem lower {x : ℝ} (hx : 1 < x) : 1 ≤ ‖dedekindZeta K x‖ := by
  have he := Complex.hasSum_re (Dedekind.weight_sum K (s := x) (by simpa using hx))
  apply le_trans _ (Complex.re_le_norm _)
  rw [← he.tsum_eq]
  refine le_trans (b := (Dedekind.weight K x ⊤).re) ?_
    (he.summable.le_tsum ⊤ (fun I _ => ?_))
  · simp [Dedekind.weight]
  · rw [weight_real K]
    positivity

private theorem series_limit : Tendsto (fun x : ℝ => log ‖dedekindZeta K x‖ / scale x)
    atTop (𝓝 0) := by
  have hu := (tendsto_const_nhds (x := log ‖dedekindZeta K (2 : ℝ)‖)).div_atTop scale_top
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_gt_atTop 1] with x hx
    exact div_nonneg (Real.log_nonneg (lower K hx)) (scale_pos hx).le
  · filter_upwards [eventually_gt_atTop 2] with x hx
    have hg : 1 < x := by linarith
    exact div_le_div_of_nonneg_right (Real.log_le_log (zero_lt_one.trans_le (lower K hg))
      (majorize K (by norm_num) (by simpa using hx.le))) (scale_pos hg).le

theorem completed_majorant {s : ℂ} (hs : 1 < s.re) :
    ‖completedZeta K s‖ ≤ ‖completedZeta K s.re‖ := by
  let := Thesis.assemblyStepLTheory.{0}
  have ht := zero_lt_one.trans hs
  rw [completed_eq K ht, completed_eq K (s := s.re) (by simpa),
    trivialL_eq_dedekindZeta K hs, trivialL_eq_dedekindZeta K (s := s.re) (by simpa),
    norm_mul, norm_mul]
  exact mul_le_mul (arch_majorant K ht) (majorize K hs le_rfl) (norm_nonneg _) (norm_nonneg _)

theorem completed_limit :
    Tendsto (fun x : ℝ => log ‖completedZeta K x‖ / scale x) atTop
      (𝓝 ((Module.finrank ℚ K : ℝ) / 2)) := by
  let := Thesis.assemblyStepLTheory.{0}
  have ht := (arch_limit K).add (series_limit K)
  rw [add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hp : 0 < (x : ℂ).re := zero_lt_one.trans hx
  rw [completed_eq K hp, trivialL_eq_dedekindZeta K (s := x) (by simpa),
    norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (arch_ne K hp))
      (zero_lt_one.trans_le (lower K hx)).ne', add_div]

end TruthMines.ZetaMultiplicity
