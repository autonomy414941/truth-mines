module

public import TruthMines.Results.ZetaMultiplicity.Series
public import TruthMines.Results.ZetaMultiplicity.Strip
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Growth outside a fixed vertical strip -/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT Thesis NumberField
open Filter Set Metric Real Topology

namespace TruthMines.ZetaMultiplicity

theorem scale_ge {R : ℝ} (hR : 1 ≤ R) : 6 * R ≤ scale (6 * R) := by
  apply le_mul_of_one_le_right (by linarith)
  rw [le_log_iff_exp_le (by linarith)]
  linarith [exp_one_lt_three]

theorem real_bound {R : ℝ} (hR : 1 ≤ R) {s : ℂ} (hs : s ∈ sphere (-1 : ℂ) (4 * R)) :
    |s.re| ≤ 5 * R := by
  refine (Complex.abs_re_le_norm s).trans ?_
  have h := dist_triangle s (-1) 0
  rw [mem_sphere.mp hs, dist_zero_right, dist_zero_right, norm_neg, norm_one] at h
  linarith

theorem growth_of_bound {f : ℂ → ℂ} (hf : f (-1) ≠ 0) (c : ℝ)
    (h : ∀ R : ℝ, 1 ≤ R → ∀ z ∈ sphere (-1 : ℂ) (4 * R), ‖f z‖ ≤ exp (c * scale (6 * R))) :
    SmallGrowth f := by
  intro ε hε
  have ht := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_id.const_mul_atTop (show (0 : ℝ) < 6 by norm_num))
  have hl : Tendsto (fun R : ℝ => (c * scale (6 * R) - log ‖f (-1)‖) / R ^ 2)
      atTop (𝓝 0) := by
    have hc := (tendsto_const_nhds (x := log ‖f (-1)‖)).div_atTop
      (tendsto_pow_atTop (n := 2) (by decide))
    have hm := (ht.const_mul (36 * c)).sub hc
    rw [mul_zero, sub_zero] at hm
    refine hm.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    simp only [Function.comp_apply, id_eq, scale]
    field_simp
    ring
  filter_upwards [eventually_ge_atTop 1, hl.eventually (gt_mem_nhds hε)] with R hR hlim z hz
  have hR' : 0 < R := by linarith
  apply (h R hR z hz).trans
  rw [← Real.exp_log (norm_pos_iff.mpr hf), ← Real.exp_add, Real.exp_le_exp]
  exact sub_le_iff_le_add.mp ((div_lt_iff₀ (by positivity : 0 < R ^ 2)).mp hlim).le

variable (K : Type) [Field K] [NumberField K]

private lemma compact_bound (t : ℝ) : ∃ c : ℝ, ∀ x ∈ Icc 2 t, ‖completedZeta K x‖ ≤ c := by
  have hc : ContinuousOn (fun x : ℝ => ‖completedZeta K x‖) (Icc 2 t) := by
    intro x hx
    have hs : (x : ℂ) ≠ 0 ∧ (x : ℂ) ≠ 1 := by
      have := hx.1
      norm_cast
      constructor <;> linarith
    have h := (1 : Hecke K).test_standard.Z_analytic 1 x (fun _ => hs)
    exact (h.continuousAt.comp Complex.continuous_ofReal.continuousAt).norm.continuousWithinAt
  obtain ⟨c, hc⟩ := isCompact_Icc.bddAbove_image hc
  exact ⟨c, fun x hx => hc ⟨x, hx, rfl⟩⟩

private lemma right_bound :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ R : ℝ, 1 ≤ R → ∀ s : ℂ, 2 ≤ s.re → s.re ≤ 6 * R →
      ‖completedZeta K s‖ ≤ exp (c * scale (6 * R)) := by
  let d : ℝ := (Module.finrank ℚ K : ℝ) / 2 + 1
  obtain ⟨t, ht⟩ := eventually_atTop.1
    ((completed_limit K).eventually (gt_mem_nhds (show (Module.finrank ℚ K : ℝ) / 2 < d by
      dsimp [d]; linarith)))
  obtain ⟨c, hc⟩ := compact_bound K t
  have hd : 0 < d := by unfold d; positivity
  refine ⟨max d c, hd.le.trans (le_max_left ..), fun R hR s hs h₁ => ?_⟩
  apply (completed_majorant K (by linarith : 1 < s.re)).trans
  rcases le_total t s.re with hx | hx
  · have hm := (div_lt_iff₀ (scale_pos (by linarith : 1 < s.re))).mp (ht _ hx)
    apply Real.le_exp_of_log_le
    refine hm.le.trans (mul_le_mul (le_max_left ..) ?_ (scale_pos (by linarith)).le
      (hd.le.trans (le_max_left ..)))
    have hp : 0 < s.re := by linarith
    exact mul_le_mul h₁ (log_le_log hp h₁) (log_nonneg (by linarith)) (by linarith)
  · apply (hc _ ⟨hs, hx⟩).trans
    have hl := scale_ge hR
    have hp : 0 ≤ max d c := hd.le.trans (le_max_left ..)
    exact (le_max_right d c).trans ((le_mul_of_one_le_right hp (by linarith : 1 ≤ scale (6 * R))).trans
      ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)))

theorem outer_bound :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ R : ℝ, 1 ≤ R → ∀ s : ℂ, |s.re| ≤ 5 * R →
      (s.re ≤ -1 ∨ 2 ≤ s.re) → ‖completedZeta K s‖ ≤ exp (c * scale (6 * R)) := by
  obtain ⟨c, hc, h⟩ := right_bound K
  obtain ⟨a, b, hr⟩ := reflection K
  refine ⟨|a| + |b| + c, by positivity, fun R hR s hs h₀ => ?_⟩
  obtain ⟨hl, hu⟩ := abs_le.mp hs
  have hg := scale_ge hR
  have hn : 0 ≤ scale (6 * R) := by linarith
  rcases h₀ with hx | hx
  · have ht : 2 ≤ (1 - s).re := by simp; linarith
    have ht' : (1 - s).re ≤ 6 * R := by simp; linarith
    rw [hr s (by linarith), add_mul, exp_add ((|a| + |b|) * scale (6 * R))]
    refine mul_le_mul (Real.exp_le_exp.mpr ?_) (h R hR (1 - s) ht ht') (norm_nonneg _) (exp_pos _).le
    rw [add_mul]
    exact add_le_add (mul_le_mul (le_abs_self a) (ht'.trans hg) (by linarith) (abs_nonneg _))
      ((le_abs_self b).trans (le_mul_of_one_le_right (abs_nonneg _) (by linarith)))
  · apply (h R hR s hx (by linarith)).trans
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (by positivity)) hn)

end TruthMines.ZetaMultiplicity
