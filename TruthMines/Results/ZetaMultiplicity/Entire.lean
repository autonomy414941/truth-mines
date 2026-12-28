module

public import TruthMines.Results.ZetaMultiplicity.Integral
import Mathlib.Tactic.Linarith

/-! # The entire function attached to a number field -/

@[expose] public noncomputable section

open TruthMines.Core.NumberTheory TruthMines.Core.NumberTheory.Transcendence Arith CFT Thesis NumberField
open Filter Set Real Topology

namespace TruthMines.ZetaMultiplicity

variable (K : Type) [Field K] [NumberField K]

theorem completed_right_ne {s : ℂ} (h : 1 < s.re) : completedZeta K s ≠ 0 := by
  have hp := zero_lt_one.trans h
  rw [completed_eq K hp]
  exact mul_ne_zero (arch_ne K hp) (Hecke.L_ne_proof _ _ _ h)

theorem completed_left_ne {s : ℂ} (h : s.re < 0) : completedZeta K s ≠ 0 := by
  obtain ⟨a, b, hr⟩ := reflection K
  rw [← norm_ne_zero_iff, hr s h]
  exact mul_ne_zero (exp_pos _).ne' (norm_ne_zero_iff.mpr (completed_right_ne K (by simp; linarith)))

theorem centered_ne {s : ℂ} (h : s.re < 0 ∨ 1 < s.re) : centeredZeta K s ≠ 0 := by
  have h₀ : s.re ≠ 0 := by rcases h with h | h <;> linarith
  have h₁ : s.re ≠ 1 := by rcases h with h | h <;> linarith
  rw [centered_eq K (by intro he; simp [he] at h₀) (by intro he; simp [he] at h₁)]
  exact mul_ne_zero (poleFactor_ne h₀ h₁) (h.elim (completed_left_ne K) (completed_right_ne K))

private lemma growth : SmallGrowth (centeredZeta K) := by
  obtain ⟨c, hc, h⟩ := outer_bound K
  obtain ⟨d, hi⟩ := inner_bound K
  apply growth_of_bound (centered_ne K (.inl (by simp))) (|d| + (4 + c))
  intro R hR z hz
  have hn := real_bound hR hz
  have hp : 1 ≤ scale (6 * R) := by linarith [scale_ge hR]
  by_cases ho : z.re ≤ -1 ∨ 2 ≤ z.re
  · have h₀ : z ≠ 0 := by intro he; norm_num [he] at ho
    have h₁ : z ≠ 1 := by intro he; norm_num [he] at ho
    rw [centered_eq K h₀ h₁, norm_mul]
    apply (mul_le_mul (poleFactor_bound hR hn) (h R hR z hn ho) (norm_nonneg _) (exp_pos _).le).trans
    rw [← exp_add, ← add_mul, exp_le_exp]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (abs_nonneg _)) (by linarith)
  · push Not at ho
    refine (hi z ho.1.le ho.2.le).trans ((le_abs_self d).trans ?_)
    apply (le_mul_of_one_le_right (abs_nonneg d) hp).trans
    apply le_trans _ (add_one_le_exp _)
    exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by positivity)) (by linarith)) zero_le_one

private lemma rate :
    Tendsto (fun x : ℝ => log ‖centeredZeta K x‖ / scale x) atTop
      (𝓝 ((Module.finrank ℚ K : ℝ) / 2)) := by
  have ht := poleFactor_limit.add (completed_limit K)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  have hs : 1 < (x : ℂ).re := hx
  have hp := zero_lt_one.trans hx
  rw [centered_eq K (by exact_mod_cast hp.ne') (by exact_mod_cast hx.ne'), norm_mul,
    log_mul (norm_ne_zero_iff.mpr (poleFactor_ne hp.ne' hx.ne'))
      (norm_ne_zero_iff.mpr (completed_right_ne K hs)), add_div]

theorem centered_strip : StripFunction (centeredZeta K) (Module.finrank ℚ K : ℝ) where
  analytic := centered_analytic K
  base := centered_ne K (.inl (by simp))
  growth := growth K
  strip _ hz := by
    exact ⟨le_of_not_gt fun h => centered_ne K (.inl h) hz,
      le_of_not_gt fun h => centered_ne K (.inr h) hz⟩
  nonneg := by positivity
  rate := rate K

end TruthMines.ZetaMultiplicity
