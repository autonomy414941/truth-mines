module

public import TruthMines.Results.TwistDivisors.Degree.Growth

/-! # From logarithmic growth to uniform bounds on a boundary line -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Selberg

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

lemma Rate.upper {u : ℂ → ℂ} {x d : ℝ} {N : ℕ}
    (hr : Rate (fun t => logNorm (u (pt x t))) d)
    (hu : Continuous u) (hd : d ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, s.re = x → ‖u s‖ ≤ C * (1+|s.im|)^N := by
  obtain ⟨B,hB⟩ := hr
  obtain ⟨T,hT⟩ := eventually_atTop.mp (eventually_comap.mp hB)
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := -T) (b := T)).exists_bound_of_continuousOn
    (hu.comp (pt_cont x)).continuousOn
  refine ⟨max (Real.exp B) K,lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _),fun s hs => ?_⟩
  have he : pt x s.im = s := by rw [← hs];exact re_add_im s
  rcases le_total |s.im| T with h|h
  · have hk : ‖u s‖ ≤ K := by
      simpa only [Function.comp_apply,he] using hK s.im (abs_le.mp h)
    exact (hk.trans (le_max_right _ _)).trans (le_mul_of_one_le_right
      (le_trans (Real.exp_pos _).le (le_max_left _ _)) (one_le_pow₀ (by simp)))
  · have hb := (abs_le.mp (hT _ h _ rfl)).2
    dsimp only at hb
    rw [he,logNorm] at hb
    by_cases hz : u s = 0
    · rw [hz,norm_zero];positivity
    have h₀ : Real.log ‖u s‖ ≤ B + N * H s.im := by
      linarith [mul_le_mul_of_nonneg_right hd (H_nonneg s.im)]
    have h₁ := Real.exp_le_exp.mpr h₀
    rw [Real.exp_log (norm_pos_iff.mpr hz),Real.exp_add, H,Real.exp_nat_mul,
      Real.exp_log (by positivity)] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

end TruthMines.Results.TwistDivisors.Selberg
