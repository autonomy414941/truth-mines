module

public import TruthMines.Results.TwistDivisors.Arch.Digamma

/-! # The log slope of the complex gamma multiplier -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Arch

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

private lemma gamma_ok {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ Gammaℂ s ∧ Gammaℂ s ≠ 0 ∧
    logDeriv Gammaℂ s = -(Real.log (2 * Real.pi) : ℂ) + digamma s := by
  have hπ : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hD : DifferentiableAt ℂ Gamma s := differentiableAt_Gamma _ fun n h => by
    rw [h, neg_re, natCast_re] at hs; linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have hg := Gamma_ne_zero_of_re_pos hs
  have h₀ : (2 * Real.pi : ℂ) ^ (-s) ≠ 0 := cpow_ne_zero_iff.mpr (.inl hπ)
  have h₁ : DifferentiableAt ℂ (fun v : ℂ => (2 * Real.pi : ℂ) ^ (-v)) s :=
    differentiableAt_id.neg.const_cpow (.inl hπ)
  have heq : Gammaℂ = fun w => (2 : ℂ) * ((2 * Real.pi : ℂ) ^ (-w) * Gamma w) :=
    funext fun w => by rw [Gammaℂ_def, mul_assoc]
  rw [heq]
  refine ⟨(h₁.mul hD).const_mul _, mul_ne_zero two_ne_zero (mul_ne_zero h₀ hg), ?_⟩
  rw [logDeriv_const_mul _ _ two_ne_zero, logDeriv_fun_mul (g := Gamma) (f := fun v => (2 * Real.pi : ℂ) ^ (-v)) s h₀ hg h₁ hD,
    logDeriv_const_cpow_neg hπ, ofReal_log (by positivity), ofReal_mul, ofReal_ofNat]
  rfl

lemma gC_diff {t : ℝ} (ht : 0 ≤ t) {s : ℂ} (h : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ => Gammaℂ (z + t)) s ∧ Gammaℂ (s + t) ≠ 0 := by
  have h₀ := gamma_ok (by simpa using add_pos_of_pos_of_nonneg h ht : 0 < (s + t).re)
  exact ⟨h₀.1.comp s (differentiableAt_id.add_const _), h₀.2.1⟩

lemma gC_logDeriv {t : ℝ} (ht : 0 ≤ t) {s : ℂ} (h : 0 < s.re) :
    logDeriv (fun z : ℂ => Gammaℂ (z + t)) s =
    -(Real.log (2 * Real.pi) : ℂ) + digamma (s + t) := by
  have h₀ := gamma_ok (by simpa using add_pos_of_pos_of_nonneg h ht : 0 < (s + t).re)
  rw [← Function.comp_def, logDeriv_comp (g := fun v => v + (t : ℂ)) h₀.1 (differentiableAt_id.add_const _), h₀.2.2]
  simp

end TruthMines.Results.TwistDivisors.Arch
