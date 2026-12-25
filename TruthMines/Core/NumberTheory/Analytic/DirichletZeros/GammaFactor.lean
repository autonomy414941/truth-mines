/-
The explicit formula for the logarithmic derivative of the real gamma factor is adapted from
openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2, GammaRealLogDerivative.lean,
released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Core.NumberTheory.Analytic.DirichletZeros.DigammaStrip
public import Mathlib.NumberTheory.LSeries.DirichletContinuation

/-!
# Uniform logarithmic derivatives of the archimedean character factors

One application of the digamma recurrence moves the strip to the positive half-plane.
The height hypothesis controls the reciprocal term uniformly, including at the edges.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic

open Complex DirichletCharacter

private theorem gammaReal_logDeriv (s : ℂ) (hs : ∀ n : ℕ, s / 2 ≠ -(n : ℂ)) :
    logDeriv Complex.Gammaℝ s = (Complex.digamma (s / 2) - Complex.log (Real.pi : ℂ)) / 2 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  let p : ℂ → ℂ := fun u => (Real.pi : ℂ) ^ (-u / 2)
  have hpne : p s ≠ 0 := Complex.cpow_ne_zero_iff.mpr (.inl hpi)
  have hp := (((hasDerivAt_id s).neg).div_const 2).const_cpow (.inl hpi)
  have hplog : logDeriv p s = -(Complex.log (Real.pi : ℂ)) / 2 := by
    rw [logDeriv_apply, show deriv p s = p s * Complex.log (Real.pi : ℂ) * (-1 / 2) from hp.deriv]
    field_simp [hpne]
  have hgamma := ((hasDerivAt_id s).div_const 2).logDeriv_Gamma hs
  simp only [id_eq] at hgamma
  have hgd : DifferentiableAt ℂ (fun u : ℂ => Complex.Gamma (u / 2)) s :=
    (Complex.differentiableAt_Gamma _ hs).comp s (differentiableAt_id.div_const 2)
  have he : Complex.Gammaℝ = fun u => p u * Complex.Gamma (u / 2) := rfl
  rw [he, logDeriv_fun_mul (f := p) (g := fun u => Complex.Gamma (u / 2)) s hpne
    (Complex.Gamma_ne_zero hs) hp.differentiableAt hgd, hplog, hgamma]
  ring

private theorem half_not_pole {s : ℂ} (hs : s.im ≠ 0) (n : ℕ) : s/2 ≠ -(n:ℂ) := by
  intro he
  have hh := congrArg Complex.im he
  simp only [div_ofNat_im, neg_im, natCast_im,neg_zero] at hh
  exact hs (by linarith)

private theorem gammaReal_reg {s : ℂ} (ht : s.im ≠ 0) :
    DifferentiableAt ℂ Gammaℝ s ∧ Gammaℝ s ≠ 0 := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hg := Complex.differentiableAt_Gamma _ (half_not_pole ht)
  constructor
  · change DifferentiableAt ℂ (fun z : ℂ => (Real.pi : ℂ)^(-z/2) * Complex.Gamma (z/2)) s
    exact ((differentiableAt_id.neg.div_const _).const_cpow (.inl hpi)).mul
      (hg.comp s (differentiableAt_id.div_const _))
  · exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (.inl hpi)) (Gamma_ne_zero (half_not_pole ht))

/-- A character's archimedean factor is differentiable and nonzero off the real axis. -/
theorem gammaFactor_regular_off_real {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ} (ht : s.im ≠ 0) :
    DifferentiableAt ℂ (gammaFactor χ) s ∧ gammaFactor χ s ≠ 0 := by
  classical
  by_cases he : χ.Even
  · rw [show gammaFactor χ = Gammaℝ from funext fun w => by simp [gammaFactor,he]]
    exact gammaReal_reg ht
  · have h := gammaReal_reg (s := s+1) (by simpa using ht)
    rw [show gammaFactor χ = Gammaℝ ∘ (fun z : ℂ => z+1) from funext fun w => by simp [gammaFactor,he]]
    exact ⟨h.1.comp s (differentiableAt_id.add_const (1:ℂ)), h.2⟩

private theorem gammaReal_regular_log_bound :
    ∃ B : ℝ, 0 < B ∧ ∀ s : ℂ, -1 ≤ s.re → s.re ≤ 3 → s.im ≠ 0 →
      ‖logDeriv Gammaℝ s + s⁻¹‖ ≤ B * Real.log (|s.im|+2) := by
  obtain ⟨A,hA,ha⟩ := exists_norm_digamma_le_log (a := 1/2) (b := 3) (by norm_num)
  let D : ℝ := 1 + ‖Complex.log (Real.pi : ℂ)‖
  have hD : 0 < D := by dsimp [D]; positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨A + D/Real.log 2, by positivity, ?_⟩
  intro s h1 h3 ht
  have hr := ha (s/2+1) (by simp only [add_re,div_ofNat_re,one_re]; linarith)
    (by simp only [add_re,div_ofNat_re,one_re]; linarith)
  have him : |(s/2+1).im|+2 ≤ |s.im|+2 := by
    simp only [add_im,div_ofNat_im,one_im,add_zero,abs_div,show |(2:ℝ)| = 2 by norm_num]
    linarith [abs_nonneg s.im]
  have hl : Real.log 2 ≤ Real.log (|s.im|+2) := Real.log_le_log (by norm_num) (by linarith [abs_nonneg s.im])
  have hshift := Complex.digamma_apply_add_one (s/2) (half_not_pole ht)
  have he : logDeriv Gammaℝ s + s⁻¹ = (digamma (s/2+1) - Complex.log (Real.pi : ℂ))/2 := by
    rw [gammaReal_logDeriv s (half_not_pole ht),hshift,inv_div]
    ring
  rw [he,norm_div,norm_ofNat]
  have hn := norm_sub_le (digamma (s/2+1)) (Complex.log (Real.pi : ℂ))
  have hbig := hr.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) him) hA.le)
  have hDlog : D ≤ D/Real.log 2*Real.log (|s.im|+2) := by
    calc D = D/Real.log 2*Real.log 2 := (div_mul_cancel₀ _ hl2.ne').symm
      _ ≤ _ := by gcongr
  dsimp [D] at hDlog
  nlinarith [mul_nonneg hA.le (hl2.le.trans hl),norm_nonneg (Complex.log (Real.pi : ℂ))]

/-- The first archimedean pole term: `1/s` for an even character and `1/(s+1)` for an odd one. -/
noncomputable def gammaPole {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ) : ℂ := by
  classical
  exact if χ.Even then s⁻¹ else (s+1)⁻¹

/-- Removing the single archimedean pole near this strip gives a uniform estimate all the
way down to arbitrary nonzero ordinates, with no lower cut on their absolute value. -/
theorem norm_logDeriv_gammaFactor_add_pole :
    ∃ B : ℝ, 0 < B ∧ ∀ {N : ℕ} (χ : DirichletCharacter ℂ N) (s : ℂ),
      -1 ≤ s.re → s.re ≤ 2 → s.im ≠ 0 →
      ‖logDeriv (gammaFactor χ) s + gammaPole χ s‖ ≤ B * Real.log (|s.im|+2) := by
  classical
  obtain ⟨B,hB,h⟩ := gammaReal_regular_log_bound
  refine ⟨B,hB,?_⟩
  intro N χ s h0 h2 ht
  by_cases hχ : χ.Even
  · rw [show gammaFactor χ = Gammaℝ from funext fun w => by simp [gammaFactor,hχ]]
    simpa [gammaPole,hχ] using h s h0 (by linarith) ht
  · have hn : (s+1).im ≠ 0 := by simpa using ht
    rw [show gammaFactor χ = Gammaℝ ∘ (fun z : ℂ => z+1) from funext fun w => by simp [gammaFactor,hχ],
      logDeriv_comp (g := fun z : ℂ => z+1) (x := s) (gammaReal_reg hn).1 (differentiableAt_id.add_const _)]
    simpa [gammaPole,hχ] using h (s+1) (by simp; linarith) (by simp; linarith) hn

end TruthMines.Core.NumberTheory.Analytic
