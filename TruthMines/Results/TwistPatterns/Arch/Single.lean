-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- PowerRH/ArchGamma.lean. Restrict to complex gamma factors of real shift.
module

public import TruthMines.Results.TwistPatterns.Arch.Digamma

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Arch

open Reflection

lemma gam_ne {w : ℂ} (hw : 0 < w.re) : ∀ m : ℕ, w ≠ -m := fun m h => by
  have : (0 : ℝ) < (-(m : ℂ)).re := h ▸ hw
  simp only [neg_re, natCast_re] at this
  linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]

lemma gC_eq (c : ℝ) : (fun s : ℂ => Gammaℂ (s + c)) =
    (fun s : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-(s + c))) * (Complex.Gamma ∘ fun s : ℂ => s + c) := by
  funext s
  simp only [Gammaℂ_def, Pi.mul_apply, Function.comp_apply]

lemma pi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero

lemma two_pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero pi_ne

lemma gC_diff {c : ℝ} (hc : 0 ≤ c) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun s : ℂ => Gammaℂ (s + c)) s ∧ Gammaℂ (s + c) ≠ 0 := by
  have hw : 0 < (s + c).re := by simp; linarith
  refine ⟨?_, ?_⟩
  · rw [gC_eq]
    have hf : DifferentiableAt ℂ (fun s : ℂ => -(s + c)) s := by fun_prop
    have hg : DifferentiableAt ℂ (fun s : ℂ => s + c) s := by fun_prop
    exact ((hf.const_cpow (Or.inl two_pi_ne)).const_mul 2).mul
      ((Complex.differentiableAt_Gamma _ (gam_ne hw)).comp s hg)
  · rw [Gammaℂ_def]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (cpow_ne_zero_iff.mpr (Or.inl two_pi_ne)))
      (Complex.Gamma_ne_zero_of_re_pos hw)

lemma gC_logDeriv {c : ℝ} (hc : 0 ≤ c) {s : ℂ} (hs : 0 < s.re) :
    logDeriv (fun s : ℂ => Gammaℂ (s + c)) s =
      -((Real.log (2 * Real.pi) : ℝ) : ℂ) + Complex.digamma (s + c) := by
  have hw : 0 < (s + c).re := by simp; linarith
  have hf : HasDerivAt (fun s : ℂ => -(s + c)) (-1) s := ((hasDerivAt_id s).add_const (c : ℂ)).neg
  have hA : HasDerivAt (fun s : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-(s + c)))
      (2 * ((2 * (Real.pi : ℂ)) ^ (-(s + c)) * Complex.log (2 * (Real.pi : ℂ)) * (-1))) s :=
    (hf.const_cpow (Or.inl two_pi_ne)).const_mul 2
  have hp : (2 * (Real.pi : ℂ)) ^ (-(s + c)) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl two_pi_ne)
  have hAne : 2 * (2 * (Real.pi : ℂ)) ^ (-(s + c)) ≠ 0 := mul_ne_zero two_ne_zero hp
  have hg : HasDerivAt (fun s : ℂ => s + c) 1 s := (hasDerivAt_id s).add_const (c : ℂ)
  have hG := Complex.differentiableAt_Gamma _ (gam_ne hw)
  have hl : Complex.log (2 * (Real.pi : ℂ)) = ((Real.log (2 * Real.pi) : ℝ) : ℂ) := by
    rw [Complex.ofReal_log (by positivity)]
    norm_cast
  rw [gC_eq, logDeriv_mul (f := fun s : ℂ => 2 * (2 * (Real.pi : ℂ)) ^ (-(s + c)))
    (g := Complex.Gamma ∘ fun s : ℂ => s + c) s hAne (Complex.Gamma_ne_zero_of_re_pos hw)
    hA.differentiableAt (hG.comp s hg.differentiableAt),
    logDeriv_comp (f := Complex.Gamma) (g := fun s : ℂ => s + c) hG hg.differentiableAt,
    ← Complex.digamma_def,
    logDeriv_apply, hA.deriv, hg.deriv, hl]
  field_simp

lemma ratio_le {G : ℂ → ℂ} {θ K t : ℝ} (hθ : 0 < θ)
    (hd : ∀ x, |x| ≤ θ → DifferentiableAt ℂ G (1 / 2 + pt x t))
    (hne : ∀ x, |x| ≤ θ → G (1 / 2 + pt x t) ≠ 0)
    (hK : ∀ x, |x| ≤ θ → K ≤ (logDeriv G (1 / 2 + pt x t)).re) :
    ‖G (1 / 2 + pt (-θ) t)‖ ≤ Real.exp (-(2 * θ * K)) * ‖G (1 / 2 + pt θ t)‖ := by
  have habs : ∀ v ∈ Icc (-θ) θ, |v| ≤ θ := fun v hv => abs_le.2 ⟨hv.1, hv.2⟩
  have hpath : ∀ v : ℝ, HasDerivAt (fun v : ℝ => 1 / 2 + pt v t) 1 v := by
    intro v
    have : (fun v : ℝ => 1 / 2 + pt v t) = fun v : ℝ => (v : ℂ) + (1 / 2 + t * I) := by
      funext v
      simp only [pt]
      ring
    rw [this]
    simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).add_const (1 / 2 + (t : ℂ) * I)
  have hG := fun v (hv : v ∈ Icc (-θ) θ) => (hd v (habs v hv)).hasDerivAt.comp v (hpath v)
  have hmono : MonotoneOn (fun v => Real.log ‖G (1 / 2 + pt v t)‖ - K * v) (Icc (-θ) θ) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (f' := fun v => (deriv G (1 / 2 + pt v t) / G (1 / 2 + pt v t)).re - K)
    · intro v hv
      refine ContinuousAt.continuousWithinAt
        (ContinuousAt.sub ?_ (continuousAt_const.mul continuousAt_id))
      exact ((hG v hv).continuousAt.norm).log (norm_ne_zero_iff.mpr (hne v (habs v hv)))
    · intro v hv
      rw [interior_Icc] at hv
      have hv' := Ioo_subset_Icc_self hv
      have := (hasDerivAt_log_norm (hG v hv') (hne v (habs v hv'))).sub
        ((hasDerivAt_id v).const_mul K)
      simp only [mul_one, Function.comp_apply] at this
      exact this.hasDerivWithinAt
    · intro v hv
      rw [interior_Icc] at hv
      have := hK v (habs v (Ioo_subset_Icc_self hv))
      rw [logDeriv_apply] at this
      linarith
  have hm := hmono (a := -θ) (b := θ) ⟨le_refl _, by linarith⟩ ⟨by linarith, le_refl _⟩ (by linarith)
  simp only at hm
  have hp1 := norm_pos_iff.mpr (hne θ (by rw [abs_of_pos hθ]))
  have hp2 := norm_pos_iff.mpr (hne (-θ) (by rw [abs_neg, abs_of_pos hθ]))
  have : Real.log ‖G (1 / 2 + pt (-θ) t)‖ ≤ Real.log ‖G (1 / 2 + pt θ t)‖ - 2 * θ * K := by
    linarith
  calc ‖G (1 / 2 + pt (-θ) t)‖ = Real.exp (Real.log ‖G (1 / 2 + pt (-θ) t)‖) :=
        (Real.exp_log hp2).symm
    _ ≤ Real.exp (Real.log ‖G (1 / 2 + pt θ t)‖ - 2 * θ * K) := Real.exp_le_exp.mpr this
    _ = _ := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hp1]
        exact mul_comm _ _


end TruthMines.Results.TwistPatterns.Arch
