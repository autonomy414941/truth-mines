-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.MellinKernelDecay4
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Exact Gaussian Mellin inversion for the primary quartic cutoff

The vertical integral is evaluated by the Laplace identity for (1/z),
absolute Fubini, and the complex Gaussian integral. This proves the
normalization rather than imposing Mellin inversion as an assumption.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TruthMines.Results.GL4BeyondEndoscopy

def vertical4 (σ t : ℝ) : ℂ := (σ : ℂ) + Complex.I * (t : ℂ)

private def gaussianLaplace4 (σ t u : ℝ) : ℂ :=
  Complex.exp ((vertical4 σ t)^2 - vertical4 σ t * (u : ℂ))

private theorem gaussianLaplace4_norm (σ t u : ℝ) :
    ‖gaussianLaplace4 σ t u‖ =
      Real.exp (σ^2) * Real.exp (-σ*u) * Real.exp (-t^2) := by
  rw [gaussianLaplace4,Complex.norm_exp,← Real.exp_add,← Real.exp_add]
  congr 1
  simp [vertical4,pow_two,Complex.mul_re,Complex.mul_im]
  ring

private theorem gaussianLaplace4_integrable (σ a : ℝ) (hσ : 0 < σ) :
    Integrable (Function.uncurry (gaussianLaplace4 σ))
      ((volume : Measure ℝ).prod (volume.restrict (Ioi a))) := by
  have h1 : Integrable (fun t : ℝ => Real.exp (-t^2)) (volume : Measure ℝ) := by
    simpa [neg_one_mul] using integrable_exp_neg_mul_sq (by norm_num : 0 < (1:ℝ))
  have h2 : Integrable (fun u : ℝ => Real.exp (-σ*u)) (volume.restrict (Ioi a)) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) a
  have hM := (h1.mul_const (Real.exp (σ^2))).mul_prod h2
  have hc : Continuous (Function.uncurry (gaussianLaplace4 σ)) := by
    unfold Function.uncurry gaussianLaplace4 vertical4
    fun_prop
  refine hM.mono' hc.aestronglyMeasurable (.of_forall fun p => ?_)
  rw [Function.uncurry,gaussianLaplace4_norm]
  ring_nf
  exact le_rfl

private theorem integral_gaussianLaplace4_u (σ t a : ℝ) (hσ : 0 < σ) :
    (∫ u in Ioi a, gaussianLaplace4 σ t u) =
      Complex.exp ((vertical4 σ t)^2 - vertical4 σ t * (a : ℂ)) /
        vertical4 σ t := by
  let z := vertical4 σ t
  have hz : 0 < z.re := by simpa [z,vertical4] using hσ
  have hzn : z ≠ 0 := fun h => by simp [h] at hz
  have he (u : ℝ) : gaussianLaplace4 σ t u =
      Complex.exp (z^2) * Complex.exp ((-z)*(u : ℂ)) := by
    rw [gaussianLaplace4,← Complex.exp_add]
    congr 1
    dsimp [z]
    ring
  simp_rw [he]
  rw [integral_const_mul,integral_exp_mul_complex_Ioi (a := -z) (by simp; linarith),
    neg_div_neg_eq, ← mul_div_assoc, ← Complex.exp_add]
  congr 2
  ring

private theorem integral_gaussianLaplace4_t (σ u : ℝ) :
    (∫ t : ℝ, gaussianLaplace4 σ t u) =
      ((Real.sqrt Real.pi : ℝ) : ℂ) * (Real.exp (-(u^2)/4) : ℂ) := by
  have he (t : ℝ) : gaussianLaplace4 σ t u =
      Complex.exp ((-1:ℂ)*(t : ℂ)^2 +
        (((2*σ-u : ℝ) : ℂ)*Complex.I)*(t : ℂ) +
        (((σ^2-σ*u : ℝ)) : ℂ)) := by
    unfold gaussianLaplace4 vertical4
    push_cast
    congr 1
    ring_nf
    rw [Complex.I_sq]
    ring
  simp_rw [he]
  rw [integral_cexp_quadratic (b := -1) (by norm_num)]
  have hbase : ((Real.pi : ℂ) / -(-1:ℂ)) ^ (1/2 : ℂ) =
      (Real.sqrt Real.pi : ℂ) := by
    norm_num
    rw [show (1/2 : ℂ) = ((1/2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow Real.pi_pos.le,← Real.sqrt_eq_rpow]
  have heq : ((σ ^ 2 - σ * u : ℝ) : ℂ) -
      (((2 * σ - u : ℝ) : ℂ) * Complex.I) ^ 2 / (4 * (-1 : ℂ)) =
      ((-(u^2)/4 : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hbase, heq, ← Complex.ofReal_exp]

/-- Mellin inversion at every positive real abscissa. -/
theorem gaussianCutoffF_eq_mellinIntegral4 (σ x : ℝ) (hσ : 0 < σ) (hx : 0 < x) :
    (gaussianCutoffF x : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, (x : ℂ)^(-vertical4 σ t) * gaussianMellinTilde (vertical4 σ t) := by
  let a := Real.log x
  have hswap := integral_integral_swap (gaussianLaplace4_integrable σ a hσ)
  have hL (t : ℝ) :
      (x : ℂ)^(-vertical4 σ t) * gaussianMellinTilde (vertical4 σ t) =
        ∫ u in Ioi a, gaussianLaplace4 σ t u := by
    rw [integral_gaussianLaplace4_u σ t a hσ,gaussianMellinTilde,
      Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
      Complex.ofReal_log hx.le,← mul_div_assoc,← Complex.exp_add]
    congr 2
    ring
  simp_rw [hL]
  rw [hswap]
  simp_rw [integral_gaussianLaplace4_t]
  rw [integral_const_mul]
  have hcast : (∫ u in Ioi a, (Real.exp (-(u^2)/4) : ℂ)) =
      (((∫ u in Ioi a, Real.exp (-(u^2)/4)) : ℝ) : ℂ) :=
    integral_complex_ofReal
  rw [hcast]
  have hscale : (∫ u in Ioi a, Real.exp (-(u^2)/4)) =
      2 * ∫ w in Ioi (a/2), Real.exp (-(w^2)) := by
    have h := integral_comp_mul_left_Ioi (fun w : ℝ => Real.exp (-(w^2))) a
      (b := (1/2 : ℝ)) (by norm_num)
    simp only [one_div, inv_inv, smul_eq_mul] at h
    convert h using 2 <;> ring
  rw [hscale]
  simp only [gaussianCutoffF,hx,ite_true]
  push_cast
  have hs : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hq : (Real.sqrt Real.pi)^2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  field_simp [Complex.ofReal_ne_zero.mpr hs,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  dsimp only [a]
  rw [show ((Real.sqrt Real.pi : ℝ) : ℂ)^2 = (Real.pi : ℂ) by exact_mod_cast hq]
  exact mul_comm _ _

end TruthMines.Results.GL4BeyondEndoscopy
