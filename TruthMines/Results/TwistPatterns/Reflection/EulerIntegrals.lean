-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/Identity.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Reflection.EulerSum

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection

namespace Data.Fix

variable {ι : Type*} [DecidableEq ι] {A : Data ι} (F : A.Fix)

lemma f_theta (i : ι) (t : ℝ) : A.Γ.f F.D i (pt A.P.θ t) = A.Γ.fb F.Dp F.Dm i t := by
  unfold GammaData.f GammaData.fb
  rw [F.Rb_eq]

def g (i : ι) (z : ℂ) (p : Nat.Primes) (ν : ι) (t : ℝ) : ℂ :=
  ((Real.log p / Real.sqrt p : ℝ) : ℂ) * A.tCint F.Dp F.Dm p ν t *
    (A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z)))

lemma g_eq (i : ι) (z : ℂ) (p : Nat.Primes) (ν : ι) (t : ℝ) :
    F.g i z p ν t = (2 * Real.pi : ℂ)⁻¹ * (A.Γ.fb F.Dp F.Dm ν t * A.apk i ν (1 + z - pt A.P.θ t) p -
      A.Γ.fb F.Dp F.Dm (A.X.bar ν) t * A.apk i ν (1 + z + pt A.P.θ t) p) := by
  have hp := prime_ne_zero p
  have h1 : (p : ℂ) ^ (-(1 / 2 : ℂ)) * (p : ℂ) ^ (pt A.P.θ t) * (p : ℂ) ^ (-(1 / 2 + z)) =
      (p : ℂ) ^ (-(1 + z - pt A.P.θ t)) := by
    rw [← Complex.cpow_add _ _ hp, ← Complex.cpow_add _ _ hp]; congr 1; ring
  have h2 : (p : ℂ) ^ (-(1 / 2 : ℂ)) * (p : ℂ) ^ (-pt A.P.θ t) * (p : ℂ) ^ (-(1 / 2 + z)) =
      (p : ℂ) ^ (-(1 + z + pt A.P.θ t)) := by
    rw [← Complex.cpow_add _ _ hp, ← Complex.cpow_add _ _ hp]; congr 1; ring
  unfold g Data.tCint Data.apk
  rw [ofReal_log_div_sqrt, ← h1, ← h2]
  ring

lemma W_eq (p : Nat.Primes) (x : ℝ) :
    Real.log p / Real.sqrt p * (p : ℝ) ^ A.P.θ * (p : ℝ) ^ (-(1 / 2 + x)) =
      Real.log p * (p : ℝ) ^ (-(1 + x - A.P.θ)) := by
  have hp := prime_pos p
  rw [Real.sqrt_eq_rpow, div_eq_mul_inv, ← Real.rpow_neg hp.le, mul_assoc, mul_assoc,
    ← Real.rpow_add hp, ← Real.rpow_add hp]
  ring_nf

lemma g_norm (i : ι) (z : ℂ) (p : Nat.Primes) (ν : ι) (t : ℝ) :
    ‖F.g i z p ν t‖ ≤ 2 / Real.pi * (Real.log p * (p : ℝ) ^ (-(1 + z.re - A.P.θ))) *
      (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2) := by
  have hp := prime_pos p
  have hl : 0 ≤ Real.log p / Real.sqrt p :=
    div_nonneg (Real.log_nonneg (by linarith [prime_two_le p])) (Real.sqrt_nonneg _)
  have h1 := A.tCint_norm_le F.ball p ν t
  have h2 := A.X.val_norm i p
  unfold g
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hl, norm_prime_cpow]
  have hre : (-(1 / 2 + z)).re = -(1 / 2 + z.re) := by simp
  rw [hre]
  have hP : 0 ≤ (p : ℝ) ^ (-(1 / 2 + z.re)) := Real.rpow_nonneg hp.le _
  have hpi := Real.pi_pos
  calc Real.log p / Real.sqrt p * ‖A.tCint F.Dp F.Dm p ν t‖ * (‖A.X.val i p‖ * (p : ℝ) ^ (-(1 / 2 + z.re)))
      ≤ Real.log p / Real.sqrt p * (2 * (p : ℝ) ^ A.P.θ / Real.pi * (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2)) *
          (1 * (p : ℝ) ^ (-(1 / 2 + z.re))) := by
        have hE := mul_nonneg (A.Γ.E_nonneg ν t) (sq_nonneg (A.Γ.ℓ ν t))
        have : 0 ≤ (p : ℝ) ^ A.P.θ := Real.rpow_nonneg hp.le _
        gcongr
    _ = 2 / Real.pi * (Real.log p / Real.sqrt p * (p : ℝ) ^ A.P.θ * (p : ℝ) ^ (-(1 / 2 + z.re))) *
          (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2) := by ring
    _ = _ := by rw [W_eq]

lemma g_continuous (i : ι) (z : ℂ) (p : Nat.Primes) (ν : ι) : Continuous (F.g i z p ν) :=
  (continuous_const.mul (A.tCint_meas F.ball p ν)).mul continuous_const

lemma g_integrable (i : ι) (z : ℂ) (p : Nat.Primes) (ν : ι) : Integrable (F.g i z p ν) :=
  ((A.Γ.int ν).const_mul _).mono' (F.g_continuous i z p ν).aestronglyMeasurable
    (Eventually.of_forall (F.g_norm i z p ν))

lemma integral_norm_g_le (i : ι) (z : ℂ) (p : Nat.Primes) (ν : ι) :
    ∫ t, ‖F.g i z p ν t‖ ≤ 2 / Real.pi * (Real.log p * (p : ℝ) ^ (-(1 + z.re - A.P.θ))) *
      ∫ t, A.Γ.E ν t * A.Γ.ℓ ν t ^ 2 := by
  rw [← integral_const_mul]
  exact integral_mono (F.g_integrable i z p ν).norm ((A.Γ.int ν).const_mul _) (F.g_norm i z p ν)

lemma norm_inv_sub_le {z : ℂ} {c : ℝ} (hz : c < z.re) (t : ℝ) :
    ‖(z - pt c t)⁻¹‖ ≤ (z.re - c)⁻¹ := by
  have h : z.re - c ≤ ‖z - pt c t‖ := by
    have := Complex.re_le_norm (z - pt c t)
    simpa using this
  rw [norm_inv]
  exact inv_anti₀ (by linarith) h

lemma norm_inv_add_le {z : ℂ} {c : ℝ} (hc : 0 ≤ c) (hz : c < z.re) (t : ℝ) :
    ‖(z + pt c t)⁻¹‖ ≤ (z.re - c)⁻¹ := by
  have h : z.re - c ≤ ‖z + pt c t‖ := by
    have := Complex.re_le_norm (z + pt c t)
    simp only [Complex.add_re, pt_re] at this
    linarith
  rw [norm_inv]
  exact inv_anti₀ (by linarith) h

lemma Cint_theta_norm (i : ι) {z : ℂ} (hz : A.P.θ < z.re) (t : ℝ) :
    ‖A.Γ.Cint F.D A.P.θ i z t‖ ≤ (2 / (Real.pi * (z.re - A.P.θ))) * (A.Γ.E i t * A.Γ.ℓ i t ^ 2) := by
  have hθ := A.P.θ_pos
  have h1 := A.Γ.norm_fb_le F.ball i t
  have h2 := A.Γ.norm_fb_le F.ball (A.X.bar i) t
  rw [A.Γ.E_bar] at h2
  have k1 := norm_inv_sub_le hz t
  have k2 := norm_inv_add_le hθ.le hz t
  have hE := A.Γ.E_le_sq i t
  have hE0 := A.Γ.E_nonneg i t
  have hd : 0 < z.re - A.P.θ := by linarith
  have hpi := Real.pi_pos
  unfold GammaData.Cint
  rw [F.f_theta, F.f_theta, norm_mul, norm_two_pi_inv, div_eq_mul_inv, div_eq_mul_inv]
  have key : ‖A.Γ.fb F.Dp F.Dm i t * (z - pt A.P.θ t)⁻¹ -
      A.Γ.fb F.Dp F.Dm (A.X.bar i) t * (z + pt A.P.θ t)⁻¹‖ ≤ 4 * A.Γ.E i t * (z.re - A.P.θ)⁻¹ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have hi : 0 ≤ (z.re - A.P.θ)⁻¹ := inv_nonneg.mpr hd.le
    have e1 := mul_le_mul h1 k1 (norm_nonneg _) (by linarith)
    have e2 := mul_le_mul h2 k2 (norm_nonneg _) (by linarith)
    linarith
  calc (2 * Real.pi)⁻¹ * ‖_‖ ≤ (2 * Real.pi)⁻¹ * (4 * A.Γ.E i t * (z.re - A.P.θ)⁻¹) := by gcongr
    _ = (2 / (Real.pi * (z.re - A.P.θ))) * A.Γ.E i t := by field_simp; ring
    _ ≤ _ := by gcongr

lemma Cint_theta_continuous (i : ι) {z : ℂ} (hz : A.P.θ < z.re) :
    Continuous (A.Γ.Cint F.D A.P.θ i z) := by
  have hθ := A.P.θ_pos
  have e : A.Γ.Cint F.D A.P.θ i z = fun t => (2 * Real.pi : ℂ)⁻¹ *
      (A.Γ.fb F.Dp F.Dm i t / (z - pt A.P.θ t) -
        A.Γ.fb F.Dp F.Dm (A.X.bar i) t / (z + pt A.P.θ t)) := by
    funext t; unfold GammaData.Cint; rw [F.f_theta, F.f_theta]
  rw [e]
  have c1 : Continuous fun t : ℝ => z - pt A.P.θ t := by unfold pt; fun_prop
  have c2 : Continuous fun t : ℝ => z + pt A.P.θ t := by unfold pt; fun_prop
  refine continuous_const.mul ((Continuous.div (A.Γ.fb_continuous F.ball i) c1 ?_).sub
    (Continuous.div (A.Γ.fb_continuous F.ball (A.X.bar i)) c2 ?_))
  · intro t h
    have := congrArg Complex.re h
    simp at this; linarith
  · intro t h
    have := congrArg Complex.re h
    simp at this; linarith

lemma Cint_theta_integrable (i : ι) {z : ℂ} (hz : A.P.θ < z.re) :
    Integrable (A.Γ.Cint F.D A.P.θ i z) :=
  ((A.Γ.int i).const_mul _).mono' (F.Cint_theta_continuous i hz).aestronglyMeasurable
    (Eventually.of_forall (F.Cint_theta_norm i hz))


end Data.Fix
end TruthMines.Results.TwistPatterns.Reflection
