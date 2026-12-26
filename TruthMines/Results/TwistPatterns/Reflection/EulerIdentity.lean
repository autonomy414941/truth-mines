-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/Identity.lean. Retain the exact polar correction in the logarithm.
module

public import TruthMines.Results.TwistPatterns.Reflection.EulerIntegrals

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection

namespace Data.Fix

variable {ι : Type*} [DecidableEq ι] {A : Data ι} (F : A.Fix)

lemma tsum_g (i : ι) {z : ℂ} (hz : A.P.θ < z.re) (ν : ι) (t : ℝ) :
    ∑' p, F.g i z p ν t = A.Iint F.Dp F.Dm i z ν t +
      if i = ν then A.Γ.Cint F.D A.P.θ i z t else 0 := by
  have hθ := A.P.θ_pos
  have hu1 : 1 < (1 + z - pt A.P.θ t).re := by simp; linarith
  have hu2 : 1 < (1 + z + pt A.P.θ t).re := by simp; linarith
  simp_rw [F.g_eq]
  rw [tsum_mul_left, Summable.tsum_sub ((A.apk_summable i ν hu1).mul_left _)
    ((A.apk_summable i ν hu2).mul_left _), tsum_mul_left, tsum_mul_left, A.apk_tsum i ν hu1,
    A.apk_tsum i ν hu2]
  have e1 : 1 + z - pt A.P.θ t - 1 = z - pt A.P.θ t := by ring
  have e2 : 1 + z + pt A.P.θ t - 1 = z + pt A.P.θ t := by ring
  rw [e1, e2]
  unfold Data.Iint GammaData.Cint
  split_ifs with h
  · subst h
    rw [F.f_theta, F.f_theta]
    ring
  · ring

theorem sum_tr (i : ι) {z : ℂ} (hz : A.P.θ < z.re) :
    ∑' p, (A.tr F.Dp F.Dm p : ℂ) * (A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))) =
      A.Int F.Dp F.Dm i z + A.Γ.Cc F.D A.P.θ i z := by
  have hσ : 1 < 1 + z.re - A.P.θ := by linarith
  have hW := summable_log_rpow hσ
  have hW0 : ∀ p : Nat.Primes, 0 ≤ Real.log p * (p : ℝ) ^ (-(1 + z.re - A.P.θ)) := fun p =>
    mul_nonneg (Real.log_nonneg (by linarith [prime_two_le p])) (Real.rpow_nonneg (prime_pos p).le _)
  have he0 : ∀ ν, 0 ≤ ∫ t, A.Γ.E ν t * A.Γ.ℓ ν t ^ 2 := fun ν =>
    integral_nonneg fun t => mul_nonneg (A.Γ.E_nonneg ν t) (sq_nonneg _)
  have hpi := Real.pi_pos
  have hA : ∀ p, (A.tr F.Dp F.Dm p : ℂ) * (A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))) =
      ∑' ν, ∫ t, F.g i z p ν t := by
    intro p
    rw [A.tr_eq F.ball p]
    unfold Data.tC g
    rw [← tsum_mul_left, ← tsum_mul_right]
    congr 1
    funext ν
    rw [← integral_const_mul, ← integral_mul_const]
  simp_rw [hA]
  have hU : Summable (Function.uncurry fun p ν => ∫ t, F.g i z p ν t) := by
    refine Summable.of_norm_bounded
      (((hW.mul_of_nonneg A.Γ.summ (fun p => hW0 p) he0)).mul_left (2 / Real.pi)) ?_
    rintro ⟨p, ν⟩
    refine (norm_integral_le_integral_norm _).trans ((F.integral_norm_g_le i z p ν).trans ?_)
    simp only
    rw [mul_assoc]
  rw [← hU.tsum_comm]
  have hC : ∀ ν, ∑' p, ∫ t, F.g i z p ν t = ∫ t, ∑' p, F.g i z p ν t := by
    intro ν
    refine integral_tsum_of_summable_integral_norm (F.g_integrable i z · ν) ?_
    exact Summable.of_nonneg_of_le (fun p => integral_nonneg fun t => norm_nonneg _)
      (fun p => F.integral_norm_g_le i z p ν) ((hW.mul_left _).mul_right _)
  simp_rw [hC, F.tsum_g i hz]
  have hlo : A.lo ≤ z.re := by
    have := A.rc_pos
    rw [A.lo_eq]; linarith [A.P.θ_pos]
  have hI : ∀ ν, Integrable (A.Iint F.Dp F.Dm i z ν) := fun ν =>
    ((A.Γ.int ν).const_mul _).mono' (A.Iint_continuous F.ball i hlo ν).aestronglyMeasurable
      (Eventually.of_forall (A.Iint_norm_le F.ball i hlo ν))
  have hJ : ∀ ν, Integrable (fun t => if i = ν then A.Γ.Cint F.D A.P.θ i z t else 0) := by
    intro ν
    split_ifs
    · exact F.Cint_theta_integrable i hz
    · exact integrable_zero _ _ _
  simp_rw [integral_add (hI _) (hJ _)]
  have hs1 : Summable (fun ν => ∫ t, A.Iint F.Dp F.Dm i z ν t) :=
    (A.Γ.sum_bound (fun ν => (A.Iint_continuous F.ball i hlo ν).aestronglyMeasurable)
      (A.Iint_norm_le F.ball i hlo)).2.2.1.of_norm
  have hs2 : ∀ ν, ν ≠ i → ∫ t, (if i = ν then A.Γ.Cint F.D A.P.θ i z t else 0) = 0 := by
    intro ν hν
    have : i ≠ ν := Ne.symm hν
    simp [this]
  have hs2' : Summable (fun ν => ∫ t, (if i = ν then A.Γ.Cint F.D A.P.θ i z t else 0)) :=
    summable_of_ne_finset_zero (s := {i}) (fun ν hν => hs2 ν (by simpa using hν))
  rw [Summable.tsum_add hs1 hs2', tsum_eq_single i hs2]
  simp only [↓reduceIte]
  rfl

theorem logF_eq (hS : A.Small) (i : ι) {z : ℂ} (hz : A.P.θ < z.re) :
    A.LogF (A.trace F.Dp F.Dm) i (1 / 2 + z) = F.D i z + A.Γ.Cc F.D A.P.θ i z +
      (A.rawLin i z - A.Lin i z) := by
  have hT := A.trace_admissible hS F.ball
  rw [A.logF_split hT i hz]
  have hs1 : Summable (fun p : Nat.Primes =>
      (A.tr F.Dp F.Dm p : ℂ) * (A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z)))) := by
    refine Summable.of_norm_bounded (summable_log_rpow (σ := (1 / 2 + z).re + 1 / 2 - A.P.θ)
      (by simp; linarith)) (fun p => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prime_cpow, Complex.neg_re]
    have h1 := A.tr_bound F.ball p
    have hη := A.Γ.η_nonneg
    have hpi := Real.pi_pos
    have he : 2 / Real.pi * A.Γ.η ≤ 1 := by
      have := hS.η_small3
      have := A.P.ts_le
      rw [div_mul_eq_mul_div, div_le_one hpi]; nlinarith [mul_le_mul_of_nonneg_left A.P.ts_le hpi.le]
    have h1' : |A.tr F.Dp F.Dm p| ≤ A.τ p := by
      have := A.τ_nonneg p
      nlinarith
    have h2 := A.X.val_norm i p
    have h3 : 0 ≤ (p : ℝ) ^ (-(1 / 2 + z).re) := Real.rpow_nonneg (prime_pos p).le _
    have h4 := A.τ_nonneg p
    calc |A.tr F.Dp F.Dm p| * (‖A.X.val i p‖ * (p : ℝ) ^ (-(1 / 2 + z).re))
        ≤ A.τ p * (1 * (p : ℝ) ^ (-(1 / 2 + z).re)) := by gcongr
      _ = _ := by
          unfold Data.τ
          rw [one_mul, mul_assoc, ← Real.rpow_add (prime_pos p)]
          ring_nf
  have hs2 : Summable (fun p : Nat.Primes =>
      (A.u p : ℂ) * A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))) := by
    simpa only [← mul_assoc] using A.first_summable A.input_admissible i
      (s := 1 / 2 + z) (by simp; linarith)
  have e : ∀ p : Nat.Primes, (A.trace F.Dp F.Dm p : ℂ) * (A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))) =
      (A.tr F.Dp F.Dm p : ℂ) * (A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z))) +
        (A.u p : ℂ) * A.X.val i p * (p : ℂ) ^ (-(1 / 2 + z)) := by
    intro p; unfold Data.trace; push_cast; ring
  simp_rw [e]
  rw [Summable.tsum_add hs1 hs2, F.sum_tr i hz]
  unfold D Data.T Data.rawLin
  ring

end Data.Fix

end TruthMines.Results.TwistPatterns.Reflection
