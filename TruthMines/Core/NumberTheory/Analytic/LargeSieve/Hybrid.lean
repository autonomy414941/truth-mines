-- SPDX-License-Identifier: Apache-2.0
-- Adapted from openai/math, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- This version retains the full arithmetic weight q/φ(q) by using the Core large sieve.
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.Hybrid.FourierWindow
public import TruthMines.Core.NumberTheory.Analytic.LargeSieve.Hybrid.LogWindow

/-!
# The weighted hybrid multiplicative large sieve

Gallagher's continuous hybrid mean-square inequality averages a Dirichlet polynomial over
both all primitive characters of moduli at most Q and a symmetric interval of heights.
The arithmetic weight q/φ(q) is retained; the bound costs N + Q²T rather than T(N + Q²).
Fourier phases below have the usual 2π normalization.

* P. X. Gallagher, *A large sieve density estimate near σ = 1*, Invent. Math. 11
  (1970), 329–339, doi:10.1007/BF01403187.
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic.LargeSieve
open MeasureTheory Set Hybrid
open scoped BigOperators SchwartzMap FourierTransform Classical



private theorem density_integrated_localized_sieve (N Q : ℕ)
    (W : 𝓢(ℝ, ℂ)) (h : ℝ) (hh : 0 < h)
    (hW : ∀ y, 1 ≤ |y| → W y = 0) (a : ℕ → ℂ) :
    (∫ x : ℝ, ∑ q ∈ Finset.Icc 1 Q, (q / q.totient : ℝ) *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
      ‖∑ n ∈ Finset.Icc 1 N, a n * W ((x - Real.log n) / h) * χ (n : ZMod q)‖ ^ 2) ≤
        (2 * N * h + (Q : ℝ) ^ 2 + 2) * h *
          (∫ x : ℝ, ‖W x‖ ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  have hi : Integrable (fun x : ℝ => (2 * N * h + (Q : ℝ) ^ 2 + 2) *
      ∑ n ∈ Finset.Icc 1 N, ‖a n * W ((x - Real.log n) / h)‖ ^ 2) := by
    apply Integrable.const_mul
    apply integrable_finsetSum
    intro n _
    simpa only [norm_mul, mul_pow] using
      (density_shifted_window_integrable W h hh (Real.log n)).const_mul (‖a n‖ ^ 2)
  have hm := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun x => Finset.sum_nonneg (fun q _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))))) hi
    (Filter.Eventually.of_forall (fun x => localized_multiplicative_sieve N Q x h hh W hW a))
  rw [integral_const_mul, density_window_energy_integral _ W h hh] at hm
  simpa only [mul_assoc] using hm

private theorem density_hybrid_window (N Q : ℕ)
    (W : 𝓢(ℝ, ℂ)) (c h T : ℝ) (hc : 0 < c) (hh : 0 < h)
    (hwindow : h * T ≤ 1) (hW : ∀ y, 1 ≤ |y| → W y = 0)
    (hWlower : ∀ t, |t| ≤ 1 → c ≤ ‖𝓕 W t‖) (a : ℕ → ℂ) :
    h ^ 2 * c ^ 2 * (∑ q ∈ Finset.Icc 1 Q, (q / q.totient : ℝ) *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
      ∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N,
        a n * χ (n : ZMod q) * phase (-(Real.log n * t))‖ ^ 2) ≤
      (2 * N * h + (Q : ℝ) ^ 2 + 2) * h *
        (∫ x : ℝ, ‖W x‖ ^ 2) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  have hint (q : ℕ) (χ : DirichletCharacter ℂ q) :
      Integrable (fun x : ℝ => ‖∑ n ∈ Finset.Icc 1 N,
        a n * χ (n : ZMod q) * W ((x - Real.log n) / h)‖ ^ 2) :=
    density_finite_localized_integrable _ W h hh _
  have hpoint (q : ℕ) (χ : DirichletCharacter ℂ q) :=
    density_height_window_bound W c h T hc hh hwindow hWlower
      (fun n : Finset.Icc 1 N => a n * χ (n.val : ZMod q))
      (fun n : Finset.Icc 1 N => Real.log n)
  have he1 (q : ℕ) (χ : DirichletCharacter ℂ q) (t : ℝ) :
      (∑ n : Finset.Icc 1 N, a n * χ (n.val : ZMod q) *
        phase (-(Real.log n * t))) =
      ∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q) *
        phase (-(Real.log n * t)) :=
    Finset.sum_coe_sort (Finset.Icc 1 N) (fun n : ℕ =>
      a n * χ (n : ZMod q) * phase (-(Real.log n * t)))
  have he2 (q : ℕ) (χ : DirichletCharacter ℂ q) (x : ℝ) :
      (∑ n : Finset.Icc 1 N, a n * χ (n.val : ZMod q) *
        W ((x - Real.log n) / h)) =
      ∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q) * W ((x - Real.log n) / h) :=
    Finset.sum_coe_sort (Finset.Icc 1 N) (fun n : ℕ =>
      a n * χ (n : ZMod q) * W ((x - Real.log n) / h))
  simp only [he1, he2] at hpoint
  let F := fun q : ℕ => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
  let w := fun q : ℕ => (q / q.totient : ℝ)
  let K := h ^ 2 * c ^ 2
  let A := fun (q : ℕ) (χ : DirichletCharacter ℂ q) => ∫ t in Icc (-T) T,
    ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q) * phase (-(Real.log n * t))‖ ^ 2
  let B := fun (q : ℕ) (χ : DirichletCharacter ℂ q) (x : ℝ) =>
    ‖∑ n ∈ Finset.Icc 1 N, a n * W ((x - Real.log n) / h) * χ (n : ZMod q)‖ ^ 2
  have hi (q : ℕ) (χ : DirichletCharacter ℂ q) : Integrable (B q χ) := by
    simpa only [B, mul_right_comm] using hint q χ
  have hp (q : ℕ) (χ : DirichletCharacter ℂ q) : K * A q χ ≤ ∫ x, B q χ x := by
    simpa only [K, A, B, mul_right_comm] using hpoint q χ
  calc
    K * (∑ q ∈ Finset.Icc 1 Q, w q * ∑ χ ∈ F q, A q χ) ≤
        ∑ q ∈ Finset.Icc 1 Q, w q * ∑ χ ∈ F q, ∫ x, B q χ x := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro q _
      rw [mul_left_comm K, Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun χ _ => hp q χ))
        (by dsimp [w]; positivity)
    _ = ∫ x, ∑ q ∈ Finset.Icc 1 Q, w q * ∑ χ ∈ F q, B q χ x := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro q _
        rw [integral_const_mul, integral_finsetSum _ (fun χ _ => hi q χ)]
      · intro q _
        exact (integrable_finsetSum _ (fun χ _ => hi q χ)).const_mul _
    _ ≤ _ := density_integrated_localized_sieve N Q W h hh hW a


/-- The weighted hybrid large sieve in Fourier-frequency units, uniformly for all cutoffs. -/
private theorem hybrid_fourier :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 1 ≤ T →
      ∀ a : ℕ → ℂ,
      (∑ q ∈ Finset.Icc 1 Q, (q / q.totient : ℝ) *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N,
          a n * χ (n : ZMod q) * phase (-(Real.log n * t))‖ ^ 2) ≤
        C * ((N : ℝ) + (Q : ℝ) ^ 2 * T) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  obtain ⟨c, W, hc, hW, hWlower⟩ := exists_window
  let K : ℝ := ∫ x : ℝ, ‖W x‖ ^ 2
  have hK : 0 ≤ K := integral_nonneg (fun _ => sq_nonneg _)
  refine ⟨3 * (K + 1) / c ^ 2, by positivity, ?_⟩
  intro N Q hQ T hT a
  have hTpos : 0 < T := by linarith
  have hc2 : 0 < c ^ 2 := pow_pos hc 2
  have hh : 0 < T⁻¹ := inv_pos.mpr hTpos
  have hb := density_hybrid_window N Q W c T⁻¹ T hc hh
    (by rw [inv_mul_cancel₀ hTpos.ne']) hW hWlower a
  let E : ℝ := ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hd : 0 < T⁻¹ ^ 2 * c ^ 2 := mul_pos (pow_pos hh 2) hc2
  have hb' := (le_div_iff₀' hd).mpr hb
  have hid : ((2 * (N : ℝ) * T⁻¹ + (Q : ℝ) ^ 2 + 2) * T⁻¹ * K * E) /
      (T⁻¹ ^ 2 * c ^ 2) =
        (K / c ^ 2) * (2 * N + ((Q : ℝ) ^ 2 + 2) * T) * E := by
    field_simp
    ring
  change _ ≤ ((2 * (N : ℝ) * T⁻¹ + (Q : ℝ) ^ 2 + 2) * T⁻¹ * K * E) /
    (T⁻¹ ^ 2 * c ^ 2) at hb'
  rw [hid] at hb'
  apply hb'.trans
  have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hq2 : (1 : ℝ) ≤ (Q : ℝ) ^ 2 := by nlinarith
  have hsize : 2 * (N : ℝ) + ((Q : ℝ) ^ 2 + 2) * T ≤
      3 * ((N : ℝ) + (Q : ℝ) ^ 2 * T) := by
    nlinarith [Nat.cast_nonneg (α := ℝ) N, mul_nonneg (by linarith : 0 ≤ (Q : ℝ) ^ 2 - 1) hTpos.le]
  have hbase : 0 ≤ (N : ℝ) + (Q : ℝ) ^ 2 * T := by positivity
  have hfirst := mul_le_mul_of_nonneg_left hsize (div_nonneg hK hc2.le)
  have hsecond := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (by linarith : K ≤ K + 1) hc2.le)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hbase)
  have hbound : (K / c ^ 2) * (2 * (N : ℝ) + ((Q : ℝ) ^ 2 + 2) * T) ≤
      (3 * (K + 1) / c ^ 2) * ((N : ℝ) + (Q : ℝ) ^ 2 * T) := by
    calc
      _ ≤ (K / c ^ 2) * (3 * ((N : ℝ) + (Q : ℝ) ^ 2 * T)) := hfirst
      _ ≤ ((K + 1) / c ^ 2) * (3 * ((N : ℝ) + (Q : ℝ) ^ 2 * T)) := hsecond
      _ = _ := by ring
  exact mul_le_mul_of_nonneg_right hbound hE

/-- Conversion between the harmonic-analysis frequency and the Dirichlet height.
The slightly larger height interval costs only the fixed factor 2π. -/
private theorem height_rescale {T : ℝ} (hT : 0 ≤ T) (N : ℕ) (b : ℕ → ℂ) :
    (∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) ≤
    (2 * Real.pi) * ∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N,
      b n * phase (-(Real.log n * t))‖ ^ 2 := by
  let k := 2 * Real.pi
  have hk : 0 < k := by dsimp [k]; positivity
  have hk1 : 1 ≤ k := by dsimp [k]; linarith [Real.pi_gt_three]
  let f := fun t : ℝ => ‖∑ n ∈ Finset.Icc 1 N, b n * phase (-(Real.log n * t))‖ ^ 2
  have hf : Continuous f := by dsimp [f, phase]; fun_prop
  have hsmall : T / k ≤ T := (div_le_iff₀ hk).2 (by nlinarith)
  have hinc : Icc (-(T / k)) (T / k) ⊆ Icc (-T) T := Icc_subset_Icc (by linarith) hsmall
  have hpoly (t : ℝ) (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      (n : ℂ) ^ (-(t : ℂ) * Complex.I) = phase (-(Real.log n * (t / k))) := by
    have hn' : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn'), ← Complex.natCast_log]
    unfold phase
    congr 1
    dsimp [k]
    push_cast
    field_simp
  calc
    _ = ∫ t in Icc (-T) T, f (t / k) := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t _
      dsimp only [f]
      congr 2
      apply Finset.sum_congr rfl
      intro n hn
      rw [hpoly t n hn]
    _ = k * ∫ t in Icc (-(T / k)) (T / k), f t := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
        intervalIntegral.integral_comp_div f hk.ne', smul_eq_mul, neg_div,
        intervalIntegral.integral_of_le (by have := div_nonneg hT hk.le; linarith : -(T/k) ≤ T/k),
        integral_Icc_eq_integral_Ioc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (setIntegral_mono_set hf.continuousOn.integrableOn_Icc
        (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hinc)) hk.le

/-- Gallagher's continuous hybrid large sieve: the sum over all primitive characters of all
moduli up to Q and all ordinates of absolute value at most T is bounded by a single absolute
constant times (N + Q²T) times the coefficient energy, retaining the weight q/φ(q). -/
theorem hybrid_multiplicative_large_sieve :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 1 ≤ T → ∀ a : ℕ → ℂ,
      (∑ q ∈ Finset.Icc 1 Q, (q / q.totient : ℝ) *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N,
            a n * χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) ≤
        C * ((N : ℝ) + (Q : ℝ) ^ 2 * T) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := hybrid_fourier
  refine ⟨(2 * Real.pi) * C, by positivity, ?_⟩
  intro N Q hQ T hT a
  have hk : 0 ≤ 2 * Real.pi := by positivity
  have h' := mul_le_mul_of_nonneg_left (h N Q hQ T hT a) hk
  rw [← mul_assoc, ← mul_assoc] at h'
  apply le_trans _ h'
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro q _
  rw [mul_left_comm (2 * Real.pi)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro χ _
  exact height_rescale (by linarith) N (fun n => a n * χ (n : ZMod q))

end TruthMines.Core.NumberTheory.Analytic.LargeSieve
