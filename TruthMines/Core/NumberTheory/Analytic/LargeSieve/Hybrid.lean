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
The arithmetic weight q/φ(q) is retained and each coefficient has its own cost n + Q²T.
In particular a polynomial of length N costs at most N + Q²T, rather than T(N + Q²).
Fourier phases below have the usual 2π normalization.

* P. X. Gallagher, *A large sieve density estimate near σ = 1*, Invent. Math. 11
  (1970), 329–339, doi:10.1007/BF01403187.
* H.-E. Richert, *Lectures on Sieve Methods*, Chapter 5, Theorem 5.1 (5.21).
-/

@[expose] public section

namespace TruthMines.Core.NumberTheory.Analytic.LargeSieve
open MeasureTheory Set Hybrid
open scoped BigOperators SchwartzMap FourierTransform Classical

/-- Integrate a pointwise coefficient-energy estimate on logarithmic windows. -/
theorem density_integrated_localized_of_bound (N Q : ℕ)
    (W : 𝓢(ℝ, ℂ)) (h : ℝ) (hh : 0 < h) (a : ℕ → ℂ)
    (w B : ℕ → ℝ) (hw : ∀ q ∈ Finset.Icc 1 Q, 0 ≤ w q)
    (hl : ∀ x : ℝ, (∑ q ∈ Finset.Icc 1 Q, w q *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
      ‖∑ n ∈ Finset.Icc 1 N, a n * W ((x - Real.log n) / h) * χ (n : ZMod q)‖ ^ 2) ≤
        ∑ n ∈ Finset.Icc 1 N, B n * ‖a n * W ((x - Real.log n) / h)‖ ^ 2) :
    (∫ x : ℝ, ∑ q ∈ Finset.Icc 1 Q, w q *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
      ‖∑ n ∈ Finset.Icc 1 N, a n * W ((x - Real.log n) / h) * χ (n : ZMod q)‖ ^ 2) ≤
        h * (∫ x : ℝ, ‖W x‖ ^ 2) * ∑ n ∈ Finset.Icc 1 N, B n * ‖a n‖ ^ 2 := by
  have hi : Integrable (fun x : ℝ => ∑ n ∈ Finset.Icc 1 N,
      B n * ‖a n * W ((x - Real.log n) / h)‖ ^ 2) := by
    apply integrable_finsetSum
    intro n _
    apply Integrable.const_mul
    simpa only [norm_mul, mul_pow] using
      (density_shifted_window_integrable W h hh (Real.log n)).const_mul (‖a n‖ ^ 2)
  have hm := integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun x => Finset.sum_nonneg (fun q hq =>
      mul_nonneg (hw q hq) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))))) hi
    (Filter.Eventually.of_forall hl)
  rw [density_window_energy_integral _ W h hh] at hm
  simpa only [mul_assoc] using hm

private theorem density_integrated_localized_sieve (N Q : ℕ)
    (W : 𝓢(ℝ, ℂ)) (h : ℝ) (hh : 0 < h) (hsmall : h ≤ 1)
    (hW : ∀ y, 1 ≤ |y| → W y = 0) (a : ℕ → ℂ) :
    (∫ x : ℝ, ∑ q ∈ Finset.Icc 1 Q, (q / q.totient : ℝ) *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
      ‖∑ n ∈ Finset.Icc 1 N, a n * W ((x - Real.log n) / h) * χ (n : ZMod q)‖ ^ 2) ≤
        h * (∫ x : ℝ, ‖W x‖ ^ 2) *
          ∑ n ∈ Finset.Icc 1 N, (2 * Real.exp 2 * n * h + (Q : ℝ) ^ 2 + 2) * ‖a n‖ ^ 2 := by
  exact density_integrated_localized_of_bound N Q W h hh a
    (fun q => q / q.totient) (fun n => 2 * Real.exp 2 * n * h + (Q : ℝ) ^ 2 + 2)
    (fun _ _ => by positivity) (fun x => localized_multiplicative_sieve N Q x h hh hsmall W hW a)

/-- Transfer an integrated local logarithmic-window bound to the corresponding finite
Dirichlet-polynomial height average, retaining any nonnegative conductor weights. -/
theorem density_hybrid_window_of_bound (N Q : ℕ)
    (W : 𝓢(ℝ, ℂ)) (c h T : ℝ) (hc : 0 < c) (hh : 0 < h)
    (hwindow : h * T ≤ 1) (hWlower : ∀ t, |t| ≤ 1 → c ≤ ‖𝓕 W t‖)
    (a : ℕ → ℂ) (w B : ℕ → ℝ) (hw : ∀ q ∈ Finset.Icc 1 Q, 0 ≤ w q)
    (hb : (∫ x : ℝ, ∑ q ∈ Finset.Icc 1 Q, w q *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
      ‖∑ n ∈ Finset.Icc 1 N, a n * W ((x - Real.log n) / h) * χ (n : ZMod q)‖ ^ 2) ≤
        h * (∫ x : ℝ, ‖W x‖ ^ 2) * ∑ n ∈ Finset.Icc 1 N, B n * ‖a n‖ ^ 2) :
    h ^ 2 * c ^ 2 * (∑ q ∈ Finset.Icc 1 Q, w q *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
      ∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N,
        a n * χ (n : ZMod q) * (Real.fourierChar (-(Real.log n * t)) : ℂ)‖ ^ 2) ≤
      h * (∫ x : ℝ, ‖W x‖ ^ 2) * ∑ n ∈ Finset.Icc 1 N, B n * ‖a n‖ ^ 2 := by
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
        (Real.fourierChar (-(Real.log n * t)) : ℂ)) =
      ∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q) *
        (Real.fourierChar (-(Real.log n * t)) : ℂ) :=
    Finset.sum_coe_sort (Finset.Icc 1 N) (fun n : ℕ =>
      a n * χ (n : ZMod q) * (Real.fourierChar (-(Real.log n * t)) : ℂ))
  have he2 (q : ℕ) (χ : DirichletCharacter ℂ q) (x : ℝ) :
      (∑ n : Finset.Icc 1 N, a n * χ (n.val : ZMod q) *
        W ((x - Real.log n) / h)) =
      ∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q) * W ((x - Real.log n) / h) :=
    Finset.sum_coe_sort (Finset.Icc 1 N) (fun n : ℕ =>
      a n * χ (n : ZMod q) * W ((x - Real.log n) / h))
  simp only [he1, he2] at hpoint
  let F := fun q : ℕ => Finset.univ.filter (fun χ : DirichletCharacter ℂ q => χ.IsPrimitive)
  let K := h ^ 2 * c ^ 2
  let A := fun (q : ℕ) (χ : DirichletCharacter ℂ q) => ∫ t in Icc (-T) T,
    ‖∑ n ∈ Finset.Icc 1 N, a n * χ (n : ZMod q) * (Real.fourierChar (-(Real.log n * t)) : ℂ)‖ ^ 2
  let P := fun (q : ℕ) (χ : DirichletCharacter ℂ q) (x : ℝ) =>
    ‖∑ n ∈ Finset.Icc 1 N, a n * W ((x - Real.log n) / h) * χ (n : ZMod q)‖ ^ 2
  have hi (q : ℕ) (χ : DirichletCharacter ℂ q) : Integrable (P q χ) := by
    simpa only [P, mul_right_comm] using hint q χ
  have hp (q : ℕ) (χ : DirichletCharacter ℂ q) : K * A q χ ≤ ∫ x, P q χ x := by
    simpa only [K, A, P, mul_right_comm] using hpoint q χ
  calc
    K * (∑ q ∈ Finset.Icc 1 Q, w q * ∑ χ ∈ F q, A q χ) ≤
        ∑ q ∈ Finset.Icc 1 Q, w q * ∑ χ ∈ F q, ∫ x, P q χ x := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro q hq
      rw [mul_left_comm K, Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun χ _ => hp q χ))
        (hw q hq)
    _ = ∫ x, ∑ q ∈ Finset.Icc 1 Q, w q * ∑ χ ∈ F q, P q χ x := by
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro q _
        rw [integral_const_mul, integral_finsetSum _ (fun χ _ => hi q χ)]
      · intro q _
        exact (integrable_finsetSum _ (fun χ _ => hi q χ)).const_mul _
    _ ≤ _ := hb

private theorem density_hybrid_window (N Q : ℕ)
    (W : 𝓢(ℝ, ℂ)) (c h T : ℝ) (hc : 0 < c) (hh : 0 < h) (hsmall : h ≤ 1)
    (hwindow : h * T ≤ 1) (hW : ∀ y, 1 ≤ |y| → W y = 0)
    (hWlower : ∀ t, |t| ≤ 1 → c ≤ ‖𝓕 W t‖) (a : ℕ → ℂ) :
    h ^ 2 * c ^ 2 * (∑ q ∈ Finset.Icc 1 Q, (q / q.totient : ℝ) *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
      ∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N,
        a n * χ (n : ZMod q) * (Real.fourierChar (-(Real.log n * t)) : ℂ)‖ ^ 2) ≤
      h * (∫ x : ℝ, ‖W x‖ ^ 2) *
        ∑ n ∈ Finset.Icc 1 N, (2 * Real.exp 2 * n * h + (Q : ℝ) ^ 2 + 2) * ‖a n‖ ^ 2 := by
  exact density_hybrid_window_of_bound N Q W c h T hc hh hwindow hWlower a
    (fun q => q / q.totient) (fun n => 2 * Real.exp 2 * n * h + (Q : ℝ) ^ 2 + 2)
    (fun _ _ => by positivity)
    (density_integrated_localized_sieve N Q W h hh hsmall hW a)

/-- The weighted hybrid large sieve in Fourier-frequency units, uniformly for all cutoffs. -/
private theorem hybrid_fourier :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 1 ≤ T →
      ∀ a : ℕ → ℂ,
      (∑ q ∈ Finset.Icc 1 Q, (q / q.totient : ℝ) *
      ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
        ∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N,
          a n * χ (n : ZMod q) * (Real.fourierChar (-(Real.log n * t)) : ℂ)‖ ^ 2) ≤
        C * ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) + (Q : ℝ) ^ 2 * T) * ‖a n‖ ^ 2 := by
  obtain ⟨c, W, hc, hW, hWlower⟩ := exists_window
  let K : ℝ := ∫ x : ℝ, ‖W x‖ ^ 2
  let D := 2 * Real.exp 2
  have hK : 0 ≤ K := integral_nonneg (fun _ => sq_nonneg _)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨(K + 1) * (D + 3) / c ^ 2, by positivity, ?_⟩
  intro N Q hQ T hT a
  have hTpos : 0 < T := by linarith
  have hh : 0 < T⁻¹ := inv_pos.mpr hTpos
  have hb := density_hybrid_window N Q W c T⁻¹ T hc hh
    ((inv_le_one₀ hTpos).mpr hT) (by rw [inv_mul_cancel₀ hTpos.ne']) hW hWlower a
  apply le_of_mul_le_mul_left _ (mul_pos (pow_pos hh 2) (pow_pos hc 2))
  apply hb.trans
  rw [← mul_assoc (T⁻¹ ^ 2 * c ^ 2), Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  have hq : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hq2 : 1 ≤ (Q : ℝ) ^ 2 := by nlinarith
  have he : 0 ≤ ‖a n‖ ^ 2 := sq_nonneg _
  have ha : D * n + ((Q : ℝ) ^ 2 + 2) * T ≤ (D + 3) * (n + (Q : ℝ) ^ 2 * T) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq2) hTpos.le,
      mul_nonneg hD (mul_nonneg (sq_nonneg (Q : ℝ)) hTpos.le), Nat.cast_nonneg (α := ℝ) n]
  have hbase : 0 ≤ (D + 3) * (n + (Q : ℝ) ^ 2 * T) := by positivity
  change T⁻¹ * K * ((D * n * T⁻¹ + (Q : ℝ) ^ 2 + 2) * ‖a n‖ ^ 2) ≤ _
  calc
    _ = T⁻¹ ^ 2 * ((K * (D * n + ((Q : ℝ) ^ 2 + 2) * T)) * ‖a n‖ ^ 2) := by
      field_simp
      ring
    _ ≤ T⁻¹ ^ 2 * (((K + 1) * ((D + 3) * (n + (Q : ℝ) ^ 2 * T))) * ‖a n‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      apply mul_le_mul_of_nonneg_right _ he
      exact (mul_le_mul_of_nonneg_left ha hK).trans
        (mul_le_mul_of_nonneg_right (by linarith : K ≤ K + 1) hbase)
    _ = _ := by field_simp

/-- Conversion between the harmonic-analysis frequency and the Dirichlet height.
The slightly larger height interval costs only the fixed factor 2π. -/
theorem height_rescale {T : ℝ} (hT : 0 ≤ T) (N : ℕ) (b : ℕ → ℂ) :
    (∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) ≤
    (2 * Real.pi) * ∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N,
      b n * (Real.fourierChar (-(Real.log n * t)) : ℂ)‖ ^ 2 := by
  let k := 2 * Real.pi
  have hk : 0 < k := by dsimp [k]; positivity
  have hk1 : 1 ≤ k := by dsimp [k]; linarith [Real.pi_gt_three]
  let f := fun t : ℝ => ‖∑ n ∈ Finset.Icc 1 N, b n * (Real.fourierChar (-(Real.log n * t)) : ℂ)‖ ^ 2
  have hf : Continuous f := by dsimp [f]; fun_prop
  have hsmall : T / k ≤ T := (div_le_iff₀ hk).2 (by nlinarith)
  have hinc : Icc (-(T / k)) (T / k) ⊆ Icc (-T) T := Icc_subset_Icc (by linarith) hsmall
  have hpoly (t : ℝ) (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
      (n : ℂ) ^ (-(t : ℂ) * Complex.I) = (Real.fourierChar (-(Real.log n * (t / k))) : ℂ) := by
    have hn' : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hn'), ← Complex.natCast_log]
    rw [Real.fourierChar_apply]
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
constant times the sum of (n + Q²T) times the individual coefficient energies, retaining the weight q/φ(q). -/
theorem hybrid_multiplicative_large_sieve :
    ∃ C : ℝ, 0 < C ∧ ∀ N Q : ℕ, 1 ≤ Q → ∀ T : ℝ, 1 ≤ T → ∀ a : ℕ → ℂ,
      (∑ q ∈ Finset.Icc 1 Q, (q / q.totient : ℝ) *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ∫ t in Icc (-T) T, ‖∑ n ∈ Finset.Icc 1 N,
            a n * χ (n : ZMod q) * (n : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2) ≤
        C * ∑ n ∈ Finset.Icc 1 N, ((n : ℝ) + (Q : ℝ) ^ 2 * T) * ‖a n‖ ^ 2 := by
  obtain ⟨C, hC, h⟩ := hybrid_fourier
  refine ⟨(2 * Real.pi) * C, by positivity, ?_⟩
  intro N Q hQ T hT a
  have hk : 0 ≤ 2 * Real.pi := by positivity
  have h' := mul_le_mul_of_nonneg_left (h N Q hQ T hT a) hk
  rw [← mul_assoc] at h'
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
