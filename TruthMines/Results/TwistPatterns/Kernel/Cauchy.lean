-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/Kernel.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Kernel.PrimePowers
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section
noncomputable section

open Complex Filter Set Topology Metric LSeries ArithmeticFunction
open scoped ComplexConjugate LSeries.notation

namespace TruthMines.Results.TwistPatterns.Reflection

lemma LS_le_two {a : ℕ → ℂ} (ha : ∀ n, ‖a n‖ ≤ 1) {w : ℂ} (hw : 2 ≤ w.re) :
    ‖LSeries (fun n => a n * Λ n) w‖ ≤ ∑' n, ‖term (fun n => (Λ n : ℂ)) 2 n‖ := by
  have hsum2 : Summable fun n => ‖term (fun n => (Λ n : ℂ)) 2 n‖ :=
    (LSeriesSummable_vonMangoldt (by norm_num : 1 < (2 : ℂ).re)).norm
  have hle : ∀ n, ‖term (fun n => a n * Λ n) w n‖ ≤ ‖term (fun n => (Λ n : ℂ)) 2 n‖ := by
    intro n
    refine le_trans ?_ (norm_term_le_of_re_le_re _ (by simpa using hw) n)
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [term_of_ne_zero hn, term_of_ne_zero hn, norm_div, norm_div, norm_mul]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg _) (ha n)) (norm_nonneg _)
  have hsumw : Summable fun n => ‖term (fun n => a n * Λ n) w n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hsum2
  rw [LSeries]
  exact (norm_tsum_le_tsum_norm hsumw).trans (Summable.tsum_le_tsum hle hsumw hsum2)

lemma conj_npow (p : Nat.Primes) (u : ℂ) : conj ((p : ℂ) ^ (-conj u)) = (p : ℂ) ^ (-u) := by
  have harg : ((p : ℕ) : ℂ).arg ≠ Real.pi := by rw [natCast_arg]; exact Real.pi_ne_zero.symm
  rw [← map_neg, cpow_conj _ _ harg, conj_natCast, conj_conj]

lemma H_bar_of {ι : Type*} [DecidableEq ι] (X : Chars ι) (H : ι → ι → ℂ → ℂ)
    (hsum : ∀ i j u, 1 < u.re → H i j u =
      (∑' p : Nat.Primes, X.val i p * conj (X.val j p) * (Real.log p : ℂ) * (p : ℂ) ^ (-u)) -
        if i = j then 1 / (u - 1) else 0)
    (hholo : ∀ i j, DifferentiableOn ℂ (H i j) {u | 1 / 2 < u.re}) (i j : ι) {u : ℂ}
    (hu : 1 / 2 < u.re) : H (X.bar i) (X.bar j) (conj u) = conj (H i j u) := by
  set U : Set ℂ := {u | 1 / 2 < u.re}
  have hUo : IsOpen U := isOpen_lt continuous_const continuous_re
  have hF : DifferentiableOn ℂ (fun w => conj (H i j (conj w))) U := by
    intro w hw
    have hw' : conj w ∈ U := by simpa [U] using hw
    have h := (((hholo i j).differentiableAt (hUo.mem_nhds hw')).conj_conj)
    rw [conj_conj] at h
    exact h.differentiableWithinAt
  have hinj : X.bar i = X.bar j ↔ i = j :=
    ⟨fun h => by rw [← X.bar_bar i, h, X.bar_bar], fun h => by rw [h]⟩
  have heq : EqOn (fun w => conj (H i j (conj w))) (H (X.bar i) (X.bar j)) U := by
    refine (hF.analyticOnNhd hUo).eqOn_of_preconnected_of_eventuallyEq
      ((hholo _ _).analyticOnNhd hUo) (convex_halfSpace_re_gt (1 / 2)).isPreconnected (z₀ := 2)
      (by show (1 : ℝ) / 2 < (2 : ℂ).re; norm_num) ?_
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with w hw
    have hw' : 1 < (conj w).re := by simpa using hw
    show conj (H i j (conj w)) = H (X.bar i) (X.bar j) w
    rw [hsum _ _ _ hw', hsum _ _ _ hw, map_sub, conj_tsum]
    congr 1
    · refine tsum_congr fun p => ?_
      simp only [map_mul, conj_conj, conj_ofReal, X.val_bar, conj_npow]
    · by_cases h : i = j
      · simp [h]
      · simp [h, hinj]
  have h := heq (show conj u ∈ U by simpa [U] using hu)
  simp only [conj_conj] at h
  exact h.symm

lemma cl_nonneg {ρ A B : ℝ} (hρ : 0 < ρ) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    0 ≤ (1 + 1 / ρ) * (A + (A * Real.log (1 + ρ) + B) / Real.log 2) := by
  have h1 : 0 ≤ 1 + 1 / ρ := by have := one_div_pos.2 hρ; linarith
  have h2 : 0 ≤ A * Real.log (1 + ρ) + B :=
    add_nonneg (mul_nonneg hA (Real.log_nonneg (by linarith))) hB
  exact mul_nonneg h1 (add_nonneg hA (div_nonneg h2 (Real.log_pos (by norm_num)).le))

lemma cauchy_log {F : ℂ → ℂ} {σ₁ ρ A B K : ℝ} (hρ : 0 < ρ) (hσ₁ : 1 / 2 < σ₁)
    (hF : DifferentiableOn ℂ F {u | 1 / 2 < u.re}) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 1 ≤ K)
    (hH : ∀ w : ℂ, σ₁ ≤ w.re → ‖F w‖ ≤ A * Real.log (K * (2 + |w.im|)) + B) {u : ℂ}
    (hu : σ₁ + ρ ≤ u.re) :
    ‖F u‖ + ‖deriv F u‖ ≤
      (1 + 1 / ρ) * (A + (A * Real.log (1 + ρ) + B) / Real.log 2) *
        Real.log (K * (2 + |u.im|)) := by
  have hK0 : 0 < K := by linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set E := A * Real.log (1 + ρ) + B with hEdef
  have hE : 0 ≤ E := add_nonneg (mul_nonneg hA (Real.log_nonneg (by linarith))) hB
  set Bq := E / Real.log 2 with hBq
  set Lg := Real.log (K * (2 + |u.im|)) with hLg
  have hL : Real.log 2 ≤ Lg := Real.log_le_log (by norm_num)
    (by nlinarith [abs_nonneg u.im, mul_nonneg (sub_nonneg.2 hK) (abs_nonneg u.im)])
  have hEB : E ≤ Bq * Lg := by
    rw [hBq, div_mul_eq_mul_div, le_div_iff₀ hl2]
    exact mul_le_mul_of_nonneg_left hL hE
  have hsub : closedBall u ρ ⊆ {w : ℂ | 1 / 2 < w.re} := by
    intro w hw
    have h1 := Complex.abs_re_le_norm (w - u)
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [sub_re] at h1
    show 1 / 2 < w.re
    have := (abs_le.1 (h1.trans hw)).1
    linarith
  have hsph : ∀ w ∈ sphere u ρ, ‖F w‖ ≤ A * Lg + E := by
    intro w hw
    rw [mem_sphere, dist_eq_norm] at hw
    have h1 := Complex.abs_re_le_norm (w - u)
    have h2 := Complex.abs_im_le_norm (w - u)
    rw [sub_re, hw] at h1
    rw [sub_im, hw] at h2
    have hre : σ₁ ≤ w.re := by have := (abs_le.1 h1).1; linarith
    have him : |w.im| ≤ |u.im| + ρ := by
      have := abs_sub_abs_le_abs_sub w.im u.im
      linarith
    have hlog : Real.log (K * (2 + |w.im|)) ≤ Lg + Real.log (1 + ρ) := by
      rw [hLg, ← Real.log_mul (mul_pos hK0 (by positivity)).ne' (by linarith : (0 : ℝ) < 1 + ρ).ne']
      refine Real.log_le_log (mul_pos hK0 (by positivity)) ?_
      have : 2 + |w.im| ≤ (2 + |u.im|) * (1 + ρ) := by nlinarith [abs_nonneg u.im]
      calc K * (2 + |w.im|) ≤ K * ((2 + |u.im|) * (1 + ρ)) :=
            mul_le_mul_of_nonneg_left this hK0.le
        _ = K * (2 + |u.im|) * (1 + ρ) := by ring
    have := hH w hre
    have := mul_le_mul_of_nonneg_left hlog hA
    linarith
  have hd := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ (hF.diffContOnCl_ball hsub) hsph
  have h0 := hH u (by linarith)
  have hBE : B ≤ E := by
    have := mul_nonneg hA (Real.log_nonneg (show (1 : ℝ) ≤ 1 + ρ by linarith))
    linarith
  have h3 : (A * Lg + E) / ρ ≤ (A * Lg + Bq * Lg) / ρ :=
    div_le_div_of_nonneg_right (by linarith) hρ.le
  have e : (1 + 1 / ρ) * (A + Bq) * Lg = (A * Lg + Bq * Lg) + (A * Lg + Bq * Lg) / ρ := by
    field_simp
  rw [e]
  linarith


end TruthMines.Results.TwistPatterns.Reflection
