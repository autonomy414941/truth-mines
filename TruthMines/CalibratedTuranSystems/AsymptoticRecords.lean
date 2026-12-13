/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.CalibratedTuranSystems.FiniteBounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Asymptotic World Records for Calibrated Asymmetric Turán `(r + ρ, r)`-Systems

This module derives the universal asymptotic Turán density records `muStar ρ` for all `ρ ≥ 2`
from the finite closed-form bound `turanDensity_le_calibratedDensity`, proves strict
dominance over both Gao–Kuang–Pikhurko–Wang (`arXiv:2608.23967v1`, Aug 2026) and
Pikhurko (*Adv. Math.* **464**, 2025) for every `ρ ≥ 2`, establishes explicit rational
upper-bound records for `ρ ∈ {2, 3, 4, 5, 6}`, and sharpens the `exp(18 ρ^2 / r)` factor of
Liu–Pikhurko (*Electron. J. Combin.* **33**(1), 2026, #P1.4, Theorem 2(ii)) to
`exp((1 + ε) ρ^2 / r)` in the moderate growing-shift regime `ρ^2 / r = O(ln ρ)`.
-/

set_option autoImplicit false

namespace TruthMines.CalibratedTuranSystems

open scoped BigOperators
open Filter Topology
open TruthMines.Core.OrderStatisticTuran

noncomputable section

/-- Variational profile `Φ_ρ(w) = (2 + ρ ln w) (1 + 1 / w)^ρ` arising from
`calibratedDensity_lt_two_add_log_div` at aspect ratio `k₁ / k₂ ≈ w`. -/
def calibratedProfile (ρ : ℕ) (w : ℝ) : ℝ :=
  (2 + (ρ : ℝ) * Real.log w) * (1 + 1 / w) ^ ρ

private lemma exp_half_lt_two : Real.exp (1 / 2 : ℝ) < 2 := by
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 < 2 ^ 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  nlinarith [Real.exp_pos (1 / 2 : ℝ)]

private lemma calibrated_root_exists_unique (ρ : ℕ) (hρ : 2 ≤ ρ) :
    ∃! w : ℝ, (ρ : ℝ) < w ∧ Real.exp (w - 1) = w ^ ρ := by
  have hρR : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by linarith
  let h : ℝ → ℝ := fun w => w - 1 - (ρ : ℝ) * Real.log w
  have hh_cont : ContinuousOn h (Set.Icc (ρ : ℝ) (4 * (ρ : ℝ) ^ 2)) := by
    refine (continuous_id.sub continuous_const).continuousOn.sub ?_
    refine continuousOn_const.mul (Real.continuousOn_log.mono ?_)
    intro x hx
    exact ne_of_gt (lt_of_lt_of_le hρ_pos hx.1)
  have hh_lo : h (ρ : ℝ) < 0 := by
    dsimp only [h]
    rcases eq_or_lt_of_le hρ with rfl | hρ3
    · have hlog2 : (1 : ℝ) / 2 < Real.log 2 := by
        rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
        exact exp_half_lt_two
      push_cast
      linarith
    · have h3le : (3 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ3
      have h1_lt_log : 1 < Real.log (ρ : ℝ) := by
        rw [← Real.exp_lt_exp, Real.exp_log (by linarith)]
        exact lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h3le
      nlinarith
  have hh_hi : 0 < h (4 * (ρ : ℝ) ^ 2) := by
    dsimp only [h]
    have hlog_le : Real.log (2 * (ρ : ℝ)) ≤ 2 * (ρ : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    have hlog_sq : Real.log (4 * (ρ : ℝ) ^ 2) = 2 * Real.log (2 * (ρ : ℝ)) := by
      have h4 : (4 : ℝ) * (ρ : ℝ) ^ 2 = (2 * (ρ : ℝ)) ^ 2 := by ring
      rw [h4, Real.log_pow]
      norm_num
    rw [hlog_sq]
    nlinarith
  have hle_iv : (ρ : ℝ) ≤ 4 * (ρ : ℝ) ^ 2 := by nlinarith
  obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc hle_iv hh_cont ⟨le_of_lt hh_lo, le_of_lt hh_hi⟩
  have hw_gt : (ρ : ℝ) < w := by
    rcases eq_or_lt_of_le hw_mem.1 with rfl | hlt
    · exact absurd hw_eq (ne_of_lt hh_lo)
    · exact hlt
  have hh_strict : StrictMonoOn h (Set.Ici (ρ : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (ρ : ℝ)) ?_ ?_
    · refine (continuous_id.sub continuous_const).continuousOn.sub ?_
      refine continuousOn_const.mul (Real.continuousOn_log.mono ?_)
      intro x hx
      exact ne_of_gt (lt_of_lt_of_le hρ_pos hx)
    · intro x hx
      rw [interior_Ici] at hx
      have hx_pos : (0 : ℝ) < x := lt_trans hρ_pos hx
      have hderiv : HasDerivAt h (1 - (ρ : ℝ) / x) x := by
        have h1 : HasDerivAt (fun t : ℝ => t - 1) 1 x := (hasDerivAt_id x).sub_const 1
        have h2 : HasDerivAt (fun t : ℝ => (ρ : ℝ) * Real.log t) ((ρ : ℝ) * x⁻¹) x :=
          (Real.hasDerivAt_log (ne_of_gt hx_pos)).const_mul (ρ : ℝ)
        have hsub : HasDerivAt (fun t : ℝ => t - 1 - (ρ : ℝ) * Real.log t) (1 - (ρ : ℝ) * x⁻¹) x := by
          convert h1.sub h2 using 1
        simpa [h, div_eq_mul_inv] using hsub
      rw [hderiv.deriv]
      rw [sub_pos, div_lt_one hx_pos]
      exact hx
  have hw_exp : Real.exp (w - 1) = w ^ ρ := by
    have hw_pos : 0 < w := lt_trans hρ_pos hw_gt
    have : w - 1 = (ρ : ℝ) * Real.log w := sub_eq_zero.mp hw_eq
    rw [this, ← Real.rpow_natCast w ρ, Real.rpow_def_of_pos hw_pos, mul_comm]
  refine ⟨w, ⟨hw_gt, hw_exp⟩, ?_⟩
  intro w' ⟨hw'_gt, hw'_exp⟩
  have hw'_pos : 0 < w' := lt_trans hρ_pos hw'_gt
  have hw'_eq : h w' = 0 := by
    dsimp only [h]
    have hlog_eq : Real.log (Real.exp (w' - 1)) = Real.log (w' ^ ρ) := congrArg Real.log hw'_exp
    rw [Real.log_exp, Real.log_pow] at hlog_eq
    linarith
  have hw_eq0 : h w = 0 := hw_eq
  rcases lt_trichotomy w' w with hlt | heq | hgt
  · exact absurd (hh_strict (le_of_lt hw'_gt) (le_of_lt hw_gt) hlt) (by rw [hw'_eq, hw_eq0]; exact lt_irrefl 0)
  · exact heq
  · exact absurd (hh_strict (le_of_lt hw_gt) (le_of_lt hw'_gt) hgt) (by rw [hw'_eq, hw_eq0]; exact lt_irrefl 0)

/-- The calibrated asymptotic aspect-ratio root `w_ρ > ρ` solving `exp(w - 1) = w^ρ`. -/
def calibratedRoot (ρ : ℕ) : ℝ :=
  if hρ : 2 ≤ ρ then Classical.choose (calibrated_root_exists_unique ρ hρ) else 2

lemma calibratedRoot_gt {ρ : ℕ} (hρ : 2 ≤ ρ) : (ρ : ℝ) < calibratedRoot ρ := by
  unfold calibratedRoot; split_ifs
  exact (Classical.choose_spec (calibrated_root_exists_unique ρ hρ)).1.1

lemma calibratedRoot_pos {ρ : ℕ} (hρ : 2 ≤ ρ) : 0 < calibratedRoot ρ :=
  lt_trans (by exact_mod_cast (by omega : 0 < ρ)) (calibratedRoot_gt hρ)

lemma calibratedRoot_exp_eq {ρ : ℕ} (hρ : 2 ≤ ρ) :
    Real.exp (calibratedRoot ρ - 1) = (calibratedRoot ρ) ^ ρ := by
  unfold calibratedRoot; split_ifs
  exact (Classical.choose_spec (calibrated_root_exists_unique ρ hρ)).1.2

lemma calibratedRoot_log_eq {ρ : ℕ} (hρ : 2 ≤ ρ) :
    (ρ : ℝ) * Real.log (calibratedRoot ρ) = calibratedRoot ρ - 1 := by
  have h := congrArg Real.log (calibratedRoot_exp_eq hρ)
  rw [Real.log_exp, Real.log_pow] at h
  exact h.symm

/-- Universal calibrated Turán constant `μ_ρ^* = (w_ρ + 1)^(ρ + 1) / w_ρ^ρ` for `ρ ≥ 2`. -/
def muStar (ρ : ℕ) : ℝ :=
  (calibratedRoot ρ + 1) ^ (ρ + 1) / (calibratedRoot ρ) ^ ρ

lemma muStar_eq_calibratedProfile {ρ : ℕ} (hρ : 2 ≤ ρ) :
    muStar ρ = calibratedProfile ρ (calibratedRoot ρ) := by
  unfold muStar calibratedProfile
  have hw_pos : 0 < calibratedRoot ρ := calibratedRoot_pos hρ
  have hne : calibratedRoot ρ ≠ 0 := ne_of_gt hw_pos
  rw [calibratedRoot_log_eq hρ]
  have h1 : 2 + (calibratedRoot ρ - 1) = calibratedRoot ρ + 1 := by ring
  have h2 : 1 + 1 / calibratedRoot ρ = (calibratedRoot ρ + 1) / calibratedRoot ρ := by
    field_simp [hne]
  rw [h1, h2, div_pow, pow_succ', mul_div_assoc']

/-- Global optimality of `calibratedRoot ρ`: `muStar ρ ≤ calibratedProfile ρ w` for all `w ≥ 1`. -/
theorem muStar_le_calibratedProfile {ρ : ℕ} (hρ : 2 ≤ ρ) {w : ℝ} (hw : 1 ≤ w) :
    muStar ρ ≤ calibratedProfile ρ w := by
  rw [muStar_eq_calibratedProfile hρ]
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
  let w0 := calibratedRoot ρ
  have hw0_gt : (ρ : ℝ) < w0 := calibratedRoot_gt hρ
  have hw0_gt1 : 1 < w0 := lt_of_le_of_lt (by exact_mod_cast (by omega : 1 ≤ ρ)) hw0_gt
  have hderiv : ∀ x : ℝ, 0 < x →
      HasDerivAt (calibratedProfile ρ)
        (((ρ : ℝ) / x ^ 2) * (1 + 1 / x) ^ (ρ - 1) * (x - 1 - (ρ : ℝ) * Real.log x)) x := by
    intro x hx
    have h1 : HasDerivAt (fun t : ℝ => 2 + (ρ : ℝ) * Real.log t) ((ρ : ℝ) * x⁻¹) x := by
      simpa using ((Real.hasDerivAt_log (ne_of_gt hx)).const_mul (ρ : ℝ)).const_add 2
    have h2 : HasDerivAt (fun t : ℝ => (1 + 1 / t) ^ ρ)
        ((ρ : ℝ) * (1 + 1 / x) ^ (ρ - 1) * (-(x ^ 2)⁻¹)) x := by
      have hinv : HasDerivAt (fun t : ℝ => 1 + 1 / t) (-(x ^ 2)⁻¹) x := by
        simpa [one_div] using (hasDerivAt_inv (ne_of_gt hx)).const_add 1
      convert hinv.pow ρ using 1
    have hmul : HasDerivAt (calibratedProfile ρ)
        ((ρ : ℝ) * x⁻¹ * (1 + 1 / x) ^ ρ +
          (2 + (ρ : ℝ) * Real.log x) * ((ρ : ℝ) * (1 + 1 / x) ^ (ρ - 1) * -(x ^ 2)⁻¹)) x :=
      h1.mul h2
    convert hmul using 1
    have hpow : (1 + 1 / x) ^ ρ = (1 + 1 / x) ^ (ρ - 1) * (1 + 1 / x) := by
      have : ρ = (ρ - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [pow_succ]
    rw [hpow]
    field_simp [ne_of_gt hx]
    ring
  have hh_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt (fun t : ℝ => t - 1 - (ρ : ℝ) * Real.log t) (1 - (ρ : ℝ) / x) x := by
    intro x hx
    have h1 := (hasDerivAt_id x).sub_const 1
    have h2 := (Real.hasDerivAt_log (ne_of_gt hx)).const_mul (ρ : ℝ)
    have hsub : HasDerivAt (fun t : ℝ => t - 1 - (ρ : ℝ) * Real.log t) (1 - (ρ : ℝ) * x⁻¹) x := by
      convert h1.sub h2 using 1; all_goals (try ext t; simp)
    simpa [div_eq_mul_inv] using hsub
  have hh_cont : ContinuousOn (fun t : ℝ => t - 1 - (ρ : ℝ) * Real.log t) (Set.Ici 1) := by
    refine (continuous_id.sub continuous_const).continuousOn.sub ?_
    exact continuousOn_const.mul (Real.continuousOn_log.mono fun x hx => ne_of_gt (by linarith [Set.mem_Ici.mp hx]))
  have hh_neg_Ioo : ∀ x ∈ Set.Ioo 1 w0, x - 1 - (ρ : ℝ) * Real.log x ≤ 0 := by
    intro x hx
    by_cases hxp : x ≤ (ρ : ℝ)
    · have hanti : AntitoneOn (fun t : ℝ => t - 1 - (ρ : ℝ) * Real.log t) (Set.Icc 1 (ρ : ℝ)) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 1 (ρ : ℝ))
          (hh_cont.mono (fun t ht => by exact ht.1)) ?_ ?_
        · intro t ht; rw [interior_Icc] at ht
          exact (hh_deriv t (by linarith [ht.1])).differentiableAt.differentiableWithinAt
        intro t ht
        rw [interior_Icc] at ht
        have ht_pos : 0 < t := by linarith [ht.1]
        rw [(hh_deriv t ht_pos).deriv, sub_nonpos, le_div_iff₀ ht_pos]
        linarith [ht.2]
      have h10 : (1 : ℝ) - 1 - (ρ : ℝ) * Real.log 1 = 0 := by simp
      calc x - 1 - (ρ : ℝ) * Real.log x
          ≤ (1 : ℝ) - 1 - (ρ : ℝ) * Real.log 1 :=
            hanti ⟨by norm_num, by exact_mod_cast (by omega : 1 ≤ ρ)⟩ ⟨le_of_lt hx.1, hxp⟩ (le_of_lt hx.1)
        _ = 0 := h10
    · have hmono : MonotoneOn (fun t : ℝ => t - 1 - (ρ : ℝ) * Real.log t) (Set.Icc (ρ : ℝ) w0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc (ρ : ℝ) w0)
          (hh_cont.mono (fun t ht => by
            have h1ρ : (1 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ρ)
            exact le_trans h1ρ ht.1)) ?_ ?_
        · intro t ht; rw [interior_Icc] at ht
          exact (hh_deriv t (lt_trans hρ_pos ht.1)).differentiableAt.differentiableWithinAt
        intro t ht
        rw [interior_Icc] at ht
        have ht_pos : 0 < t := lt_trans hρ_pos ht.1
        rw [(hh_deriv t ht_pos).deriv, sub_nonneg, div_le_one ht_pos]
        exact le_of_lt ht.1
      have hw0_zero : w0 - 1 - (ρ : ℝ) * Real.log w0 = 0 := by
        dsimp only [w0]; rw [calibratedRoot_log_eq hρ]; ring
      calc x - 1 - (ρ : ℝ) * Real.log x
          ≤ w0 - 1 - (ρ : ℝ) * Real.log w0 :=
            hmono ⟨by linarith, le_of_lt hx.2⟩ ⟨le_of_lt hw0_gt, le_refl w0⟩ (le_of_lt hx.2)
        _ = 0 := hw0_zero
  have hh_pos_Ici : ∀ x ∈ Set.Ioi w0, 0 ≤ x - 1 - (ρ : ℝ) * Real.log x := by
    intro x hx
    have hmono : MonotoneOn (fun t : ℝ => t - 1 - (ρ : ℝ) * Real.log t) (Set.Ici w0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici w0)
        (hh_cont.mono (fun t ht => le_trans (le_of_lt hw0_gt1) ht)) ?_ ?_
      · intro t ht; rw [interior_Ici] at ht
        exact (hh_deriv t (lt_trans (calibratedRoot_pos hρ) ht)).differentiableAt.differentiableWithinAt
      intro t ht
      rw [interior_Ici] at ht
      have ht_pos : 0 < t := lt_trans (calibratedRoot_pos hρ) ht
      rw [(hh_deriv t ht_pos).deriv, sub_nonneg, div_le_one ht_pos]
      exact le_of_lt (lt_trans hw0_gt ht)
    have hw0_zero : w0 - 1 - (ρ : ℝ) * Real.log w0 = 0 := by
      dsimp only [w0]; rw [calibratedRoot_log_eq hρ]; ring
    calc 0 = w0 - 1 - (ρ : ℝ) * Real.log w0 := hw0_zero.symm
      _ ≤ x - 1 - (ρ : ℝ) * Real.log x := hmono Set.self_mem_Ici (Set.mem_Ici.mpr (le_of_lt hx)) (le_of_lt hx)
  have hf_cont : ContinuousOn (calibratedProfile ρ) (Set.Ici 1) := by
    refine (continuousOn_const.add (continuousOn_const.mul (Real.continuousOn_log.mono ?_))).mul ?_
    · intro x hx; exact ne_of_gt (by linarith [Set.mem_Ici.mp hx])
    · refine ContinuousOn.pow ?_ ρ
      refine continuousOn_const.add (continuousOn_const.div continuousOn_id ?_)
      intro x hx; exact ne_of_gt (by linarith [Set.mem_Ici.mp hx])
  rcases le_total w w0 with hw_le | hw_ge
  · have hanti : AntitoneOn (calibratedProfile ρ) (Set.Icc 1 w0) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 1 w0)
        (hf_cont.mono (fun x hx => hx.1)) ?_ ?_
      · intro x hx; rw [interior_Icc] at hx
        exact (hderiv x (by linarith [hx.1])).differentiableAt.differentiableWithinAt
      intro x hx
      rw [interior_Icc] at hx
      have hx_pos : 0 < x := by linarith [hx.1]
      rw [(hderiv x hx_pos).deriv]
      have hfac : 0 ≤ ((ρ : ℝ) / x ^ 2) * (1 + 1 / x) ^ (ρ - 1) := by positivity
      exact mul_nonpos_of_nonneg_of_nonpos hfac (hh_neg_Ioo x hx)
    exact hanti ⟨hw, hw_le⟩ ⟨le_of_lt hw0_gt1, le_refl w0⟩ hw_le
  · have hmono : MonotoneOn (calibratedProfile ρ) (Set.Ici w0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici w0)
        (hf_cont.mono (fun x hx => le_trans (le_of_lt hw0_gt1) hx)) ?_ ?_
      · intro x hx; rw [interior_Ici] at hx
        exact (hderiv x (lt_trans (calibratedRoot_pos hρ) hx)).differentiableAt.differentiableWithinAt
      intro x hx
      rw [interior_Ici] at hx
      have hx_pos : 0 < x := lt_trans (calibratedRoot_pos hρ) hx
      rw [(hderiv x hx_pos).deriv]
      have hfac : 0 ≤ ((ρ : ℝ) / x ^ 2) * (1 + 1 / x) ^ (ρ - 1) := by positivity
      exact mul_nonneg hfac (hh_pos_Ici x hx)
    exact hmono Set.self_mem_Ici hw_ge hw_ge

/-! ### Pikhurko (2025) Benchmark & Universal Strict Dominance -/

private lemma pikhurko_root_exists_unique (ρ : ℕ) (hρ : 1 ≤ ρ) :
    ∃! c : ℝ, 0 < c ∧ Real.exp c = (c + 1) ^ (ρ + 1) := by
  have hρR : (1 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  let h : ℝ → ℝ := fun c => c - ((ρ : ℝ) + 1) * Real.log (c + 1)
  have hh_cont : ContinuousOn h (Set.Icc (ρ : ℝ) (16 * ((ρ : ℝ) + 1) ^ 2)) := by
    refine continuousOn_id.sub (continuousOn_const.mul
      (Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const) ?_))
    intro x hx; exact ne_of_gt (by linarith [hx.1, hρR])
  have hh_lo : h (ρ : ℝ) < 0 := by
    dsimp only [h]
    have hexp : Real.exp ((ρ : ℝ) / ((ρ : ℝ) + 1)) < (ρ : ℝ) + 1 := by
      have hlt1 : (ρ : ℝ) / ((ρ : ℝ) + 1) < 1 := by
        rw [div_lt_one (by linarith)]; linarith
      have hexp1 : Real.exp ((ρ : ℝ) / ((ρ : ℝ) + 1)) < Real.exp 1 := Real.exp_lt_exp.mpr hlt1
      have h3 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      rcases eq_or_lt_of_le hρ with rfl | hρ2
      · norm_num
        exact exp_half_lt_two
      · have : (3 : ℝ) ≤ (ρ : ℝ) + 1 := by exact_mod_cast (by omega : 3 ≤ ρ + 1)
        linarith
    have hlog : (ρ : ℝ) / ((ρ : ℝ) + 1) < Real.log ((ρ : ℝ) + 1) := by
      rw [← Real.exp_lt_exp, Real.exp_log (by linarith)]
      exact hexp
    have hmul := mul_lt_mul_of_pos_left hlog (by linarith : (0 : ℝ) < (ρ : ℝ) + 1)
    rw [mul_div_cancel₀ _ (by linarith)] at hmul
    linarith
  have hh_hi : 0 < h (16 * ((ρ : ℝ) + 1) ^ 2) := by
    dsimp only [h]
    have hle_sub : 16 * ((ρ : ℝ) + 1) ^ 2 + 1 ≤ (5 * ((ρ : ℝ) + 1)) ^ 2 := by nlinarith
    have hlog1 : Real.log (16 * ((ρ : ℝ) + 1) ^ 2 + 1) ≤ Real.log ((5 * ((ρ : ℝ) + 1)) ^ 2) :=
      Real.log_le_log (by positivity) hle_sub
    have hlog2 : Real.log ((5 * ((ρ : ℝ) + 1)) ^ 2) = 2 * Real.log (5 * ((ρ : ℝ) + 1)) := by
      rw [Real.log_pow]; norm_num
    have hlog3 : Real.log (5 * ((ρ : ℝ) + 1)) ≤ 5 * ((ρ : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    nlinarith
  have hle_iv : (ρ : ℝ) ≤ 16 * ((ρ : ℝ) + 1) ^ 2 := by nlinarith
  obtain ⟨c, hc_mem, hc_eq⟩ := intermediate_value_Icc hle_iv hh_cont ⟨le_of_lt hh_lo, le_of_lt hh_hi⟩
  have hc_gt_ρ : (ρ : ℝ) < c := by
    rcases eq_or_lt_of_le hc_mem.1 with rfl | hlt
    · exact absurd hc_eq (ne_of_lt hh_lo)
    · exact hlt
  have hc_pos : 0 < c := lt_trans (by linarith) hc_gt_ρ
  have hh_deriv : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt h (1 - ((ρ : ℝ) + 1) / (x + 1)) x := by
    intro x hx
    have h1 := hasDerivAt_id x
    have h2 : HasDerivAt (fun t : ℝ => ((ρ : ℝ) + 1) * Real.log (t + 1))
        (((ρ : ℝ) + 1) * (x + 1)⁻¹) x := by
      have hlog := (Real.hasDerivAt_log (by linarith : x + 1 ≠ 0)).comp x ((hasDerivAt_id x).add_const 1)
      simpa using hlog.const_mul ((ρ : ℝ) + 1)
    have hsub : HasDerivAt (fun t : ℝ => t - ((ρ : ℝ) + 1) * Real.log (t + 1)) (1 - ((ρ : ℝ) + 1) * (x + 1)⁻¹) x := by
      convert h1.sub h2 using 1; all_goals (try ext t; simp)
    simpa [h, div_eq_mul_inv] using hsub
  have hh_anti : StrictAntiOn h (Set.Icc 0 (ρ : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (ρ : ℝ)) ?_ ?_
    · refine continuousOn_id.sub (continuousOn_const.mul
        (Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const) ?_))
      intro x hx; exact ne_of_gt (by linarith [hx.1])
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hh_deriv x (le_of_lt hx.1)).deriv, sub_neg, one_lt_div (by linarith [hx.1])]
      linarith [hx.2]
  have hh_mono : StrictMonoOn h (Set.Ici (ρ : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (ρ : ℝ)) ?_ ?_
    · refine continuousOn_id.sub (continuousOn_const.mul
        (Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const) ?_))
      intro x hx; exact ne_of_gt (by linarith [Set.mem_Ici.mp hx, hρR])
    · intro x hx
      rw [interior_Ici] at hx
      have hx_gt : (ρ : ℝ) < x := hx
      rw [(hh_deriv x (by linarith)).deriv, sub_pos, div_lt_one (by linarith)]
      linarith
  have hc_exp : Real.exp c = (c + 1) ^ (ρ + 1) := by
    have hce : c = ((ρ : ℝ) + 1) * Real.log (c + 1) := sub_eq_zero.mp hc_eq
    conv_lhs => rw [hce]
    rw [← Real.rpow_natCast (c + 1) (ρ + 1), Real.rpow_def_of_pos (by linarith)]
    push_cast; ring_nf
  refine ⟨c, ⟨hc_pos, hc_exp⟩, ?_⟩
  intro c' ⟨hc'_pos, hc'_exp⟩
  have hc'_eq : h c' = 0 := by
    dsimp only [h]
    have hlog := congrArg Real.log hc'_exp
    rw [Real.log_exp, Real.log_pow] at hlog
    push_cast at hlog
    linarith
  by_cases hc'_le : c' ≤ (ρ : ℝ)
  · have h0 : h 0 = 0 := by simp [h]
    exact absurd (hh_anti (Set.left_mem_Icc.mpr (by linarith)) ⟨le_of_lt hc'_pos, hc'_le⟩ hc'_pos)
      (by rw [h0, hc'_eq]; exact lt_irrefl 0)
  · have hc'_gt : (ρ : ℝ) < c' := lt_of_not_ge hc'_le
    rcases lt_trichotomy c' c with hlt | heq | hgt
    · exact absurd (hh_mono (le_of_lt hc'_gt) (le_of_lt hc_gt_ρ) hlt)
        (by rw [hc'_eq, hc_eq]; exact lt_irrefl 0)
    · exact heq
    · exact absurd (hh_mono (le_of_lt hc_gt_ρ) (le_of_lt hc'_gt) hgt)
        (by rw [hc'_eq, hc_eq]; exact lt_irrefl 0)

/-- Pikhurko's (2025) positive root `c_0(ρ) > 0` solving `exp(c) = (c + 1)^(ρ + 1)`. -/
def pikhurkoRoot (ρ : ℕ) : ℝ :=
  if hρ : 1 ≤ ρ then Classical.choose (pikhurko_root_exists_unique ρ hρ) else 1

lemma pikhurkoRoot_pos {ρ : ℕ} (hρ : 1 ≤ ρ) : 0 < pikhurkoRoot ρ := by
  unfold pikhurkoRoot; split_ifs
  exact (Classical.choose_spec (pikhurko_root_exists_unique ρ hρ)).1.1

lemma pikhurkoRoot_exp_eq {ρ : ℕ} (hρ : 1 ≤ ρ) :
    Real.exp (pikhurkoRoot ρ) = (pikhurkoRoot ρ + 1) ^ (ρ + 1) := by
  unfold pikhurkoRoot; split_ifs
  exact (Classical.choose_spec (pikhurko_root_exists_unique ρ hρ)).1.2

lemma pikhurkoRoot_gt {ρ : ℕ} (hρ : 1 ≤ ρ) : (ρ : ℝ) < pikhurkoRoot ρ := by
  have hc_pos := pikhurkoRoot_pos hρ
  have hρR : (1 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
  have hexp := pikhurkoRoot_exp_eq hρ
  by_contra hle
  push Not at hle
  let h : ℝ → ℝ := fun c => c - ((ρ : ℝ) + 1) * Real.log (c + 1)
  have hh_anti : StrictAntiOn h (Set.Icc 0 (ρ : ℝ)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 (ρ : ℝ)) ?_ ?_
    · refine continuousOn_id.sub (continuousOn_const.mul
        (Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const) ?_))
      intro x hx; exact ne_of_gt (by linarith [hx.1])
    · intro x hx
      rw [interior_Icc] at hx
      have hd : HasDerivAt h (1 - ((ρ : ℝ) + 1) / (x + 1)) x := by
        have h1 := hasDerivAt_id x
        have h2 : HasDerivAt (fun t : ℝ => ((ρ : ℝ) + 1) * Real.log (t + 1))
            (((ρ : ℝ) + 1) * (x + 1)⁻¹) x := by
          have hlog := (Real.hasDerivAt_log (by linarith [hx.1] : x + 1 ≠ 0)).comp x
            ((hasDerivAt_id x).add_const 1)
          simpa using hlog.const_mul ((ρ : ℝ) + 1)
        have hsub : HasDerivAt (fun t : ℝ => t - ((ρ : ℝ) + 1) * Real.log (t + 1)) (1 - ((ρ : ℝ) + 1) * (x + 1)⁻¹) x := by
          convert h1.sub h2 using 1; all_goals (try ext t; simp)
        simpa [h, div_eq_mul_inv] using hsub
      rw [hd.deriv, sub_neg, one_lt_div (by linarith [hx.1])]
      linarith [hx.2]
  have h0 : h 0 = 0 := by simp [h]
  have hc0 : h (pikhurkoRoot ρ) = 0 := by
    dsimp only [h]
    have hlog := congrArg Real.log hexp
    rw [Real.log_exp, Real.log_pow] at hlog
    push_cast at hlog; linarith
  have := hh_anti (Set.left_mem_Icc.mpr (by linarith)) ⟨le_of_lt hc_pos, hle⟩ hc_pos
  linarith

/-- Pikhurko's (2025, *Adv. Math.* **464**, Theorem 1.2) asymptotic Turán constant
`μ_ρ^{Pik} = (c_0 + 1)^(ρ + 1) / c_0^ρ`. -/
def muPikhurko (ρ : ℕ) : ℝ :=
  (pikhurkoRoot ρ + 1) ^ (ρ + 1) / (pikhurkoRoot ρ) ^ ρ

/-- Universal strict dominance over Pikhurko (*Adv. Math.* 2025) for **every** `ρ ≥ 2`:
`muStar ρ < muPikhurko ρ`. -/
theorem muStar_lt_pikhurko {ρ : ℕ} (hρ : 2 ≤ ρ) : muStar ρ < muPikhurko ρ := by
  have hρ1 : 1 ≤ ρ := by omega
  let w := calibratedRoot ρ
  let c := pikhurkoRoot ρ
  have hw_gt : (ρ : ℝ) < w := calibratedRoot_gt hρ
  have hc_gt : (ρ : ℝ) < c := pikhurkoRoot_gt hρ1
  have hw_pos : 0 < w := calibratedRoot_pos hρ
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
  have hw_lt_c : w < c := by
    have hexp_lt : Real.exp w < (w + 1) ^ (ρ + 1) := by
      conv_lhs => rw [show w = (w - 1) + 1 by ring, Real.exp_add, calibratedRoot_exp_eq hρ]
      have he1 : Real.exp 1 < w + 1 := by
        have h3 : (3 : ℝ) < w + 1 := by
          have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
          linarith
        exact lt_trans (lt_trans Real.exp_one_lt_d9 (by norm_num)) h3
      have hpow_gt : w ^ ρ < (w + 1) ^ ρ :=
        pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
      rw [pow_succ]
      exact mul_lt_mul' (le_of_lt hpow_gt) he1 (Real.exp_pos 1 |>.le) (pow_pos (by linarith : 0 < w + 1) ρ)
    have hlog_lt : w - ((ρ : ℝ) + 1) * Real.log (w + 1) < 0 := by
      have hlog := Real.log_lt_log (Real.exp_pos w) hexp_lt
      rw [Real.log_exp, Real.log_pow] at hlog
      push_cast at hlog
      linarith
    have hc_zero : c - ((ρ : ℝ) + 1) * Real.log (c + 1) = 0 := by
      have hlog := congrArg Real.log (pikhurkoRoot_exp_eq hρ1)
      rw [Real.log_exp, Real.log_pow] at hlog
      push_cast at hlog
      linarith
    have hmono : StrictMonoOn (fun t : ℝ => t - ((ρ : ℝ) + 1) * Real.log (t + 1)) (Set.Ici (ρ : ℝ)) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici (ρ : ℝ)) ?_ ?_
      · refine continuousOn_id.sub (continuousOn_const.mul
          (Real.continuousOn_log.comp (continuousOn_id.add continuousOn_const) ?_))
        intro x hx; exact ne_of_gt (by linarith [Set.mem_Ici.mp hx, hρ_pos])
      · intro x hx
        rw [interior_Ici] at hx
        have hx_gt : (ρ : ℝ) < x := hx
        have hd : HasDerivAt (fun t : ℝ => t - ((ρ : ℝ) + 1) * Real.log (t + 1))
            (1 - ((ρ : ℝ) + 1) / (x + 1)) x := by
          have h1 := hasDerivAt_id x
          have h2 : HasDerivAt (fun t : ℝ => ((ρ : ℝ) + 1) * Real.log (t + 1))
              (((ρ : ℝ) + 1) * (x + 1)⁻¹) x := by
            have hlog := (Real.hasDerivAt_log (by linarith : x + 1 ≠ 0)).comp x
              ((hasDerivAt_id x).add_const 1)
            simpa using hlog.const_mul ((ρ : ℝ) + 1)
          have hsub : HasDerivAt (fun t : ℝ => t - ((ρ : ℝ) + 1) * Real.log (t + 1)) (1 - ((ρ : ℝ) + 1) * (x + 1)⁻¹) x := by
            convert h1.sub h2 using 1; all_goals (try ext t; simp)
          simpa [div_eq_mul_inv] using hsub
        rw [hd.deriv, sub_pos, div_lt_one (by linarith)]
        linarith
    by_contra hge
    push Not at hge
    have := hmono (le_of_lt hc_gt) (le_of_lt hw_gt)
    rcases eq_or_lt_of_le hge with heq | hgt
    · rw [heq] at hc_zero; linarith
    · linarith [this hgt]
  have hg_mono : StrictMonoOn (fun x : ℝ => (x + 1) ^ (ρ + 1) / x ^ ρ) (Set.Ici (ρ : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici (ρ : ℝ)) ?_ ?_
    · refine ContinuousOn.div (ContinuousOn.pow (continuousOn_id.add continuousOn_const) (ρ + 1))
        (ContinuousOn.pow continuousOn_id ρ) ?_
      intro x hx; exact pow_ne_zero ρ (ne_of_gt (lt_of_lt_of_le hρ_pos hx))
    · intro x hx
      rw [interior_Ici] at hx
      have hx_pos : 0 < x := lt_trans hρ_pos hx
      have h1 : HasDerivAt (fun t : ℝ => (t + 1) ^ (ρ + 1))
          (((ρ + 1 : ℕ) : ℝ) * (x + 1) ^ ρ) x := by
        convert (((hasDerivAt_id x).add_const 1).pow (ρ + 1)) using 1
        · ext t; simp
        · push_cast; simp only [id_eq]; ring
      have h2 : HasDerivAt (fun t : ℝ => t ^ ρ) ((ρ : ℝ) * x ^ (ρ - 1)) x :=
        hasDerivAt_pow ρ x
      have hd := h1.div h2 (pow_ne_zero ρ (ne_of_gt hx_pos))
      have hfun : (fun x : ℝ => (x + 1) ^ (ρ + 1) / x ^ ρ) =
          (fun t : ℝ => (t + 1) ^ (ρ + 1)) / (fun t : ℝ => t ^ ρ) := rfl
      rw [hfun, hd.deriv]
      have hpow_x : x ^ ρ = x ^ (ρ - 1) * x := by
        have : ρ = (ρ - 1) + 1 := by omega
        conv_lhs => rw [this]; rw [pow_succ]
      have hnum_eq : ((ρ + 1 : ℕ) : ℝ) * (x + 1) ^ ρ * x ^ ρ -
            (x + 1) ^ (ρ + 1) * ((ρ : ℝ) * x ^ (ρ - 1)) =
          (x + 1) ^ ρ * x ^ (ρ - 1) * (x - (ρ : ℝ)) := by
        rw [hpow_x, pow_succ (x + 1) ρ]
        push_cast; ring
      rw [hnum_eq]
      exact div_pos (mul_pos (mul_pos (pow_pos (by linarith) ρ) (pow_pos hx_pos (ρ - 1)))
        (sub_pos.mpr hx)) (pow_pos (pow_pos hx_pos ρ) 2)
  exact hg_mono (le_of_lt hw_gt) (le_of_lt hc_gt) hw_lt_c

private lemma log_three_lt_23_20 : Real.log 3 < 23 / 20 := by
  rw [← Real.exp_lt_exp, Real.exp_log (by norm_num)]
  have hsum := Real.sum_le_exp_of_nonneg (x := (23 / 20 : ℝ)) (by norm_num) 5
  norm_num [Finset.sum_range_succ, Nat.factorial] at hsum
  linarith

/-- Universal strict dominance over Gao–Kuang–Pikhurko–Wang (`arXiv:2608.23967v1`, Aug 2026)
for **every** `ρ ≥ 2`: `muStar ρ < 2 ^ (ρ + 1)`. -/
theorem muStar_lt_gkpw {ρ : ℕ} (hρ : 2 ≤ ρ) : muStar ρ < (2 : ℝ) ^ (ρ + 1) := by
  have h1 := muStar_le_calibratedProfile hρ (w := 3) (by norm_num)
  have h2 : calibratedProfile ρ 3 < (2 + (23 / 20 : ℝ) * (ρ : ℝ)) * (4 / 3 : ℝ) ^ ρ := by
    unfold calibratedProfile
    have hlog := log_three_lt_23_20
    have hpos_ρ : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
    have hpow_pos : (0 : ℝ) < (1 + 1 / (3 : ℝ)) ^ ρ := by positivity
    rw [show (1 + 1 / (3 : ℝ) : ℝ) = 4 / 3 by norm_num] at hpow_pos ⊢
    exact mul_lt_mul_of_pos_right (by nlinarith) hpow_pos
  have h3 : (2 + (23 / 20 : ℝ) * (ρ : ℝ)) * (4 / 3 : ℝ) ^ ρ < (2 : ℝ) ^ (ρ + 1) := by
    have hbound : 2 + (23 / 20 : ℝ) * (ρ : ℝ) < 2 * (3 / 2 : ℝ) ^ ρ := by
      clear h1 h2
      induction ρ, hρ using Nat.le_induction with
      | base => norm_num
      | succ k hk ih =>
        push_cast
        have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        have hpow_ge : (9 / 4 : ℝ) ≤ (3 / 2 : ℝ) ^ k := by
          calc (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 := by norm_num
            _ ≤ (3 / 2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
        rw [pow_succ']
        linarith
    have hpos : (0 : ℝ) < (4 / 3 : ℝ) ^ ρ := by positivity
    have hmul := mul_lt_mul_of_pos_right hbound hpos
    have hpow_eq : 2 * (3 / 2 : ℝ) ^ ρ * (4 / 3 : ℝ) ^ ρ = (2 : ℝ) ^ (ρ + 1) := by
      rw [mul_assoc, ← mul_pow, show (3 / 2 : ℝ) * (4 / 3 : ℝ) = 2 by norm_num, pow_succ']
    linarith
  exact lt_of_le_of_lt h1 (lt_trans h2 h3)

/-! ### Explicit Rational World-Record Bounds for `ρ ∈ {2, 3, 4, 5, 6}` -/

private lemma log_lt_of_half_taylor {w u : ℝ} (hw : 0 < w) (hu : 0 ≤ u) (n : ℕ)
    (hsq : w < (∑ k ∈ Finset.range n, u ^ k / k.factorial) ^ 2) :
    Real.log w < 2 * u := by
  rw [← Real.exp_lt_exp, Real.exp_log hw, show 2 * u = u + u by ring, Real.exp_add]
  have hs := Real.sum_le_exp_of_nonneg hu n
  have hs_nn : 0 ≤ ∑ k ∈ Finset.range n, u ^ k / k.factorial :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc w < (∑ k ∈ Finset.range n, u ^ k / k.factorial) ^ 2 := hsq
    _ = (∑ k ∈ Finset.range n, u ^ k / k.factorial) *
          (∑ k ∈ Finset.range n, u ^ k / k.factorial) := sq _
    _ ≤ Real.exp u * Real.exp u := mul_le_mul hs hs hs_nn (Real.exp_pos u).le

theorem muStar_2_lt : muStar 2 < 931 / 125 := by
  have h1 := muStar_le_calibratedProfile (by omega : 2 ≤ 2) (w := 137 / 39) (by norm_num)
  have hlog : Real.log (137 / 39) < 31411 / 25000 := by
    have := log_lt_of_half_taylor (w := (137 / 39 : ℝ)) (u := 31411 / 50000)
      (by norm_num) (by norm_num) 7 (by
        norm_num [Finset.sum_range_succ, Nat.factorial])
    linarith
  unfold calibratedProfile at h1
  have hpow_pos : (0 : ℝ) < (1 + 1 / (137 / 39 : ℝ)) ^ 2 := by positivity
  have h2 : (2 + (2 : ℝ) * Real.log (137 / 39)) * (1 + 1 / (137 / 39 : ℝ)) ^ 2 < 931 / 125 := by
    have hlt := mul_lt_mul_of_pos_right (by linarith : 2 + (2 : ℝ) * Real.log (137 / 39) < 2 + 2 * (31411 / 25000)) hpow_pos
    norm_num at hlt ⊢
    linarith
  push_cast at h1
  exact lt_of_le_of_lt h1 h2

theorem muStar_3_lt : muStar 3 < 117 / 10 := by
  have h1 := muStar_le_calibratedProfile (by omega : 2 ≤ 3) (w := 1000 / 149) (by norm_num)
  have hlog : Real.log (1000 / 149) < 238 / 125 := by
    have := log_lt_of_half_taylor (w := (1000 / 149 : ℝ)) (u := 119 / 125)
      (by norm_num) (by norm_num) 7 (by
        norm_num [Finset.sum_range_succ, Nat.factorial])
    linarith
  unfold calibratedProfile at h1
  have hpow_pos : (0 : ℝ) < (1 + 1 / (1000 / 149 : ℝ)) ^ 3 := by positivity
  have h2 : (2 + (3 : ℝ) * Real.log (1000 / 149)) * (1 + 1 / (1000 / 149 : ℝ)) ^ 3 < 117 / 10 := by
    have hlt := mul_lt_mul_of_pos_right (by linarith : 2 + (3 : ℝ) * Real.log (1000 / 149) < 2 + 3 * (238 / 125)) hpow_pos
    norm_num at hlt ⊢
    linarith
  push_cast at h1
  exact lt_of_le_of_lt h1 h2

theorem muStar_4_lt : muStar 4 < 821 / 50 := by
  have h1 := muStar_le_calibratedProfile (by omega : 2 ≤ 4) (w := 776 / 75) (by norm_num)
  have hlog : Real.log (776 / 75) < 23369 / 10000 := by
    have := log_lt_of_half_taylor (w := (776 / 75 : ℝ)) (u := 23369 / 20000)
      (by norm_num) (by norm_num) 8 (by
        norm_num [Finset.sum_range_succ, Nat.factorial])
    linarith
  unfold calibratedProfile at h1
  have hpow_pos : (0 : ℝ) < (1 + 1 / (776 / 75 : ℝ)) ^ 4 := by positivity
  have h2 : (2 + (4 : ℝ) * Real.log (776 / 75)) * (1 + 1 / (776 / 75 : ℝ)) ^ 4 < 821 / 50 := by
    have hlt := mul_lt_mul_of_pos_right (by linarith : 2 + (4 : ℝ) * Real.log (776 / 75) < 2 + 4 * (23369 / 10000)) hpow_pos
    norm_num at hlt ⊢
    linarith
  push_cast at h1
  exact lt_of_le_of_lt h1 h2

theorem muStar_5_lt : muStar 5 < 1073 / 50 := by
  have h1 := muStar_le_calibratedProfile (by omega : 2 ≤ 5) (w := 2131 / 149) (by norm_num)
  have hlog : Real.log (2131 / 149) < 26609 / 10000 := by
    have := log_lt_of_half_taylor (w := (2131 / 149 : ℝ)) (u := 26609 / 20000)
      (by norm_num) (by norm_num) 8 (by
        norm_num [Finset.sum_range_succ, Nat.factorial])
    linarith
  unfold calibratedProfile at h1
  have hpow_pos : (0 : ℝ) < (1 + 1 / (2131 / 149 : ℝ)) ^ 5 := by positivity
  have h2 : (2 + (5 : ℝ) * Real.log (2131 / 149)) * (1 + 1 / (2131 / 149 : ℝ)) ^ 5 < 1073 / 50 := by
    have hlt := mul_lt_mul_of_pos_right (by linarith : 2 + (5 : ℝ) * Real.log (2131 / 149) < 2 + 5 * (26609 / 10000)) hpow_pos
    norm_num at hlt ⊢
    linarith
  push_cast at h1
  exact lt_of_le_of_lt h1 h2

theorem muStar_6_lt : muStar 6 < 669 / 25 := by
  have h1 := muStar_le_calibratedProfile (by omega : 2 ≤ 6) (w := 944 / 51) (by norm_num)
  have hlog : Real.log (944 / 51) < 5837 / 2000 := by
    have := log_lt_of_half_taylor (w := (944 / 51 : ℝ)) (u := 5837 / 4000)
      (by norm_num) (by norm_num) 9 (by
        norm_num [Finset.sum_range_succ, Nat.factorial])
    linarith
  unfold calibratedProfile at h1
  have hpow_pos : (0 : ℝ) < (1 + 1 / (944 / 51 : ℝ)) ^ 6 := by positivity
  have h2 : (2 + (6 : ℝ) * Real.log (944 / 51)) * (1 + 1 / (944 / 51 : ℝ)) ^ 6 < 669 / 25 := by
    have hlt := mul_lt_mul_of_pos_right (by linarith : 2 + (6 : ℝ) * Real.log (944 / 51) < 2 + 6 * (5837 / 2000)) hpow_pos
    norm_num at hlt ⊢
    linarith
  push_cast at h1
  exact lt_of_le_of_lt h1 h2

/-! ### Asymptotic Turán Density Bounds via Binomial Ratio Estimates -/

private lemma choose_lt_choose_of_lt {a b ρ : ℕ} (hρ : 1 ≤ ρ) (hρa : ρ ≤ a) (hab : a < b) :
    a.choose ρ < b.choose ρ := by
  have h1 : a.choose ρ < (a + 1).choose ρ := by
    have hρ_eq : ρ = (ρ - 1) + 1 := by omega
    rw [hρ_eq, Nat.choose_succ_succ]
    simp only [Nat.succ_eq_add_one]
    have hpos : 0 < a.choose (ρ - 1) := Nat.choose_pos (by omega)
    omega
  exact lt_of_lt_of_le h1 (Nat.choose_le_choose ρ (by omega))

private lemma choose_ratio_prod_eq {a b ρ : ℕ} (hρa : ρ ≤ a) (hρb : ρ ≤ b) :
    ((a.choose ρ : ℝ) / (b.choose ρ : ℝ)) =
      ∏ i ∈ Finset.range ρ, (((a : ℝ) - (i : ℝ)) / ((b : ℝ) - (i : ℝ))) := by
  have hfac_pos : (0 : ℝ) < (Nat.factorial ρ : ℝ) := by exact_mod_cast Nat.factorial_pos ρ
  have hdesc : ∀ x : ℕ, ρ ≤ x → (x.choose ρ : ℝ) * (Nat.factorial ρ : ℝ) =
      ∏ i ∈ Finset.range ρ, ((x : ℝ) - (i : ℝ)) := by
    intro x hρx
    have hnat : x.choose ρ * Nat.factorial ρ = x.descFactorial ρ := by
      rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
    have hcast : ((x.choose ρ * Nat.factorial ρ : ℕ) : ℝ) = (x.descFactorial ρ : ℝ) :=
      congrArg Nat.cast hnat
    rw [Nat.cast_mul, Nat.descFactorial_eq_prod_range] at hcast
    push_cast at hcast
    refine hcast.trans (Finset.prod_congr rfl fun i hi => ?_)
    have hi_lt : i < ρ := Finset.mem_range.mp hi
    rw [Nat.cast_sub (by omega)]
  rw [← mul_div_mul_right _ _ (ne_of_gt hfac_pos), hdesc a hρa, hdesc b hρb, Finset.prod_div_distrib]

private lemma prod_range_le_prod_range {n : ℕ} {f g : ℕ → ℝ}
    (h : ∀ i < n, 0 ≤ f i ∧ f i ≤ g i) :
    ∏ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, g i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have hn := h n (Nat.lt_succ_self n)
    have hnn : 0 ≤ ∏ i ∈ Finset.range n, f i :=
      Finset.prod_nonneg fun i hi => (h i (Nat.lt_succ_of_lt (Finset.mem_range.mp hi))).1
    have hle := ih fun i hi => h i (Nat.lt_succ_of_lt hi)
    exact mul_le_mul hle hn.2 hn.1 (hnn.trans hle)

private lemma choose_ratio_le_pow {a b ρ : ℕ} (hρ : ρ ≤ b) (hab : b ≤ a) :
    ((a.choose ρ : ℝ) / (b.choose ρ : ℝ)) ≤ ((a : ℝ) / (b - (ρ : ℝ) + 1)) ^ ρ := by
  rw [choose_ratio_prod_eq (by omega) hρ]
  have hconst : ((a : ℝ) / ((b : ℝ) - (ρ : ℝ) + 1)) ^ ρ =
      ∏ _i ∈ Finset.range ρ, ((a : ℝ) / ((b : ℝ) - (ρ : ℝ) + 1)) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hconst]
  refine prod_range_le_prod_range fun i hi_lt => ?_
  have hbi_pos : (0 : ℝ) < (b : ℝ) - (i : ℝ) := by
    have : (i : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : i < b)
    linarith
  have hai_nn : (0 : ℝ) ≤ (a : ℝ) - (i : ℝ) := by
    have : (i : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : i ≤ a)
    linarith
  have hbr_pos : (0 : ℝ) < (b : ℝ) - (ρ : ℝ) + 1 := by
    have : (ρ : ℝ) ≤ (b : ℝ) := by exact_mod_cast hρ
    linarith
  have hbr_le_bi : (b : ℝ) - (ρ : ℝ) + 1 ≤ (b : ℝ) - (i : ℝ) := by
    have : (i : ℝ) + 1 ≤ (ρ : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ ρ)
    linarith
  exact ⟨div_nonneg hai_nn hbi_pos.le, div_le_div₀ (by positivity) (by linarith : (a : ℝ) - (i : ℝ) ≤ (a : ℝ)) hbr_pos hbr_le_bi⟩

private lemma choose_ratio_ge_pow {a b ρ : ℕ} (hρ : ρ ≤ b) (hab : b ≤ a) :
    ((a - (ρ : ℝ) + 1) / (b : ℝ)) ^ ρ ≤ (a.choose ρ : ℝ) / (b.choose ρ : ℝ) := by
  rw [choose_ratio_prod_eq (by omega) hρ]
  have hconst : (((a : ℝ) - (ρ : ℝ) + 1) / (b : ℝ)) ^ ρ =
      ∏ _i ∈ Finset.range ρ, (((a : ℝ) - (ρ : ℝ) + 1) / (b : ℝ)) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hconst]
  refine prod_range_le_prod_range fun i hi_lt => ?_
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hbi_pos : (0 : ℝ) < (b : ℝ) - (i : ℝ) := by
    have : (i : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : i < b)
    linarith
  have har_nn : (0 : ℝ) ≤ (a : ℝ) - (ρ : ℝ) + 1 := by
    have : (ρ : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : ρ ≤ a)
    linarith
  have har_le_ai : (a : ℝ) - (ρ : ℝ) + 1 ≤ (a : ℝ) - (i : ℝ) := by
    have : (i : ℝ) + 1 ≤ (ρ : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ ρ)
    linarith
  exact ⟨div_nonneg har_nn hb_pos.le, div_le_div₀ (har_nn.trans har_le_ai) har_le_ai hbi_pos (by linarith : (b : ℝ) - (i : ℝ) ≤ (b : ℝ))⟩

/-- Eventually in `r`, there exist valid split parameters `(k₁, k₂)` whose calibrated density
is within `ε` of `muStar ρ / C(r + ρ, ρ)`. -/
private lemma calibrated_muStar_eventually {ρ : ℕ} (hρ : 2 ≤ ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∃ k₁ k₂ : ℕ,
      ρ ≤ k₂ ∧ k₂ ≤ k₁ ∧ k₁ ≤ r ∧ k₁ + k₂ ≤ r + ρ ∧
      ((r + ρ).choose ρ : ℝ) * calibratedDensity (k₁.choose ρ) (k₂.choose ρ) ≤ muStar ρ + ε := by
  let w := calibratedRoot ρ
  have hw_gt : (ρ : ℝ) < w := calibratedRoot_gt hρ
  have hw_pos : 0 < w := calibratedRoot_pos hρ
  let k₂ : ℕ → ℕ := fun r => Nat.floor (((r + ρ : ℕ) : ℝ) / (w + 1))
  let k₁ : ℕ → ℕ := fun r => (r + ρ) - k₂ r
  have hk₂_tendsto : Tendsto (fun r : ℕ => (k₂ r : ℝ) / (r : ℝ)) atTop (𝓝 (1 / (w + 1))) := by
    have hdiv : Tendsto (fun r : ℕ => (((r + ρ : ℕ) : ℝ) / (w + 1)) / (r : ℝ)) atTop (𝓝 (1 / (w + 1))) := by
      have h1 : ∀ᶠ r : ℕ in atTop,
          (((r + ρ : ℕ) : ℝ) / (w + 1)) / (r : ℝ) = (1 + (ρ : ℝ) / (r : ℝ)) / (w + 1) := by
        filter_upwards [eventually_ge_atTop 1] with r hr
        have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
        push_cast
        field_simp [hr_ne, (by linarith : w + 1 ≠ 0)]
      refine Tendsto.congr' (by filter_upwards [h1] with r hr; exact hr.symm) ?_
      have hzero : Tendsto (fun r : ℕ => (ρ : ℝ) / (r : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add hzero).div_const (w + 1)
    have hdiff : Tendsto (fun r : ℕ => (k₂ r : ℝ) / (r : ℝ) - (((r + ρ : ℕ) : ℝ) / (w + 1)) / (r : ℝ))
        atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
        (f := fun r : ℕ => ‖(k₂ r : ℝ) / (r : ℝ) - (((r + ρ : ℕ) : ℝ) / (w + 1)) / (r : ℝ)‖)
        (g := fun r : ℕ => (1 : ℝ) / (r : ℝ))
        ?_ ?_ ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop))
      · filter_upwards with r; exact norm_nonneg _
      · filter_upwards [eventually_ge_atTop 1] with r hr
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
        dsimp only [k₂]
        have hfl := Nat.floor_le (by positivity : 0 ≤ ((r + ρ : ℕ) : ℝ) / (w + 1))
        have hlt := Nat.lt_floor_add_one (((r + ρ : ℕ) : ℝ) / (w + 1))
        have h1 : (((r + ρ : ℕ) : ℝ) / (w + 1) - 1) / (r : ℝ) ≤ (k₂ r : ℝ) / (r : ℝ) :=
          div_le_div_of_nonneg_right (by linarith) (le_of_lt hr_pos)
        have h2 : (k₂ r : ℝ) / (r : ℝ) ≤ (((r + ρ : ℕ) : ℝ) / (w + 1)) / (r : ℝ) :=
          div_le_div_of_nonneg_right hfl (le_of_lt hr_pos)
        rw [sub_div] at h1
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [div_pos one_pos hr_pos]
    simpa using hdiff.add hdiv
  have hk₁_tendsto : Tendsto (fun r : ℕ => (k₁ r : ℝ) / (r : ℝ)) atTop (𝓝 (w / (w + 1))) := by
    have h_ev : ∀ᶠ r : ℕ in atTop,
        (k₁ r : ℝ) / (r : ℝ) = (1 + (ρ : ℝ) / (r : ℝ)) - (k₂ r : ℝ) / (r : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with r hr
      have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      have hle : k₂ r ≤ r + ρ := by
        dsimp only [k₂]
        have hle1 : ((r + ρ : ℕ) : ℝ) / (w + 1) ≤ ((r + ρ : ℕ) : ℝ) :=
          div_le_self (by positivity) (by linarith)
        exact_mod_cast (Nat.floor_le_of_le hle1)
      dsimp only [k₁]
      rw [Nat.cast_sub hle]
      push_cast
      field_simp [hr_ne]
    refine Tendsto.congr' (by filter_upwards [h_ev] with r hr; exact hr.symm) ?_
    have hzero : Tendsto (fun r : ℕ => (ρ : ℝ) / (r : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hsub := ((tendsto_const_nhds (x := (1 : ℝ))).add hzero).sub hk₂_tendsto
    convert hsub using 2
    field_simp [(by linarith : w + 1 ≠ 0)]
    ring
  -- Now bound `((r + ρ).choose ρ) * calibratedDensity (k₁ r .choose ρ) (k₂ r .choose ρ)`
  have hlog_tendsto : Tendsto (fun r : ℕ =>
      Real.log ((k₁ r : ℝ) / ((k₂ r : ℝ) - (ρ : ℝ) + 1))) atTop (𝓝 (Real.log w)) := by
    have hq_tendsto : Tendsto (fun r : ℕ => (k₁ r : ℝ) / ((k₂ r : ℝ) - (ρ : ℝ) + 1)) atTop (𝓝 w) := by
      have hden_tendsto : Tendsto (fun r : ℕ => ((k₂ r : ℝ) - (ρ : ℝ) + 1) / (r : ℝ)) atTop (𝓝 (1 / (w + 1))) := by
        have hzero : Tendsto (fun r : ℕ => (-(ρ : ℝ) + 1) / (r : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h_eq : ∀ᶠ r : ℕ in atTop,
            ((k₂ r : ℝ) - (ρ : ℝ) + 1) / (r : ℝ) = (k₂ r : ℝ) / (r : ℝ) + (-(ρ : ℝ) + 1) / (r : ℝ) := by
          filter_upwards with r; ring
        refine Tendsto.congr' (by filter_upwards [h_eq] with r hr; exact hr.symm) ?_
        simpa using hk₂_tendsto.add hzero
      have h_eq : ∀ᶠ r : ℕ in atTop,
          (k₁ r : ℝ) / ((k₂ r : ℝ) - (ρ : ℝ) + 1) =
            ((k₁ r : ℝ) / (r : ℝ)) / (((k₂ r : ℝ) - (ρ : ℝ) + 1) / (r : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with r hr
        have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
        field_simp [hr_ne]
      refine Tendsto.congr' (by filter_upwards [h_eq] with r hr; exact hr.symm) ?_
      have hdiv := hk₁_tendsto.div hden_tendsto (ne_of_gt (by positivity : 0 < 1 / (w + 1)))
      convert hdiv using 2
      field_simp [(by linarith : w + 1 ≠ 0)]
    exact (Real.continuousAt_log (ne_of_gt hw_pos)).tendsto.comp hq_tendsto
  have houter_tendsto : Tendsto (fun r : ℕ =>
      (((r + ρ : ℕ) : ℝ) / ((k₁ r : ℝ) - (ρ : ℝ) + 1)) ^ ρ) atTop (𝓝 ((1 + 1 / w) ^ ρ)) := by
    have hbase : Tendsto (fun r : ℕ => ((r + ρ : ℕ) : ℝ) / ((k₁ r : ℝ) - (ρ : ℝ) + 1))
        atTop (𝓝 (1 + 1 / w)) := by
      have hnum : Tendsto (fun r : ℕ => ((r + ρ : ℕ) : ℝ) / (r : ℝ)) atTop (𝓝 1) := by
        have h_eq : ∀ᶠ r : ℕ in atTop, ((r + ρ : ℕ) : ℝ) / (r : ℝ) = 1 + (ρ : ℝ) / (r : ℝ) := by
          filter_upwards [eventually_ge_atTop 1] with r hr
          have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
          push_cast; field_simp [hr_ne]
        refine Tendsto.congr' (by filter_upwards [h_eq] with r hr; exact hr.symm) ?_
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
      have hden : Tendsto (fun r : ℕ => ((k₁ r : ℝ) - (ρ : ℝ) + 1) / (r : ℝ)) atTop (𝓝 (w / (w + 1))) := by
        have hzero : Tendsto (fun r : ℕ => (-(ρ : ℝ) + 1) / (r : ℝ)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h_eq : ∀ᶠ r : ℕ in atTop,
            ((k₁ r : ℝ) - (ρ : ℝ) + 1) / (r : ℝ) = (k₁ r : ℝ) / (r : ℝ) + (-(ρ : ℝ) + 1) / (r : ℝ) := by
          filter_upwards with r; ring
        refine Tendsto.congr' (by filter_upwards [h_eq] with r hr; exact hr.symm) ?_
        simpa using hk₁_tendsto.add hzero
      have h_eq : ∀ᶠ r : ℕ in atTop,
          ((r + ρ : ℕ) : ℝ) / ((k₁ r : ℝ) - (ρ : ℝ) + 1) =
            (((r + ρ : ℕ) : ℝ) / (r : ℝ)) / (((k₁ r : ℝ) - (ρ : ℝ) + 1) / (r : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with r hr
        have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
        field_simp [hr_ne]
      refine Tendsto.congr' (by filter_upwards [h_eq] with r hr; exact hr.symm) ?_
      have hdiv := hnum.div hden (ne_of_gt (div_pos hw_pos (by linarith : 0 < w + 1)))
      convert hdiv using 2
      field_simp [ne_of_gt hw_pos, (by linarith : w + 1 ≠ 0)]
    exact hbase.pow ρ
  have hprod_tendsto : Tendsto (fun r : ℕ =>
      (2 + (ρ : ℝ) * Real.log ((k₁ r : ℝ) / ((k₂ r : ℝ) - (ρ : ℝ) + 1))) *
        (((r + ρ : ℕ) : ℝ) / ((k₁ r : ℝ) - (ρ : ℝ) + 1)) ^ ρ)
      atTop (𝓝 (muStar ρ)) := by
    have hlim := (((tendsto_const_nhds (x := (2 : ℝ))).add ((tendsto_const_nhds (x := (ρ : ℝ))).mul hlog_tendsto)).mul houter_tendsto)
    convert hlim using 2
    rw [muStar_eq_calibratedProfile hρ]
    rfl
  have hev_bound := (hprod_tendsto.eventually (eventually_le_nhds (by linarith : muStar ρ < muStar ρ + ε)))
  have hev_k2 : ∀ᶠ r : ℕ in atTop, 1 / (2 * (w + 1)) < (k₂ r : ℝ) / (r : ℝ) :=
    hk₂_tendsto.eventually (eventually_gt_nhds (div_lt_div_of_pos_left one_pos (by positivity) (by linarith : w + 1 < 2 * (w + 1))))
  have hev_k1 : ∀ᶠ r : ℕ in atTop, 1 / (2 * (w + 1)) < (k₁ r : ℝ) / (r : ℝ) :=
    hk₁_tendsto.eventually (eventually_gt_nhds (by
      have : 1 < w := by
        have : (2 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ
        linarith
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith))
  have hev_r : ∀ᶠ r : ℕ in atTop, 2 * (ρ : ℝ) * (w + 1) + 4 * (w + 1) < (r : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  have hev_all : ∀ᶠ r : ℕ in atTop, ∃ k₁' k₂' : ℕ,
      ρ ≤ k₂' ∧ k₂' ≤ k₁' ∧ k₁' ≤ r ∧ k₁' + k₂' ≤ r + ρ ∧
      ((r + ρ).choose ρ : ℝ) * calibratedDensity (k₁'.choose ρ) (k₂'.choose ρ) ≤ muStar ρ + ε := by
    filter_upwards [hev_bound, hev_k2, hev_k1, hev_r, eventually_ge_atTop (ρ + 1)] with r hr_eps hk2_gt hk1_gt hr_big hr_ge
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
    have hk2_ge_ρ : ρ + 2 ≤ k₂ r := by
      have : (ρ + 2 : ℝ) < (k₂ r : ℝ) := by
        have h1 : (r : ℝ) / (2 * (w + 1)) < (k₂ r : ℝ) := by
          rw [div_lt_iff₀ (by positivity)]
          rw [lt_div_iff₀ hr_pos, one_div, inv_mul_lt_iff₀ (by positivity)] at hk2_gt
          linarith
        have h2 : (ρ + 2 : ℝ) < (r : ℝ) / (2 * (w + 1)) := by
          rw [lt_div_iff₀ (by positivity)]
          linarith
        linarith
      exact_mod_cast (by linarith : (ρ + 2 : ℝ) ≤ (k₂ r : ℝ))
    have hk1_gt_k2 : k₂ r < k₁ r := by
      have hk2_le_div : (k₂ r : ℝ) ≤ ((r + ρ : ℕ) : ℝ) / (w + 1) :=
        Nat.floor_le (by positivity)
      have hk1_eq : (k₁ r : ℝ) = ((r + ρ : ℕ) : ℝ) - (k₂ r : ℝ) := by
        dsimp only [k₁]
        rw [Nat.cast_sub (by
          have : ((r + ρ : ℕ) : ℝ) / (w + 1) ≤ (r + ρ : ℕ) :=
            div_le_self (by positivity) (by linarith)
          exact_mod_cast (Nat.floor_le_of_le this))]
      have hw2 : (2 : ℝ) < w := lt_of_le_of_lt (by exact_mod_cast hρ) hw_gt
      have h2div : 2 * (((r + ρ : ℕ) : ℝ) / (w + 1)) < ((r + ρ : ℕ) : ℝ) := by
        have hpos : (0 : ℝ) < ((r + ρ : ℕ) : ℝ) := by positivity
        calc 2 * (((r + ρ : ℕ) : ℝ) / (w + 1))
            = (2 * ((r + ρ : ℕ) : ℝ)) / (w + 1) := by ring
          _ < ((r + ρ : ℕ) : ℝ) := by
              rw [div_lt_iff₀ (by positivity)]
              nlinarith
      have : (k₂ r : ℝ) < (k₁ r : ℝ) := by linarith
      exact_mod_cast this
    have hk1_le_r : k₁ r ≤ r := by dsimp only [k₁]; omega
    have hsum : k₁ r + k₂ r ≤ r + ρ := by dsimp only [k₁]; omega
    have hN₂_pos : 0 < (k₂ r).choose ρ := Nat.choose_pos (by omega)
    have hN₁_ge2 : 2 ≤ (k₁ r).choose ρ := by
      have hlt := choose_lt_choose_of_lt (by omega : 1 ≤ ρ) (by omega : ρ ≤ k₂ r) hk1_gt_k2
      omega
    have hcd := calibratedDensity_lt_two_add_log_div (N₁ := (k₁ r).choose ρ) (N₂ := (k₂ r).choose ρ)
      hN₂_pos (le_of_lt (choose_lt_choose_of_lt (by omega : 1 ≤ ρ) (by omega : ρ ≤ k₂ r) hk1_gt_k2)) hN₁_ge2
    have hN₁_pos : (0 : ℝ) < ((k₁ r).choose ρ : ℝ) := by exact_mod_cast (by omega : 0 < (k₁ r).choose ρ)
    have hratio1 : ((k₁ r).choose ρ : ℝ) / ((k₂ r).choose ρ : ℝ) ≤
        ((k₁ r : ℝ) / ((k₂ r : ℝ) - (ρ : ℝ) + 1)) ^ ρ :=
      choose_ratio_le_pow (by omega) (le_of_lt hk1_gt_k2)
    have hlog1 : Real.log (((k₁ r).choose ρ : ℝ) / ((k₂ r).choose ρ : ℝ)) ≤
        (ρ : ℝ) * Real.log ((k₁ r : ℝ) / ((k₂ r : ℝ) - (ρ : ℝ) + 1)) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by positivity) hratio1
    have hratio2 : ((r + ρ).choose ρ : ℝ) / ((k₁ r).choose ρ : ℝ) ≤
        (((r + ρ : ℕ) : ℝ) / ((k₁ r : ℝ) - (ρ : ℝ) + 1)) ^ ρ :=
      choose_ratio_le_pow (by omega) (by omega)
    have hcd_le : calibratedDensity ((k₁ r).choose ρ) ((k₂ r).choose ρ) ≤
        (2 + (ρ : ℝ) * Real.log ((k₁ r : ℝ) / ((k₂ r : ℝ) - (ρ : ℝ) + 1))) /
          ((k₁ r).choose ρ : ℝ) := by
      have := le_of_lt hcd
      have hdiv := div_le_div_of_nonneg_right (by linarith :
        2 + Real.log (((k₁ r).choose ρ : ℝ) / ((k₂ r).choose ρ : ℝ)) ≤
        2 + (ρ : ℝ) * Real.log ((k₁ r : ℝ) / ((k₂ r : ℝ) - (ρ : ℝ) + 1))) (le_of_lt hN₁_pos)
      exact this.trans hdiv
    have hmain_le : ((r + ρ).choose ρ : ℝ) * calibratedDensity ((k₁ r).choose ρ) ((k₂ r).choose ρ) ≤
        (2 + (ρ : ℝ) * Real.log ((k₁ r : ℝ) / ((k₂ r : ℝ) - (ρ : ℝ) + 1))) *
          (((r + ρ : ℕ) : ℝ) / ((k₁ r : ℝ) - (ρ : ℝ) + 1)) ^ ρ := by
      calc ((r + ρ).choose ρ : ℝ) * calibratedDensity ((k₁ r).choose ρ) ((k₂ r).choose ρ)
          ≤ ((r + ρ).choose ρ : ℝ) *
              ((2 + (ρ : ℝ) * Real.log ((k₁ r : ℝ) / ((k₂ r : ℝ) - (ρ : ℝ) + 1))) /
                ((k₁ r).choose ρ : ℝ)) :=
            mul_le_mul_of_nonneg_left hcd_le (by positivity)
        _ = (2 + (ρ : ℝ) * Real.log ((k₁ r : ℝ) / ((k₂ r : ℝ) - (ρ : ℝ) + 1))) *
              (((r + ρ).choose ρ : ℝ) / ((k₁ r).choose ρ : ℝ)) := by ring
        _ ≤ (2 + (ρ : ℝ) * Real.log ((k₁ r : ℝ) / ((k₂ r : ℝ) - (ρ : ℝ) + 1))) *
              (((r + ρ : ℕ) : ℝ) / ((k₁ r : ℝ) - (ρ : ℝ) + 1)) ^ ρ := by
            apply mul_le_mul_of_nonneg_left hratio2
            have hge1 : (1 : ℝ) ≤ (k₁ r : ℝ) / ((k₂ r : ℝ) - (ρ : ℝ) + 1) := by
              rw [one_le_div (by
                have : (ρ : ℝ) ≤ (k₂ r : ℝ) := by exact_mod_cast (by omega : ρ ≤ k₂ r)
                linarith)]
              have : (k₂ r : ℝ) ≤ (k₁ r : ℝ) := by exact_mod_cast (le_of_lt hk1_gt_k2)
              have : (1 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast (by omega : 1 ≤ ρ)
              linarith
            have hlog_nn : 0 ≤ Real.log ((k₁ r : ℝ) / ((k₂ r : ℝ) - (ρ : ℝ) + 1)) :=
              Real.log_nonneg hge1
            positivity
    exact ⟨k₁ r, k₂ r, by omega, le_of_lt hk1_gt_k2, hk1_le_r, hsum, hmain_le.trans hr_eps⟩
  exact eventually_atTop.mp hev_all

/-- Main asymptotic Turán density upper bound: for every `ρ ≥ 2` and `ε > 0`,
for all sufficiently large `r`, `C(r + ρ, ρ) * t(r + ρ, r) ≤ muStar ρ + ε`. -/
theorem turanDensity_le_muStar {ρ : ℕ} (hρ : 2 ≤ ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ((r + ρ).choose ρ : ℝ) * turanDensity (r + ρ) r ≤ muStar ρ + ε := by
  obtain ⟨r₀, hr₀⟩ := calibrated_muStar_eventually hρ hε
  refine ⟨r₀, fun r hr => ?_⟩
  obtain ⟨k₁, k₂, hk₂, hk12, hk1r, hsum, hbound⟩ := hr₀ r hr
  have htd := turanDensity_le_calibratedDensity hk₂ hk12 hk1r hsum
  exact (mul_le_mul_of_nonneg_left htd (by positivity)).trans hbound

/-- Finite-`n` asymptotic Turán ratio upper bound: for every `ρ ≥ 2` and `ε > 0`,
for all sufficiently large `r` and all `n ≥ r + ρ`,
`C(r + ρ, ρ) * turanRatio n (r + ρ) r ≤ muStar ρ + ε`. -/
theorem turanRatio_le_muStar {ρ : ℕ} (hρ : 2 ≤ ρ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ n ≥ r + ρ,
      ((r + ρ).choose ρ : ℝ) * turanRatio n (r + ρ) r ≤ muStar ρ + ε := by
  obtain ⟨r₀, hr₀⟩ := calibrated_muStar_eventually hρ hε
  refine ⟨r₀, fun r hr n hn => ?_⟩
  obtain ⟨k₁, k₂, hk₂, hk12, hk1r, hsum, hbound⟩ := hr₀ r hr
  have htd := turanRatio_le_calibratedDensity hn hk₂ hk12 hk1r hsum
  exact (mul_le_mul_of_nonneg_left htd (by positivity)).trans hbound

/-- Eventual strict improvement of `turanRatio n (r + ρ) r` over Gao–Kuang–Pikhurko–Wang
(`arXiv:2608.23967v1`, Proposition 5.1) for **all** large `r` (even and odd `r + ρ`) and all `ρ ≥ 2`. -/
theorem eventually_turanRatio_lt_gkpw {ρ : ℕ} (hρ : 2 ≤ ρ) :
    ∃ r₀ : ℕ, ∀ r ≥ r₀, ∀ n ≥ r + ρ,
      turanRatio n (r + ρ) r < 2 / (1 + (((r + ρ) / 2).choose ρ : ℝ)) := by
  have hgap : 0 < (2 : ℝ) ^ (ρ + 1) - muStar ρ := sub_pos.mpr (muStar_lt_gkpw hρ)
  let ε : ℝ := ((2 : ℝ) ^ (ρ + 1) - muStar ρ) / 3
  obtain ⟨r₁, hr₁⟩ := turanRatio_le_muStar hρ (ε := ε) (by positivity)
  let t : ℝ := (muStar ρ + (2 : ℝ) ^ (ρ + 1)) / 2
  have hlt_t : muStar ρ + ε < t := by dsimp only [ε, t]; linarith
  have ht_lt : t < (2 : ℝ) ^ (ρ + 1) := by dsimp only [t]; linarith
  have hnum_tendsto : Tendsto (fun r : ℕ =>
      (2 : ℝ) * (2 * ((r : ℝ) + 1) / ((r : ℝ) + (ρ : ℝ))) ^ ρ) atTop (𝓝 ((2 : ℝ) ^ (ρ + 1))) := by
    have hq : Tendsto (fun r : ℕ => 2 * ((r : ℝ) + 1) / ((r : ℝ) + (ρ : ℝ))) atTop (𝓝 2) := by
      have h_eq : ∀ᶠ r : ℕ in atTop,
          2 * ((r : ℝ) + 1) / ((r : ℝ) + (ρ : ℝ)) =
            2 * (1 + 1 / (r : ℝ)) / (1 + (ρ : ℝ) / (r : ℝ)) := by
        filter_upwards [eventually_ge_atTop 1] with r hr
        have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
        field_simp [hr_ne]
      refine Tendsto.congr' (by filter_upwards [h_eq] with r hr; exact hr.symm) ?_
      have hz1 : Tendsto (fun r : ℕ => 1 / (r : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hz2 : Tendsto (fun r : ℕ => (ρ : ℝ) / (r : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have h := ((tendsto_const_nhds (x := (2 : ℝ))).mul ((tendsto_const_nhds (x := (1 : ℝ))).add hz1)).div ((tendsto_const_nhds (x := (1 : ℝ))).add hz2) (by norm_num)
      convert h using 2; norm_num
    have hp := (tendsto_const_nhds (x := (2 : ℝ))).mul (hq.pow ρ)
    convert hp using 2
    rw [pow_succ']
  have hden_tendsto : Tendsto (fun r : ℕ =>
      1 + 1 / ((((r + ρ) / 2).choose ρ : ℝ))) atTop (𝓝 1) := by
    have hchoose_top : Tendsto (fun r : ℕ => (((r + ρ) / 2).choose ρ : ℝ)) atTop atTop := by
      have hge_pow : ∀ᶠ r : ℕ in atTop,
          (((((r + ρ) / 2 : ℕ) : ℝ) - (ρ : ℝ) + 1) / (ρ : ℝ)) ^ ρ ≤
            (((r + ρ) / 2).choose ρ : ℝ) := by
        filter_upwards [eventually_ge_atTop (2 * ρ)] with r hr
        have h := choose_ratio_ge_pow (a := (r + ρ) / 2) (b := ρ) (ρ := ρ) (le_refl ρ) (by omega)
        simpa [Nat.choose_self] using h
      refine tendsto_atTop_mono' atTop hge_pow ?_
      have hlin : Tendsto (fun r : ℕ => ((((r + ρ) / 2 : ℕ) : ℝ) - (ρ : ℝ) + 1) / (ρ : ℝ))
          atTop atTop := by
        have hbase : Tendsto (fun r : ℕ => (((r : ℝ) + (1 - 2 * (ρ : ℝ))) / 2) / (ρ : ℝ)) atTop atTop :=
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_div_const
            (by norm_num : (0 : ℝ) < 2)).atTop_div_const (by exact_mod_cast (by omega : 0 < ρ))
        refine tendsto_atTop_mono' atTop ?_ hbase
        filter_upwards [eventually_ge_atTop 1] with r hr
        have h2 : (r : ℝ) - 1 ≤ 2 * (((r + ρ) / 2 : ℕ) : ℝ) := by
          have hnat : r - 1 ≤ 2 * ((r + ρ) / 2) := by omega
          have hcast : ((r - 1 : ℕ) : ℝ) ≤ ((2 * ((r + ρ) / 2) : ℕ) : ℝ) := by exact_mod_cast hnat
          rw [Nat.cast_sub hr, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hcast
          exact hcast
        have hnum : ((r : ℝ) + (1 - 2 * (ρ : ℝ))) / 2 ≤ (((r + ρ) / 2 : ℕ) : ℝ) - (ρ : ℝ) + 1 := by
          linarith
        exact div_le_div_of_nonneg_right hnum (by positivity)
      exact (tendsto_pow_atTop (by omega : ρ ≠ 0)).comp hlin
    have hz : Tendsto (fun r : ℕ => 1 / ((((r + ρ) / 2).choose ρ : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hchoose_top
    simpa using tendsto_const_nhds.add hz
  have hlim := hnum_tendsto.div hden_tendsto (by norm_num)
  simp only [div_one] at hlim
  have hev_t := hlim.eventually (eventually_gt_nhds ht_lt)
  have hev_all : ∀ᶠ r : ℕ in atTop, ∀ n ≥ r + ρ,
      turanRatio n (r + ρ) r < 2 / (1 + (((r + ρ) / 2).choose ρ : ℝ)) := by
    filter_upwards [hev_t, eventually_ge_atTop (max r₁ (2 * ρ))] with r hr_t hr_big n hn
    have hr1_le : r₁ ≤ r := le_of_max_le_left hr_big
    have hr2_le : 2 * ρ ≤ r := le_of_max_le_right hr_big
    have hge : ρ ≤ (r + ρ) / 2 := by omega
    have hle : (r + ρ) / 2 ≤ r + ρ := by omega
    have hc := choose_ratio_ge_pow hge hle
    have hhalf_le : (((r + ρ) / 2 : ℕ) : ℝ) ≤ ((r : ℝ) + (ρ : ℝ)) / 2 := by
      have hnat : 2 * ((r + ρ) / 2) ≤ r + ρ := by omega
      have hcast : ((2 * ((r + ρ) / 2) : ℕ) : ℝ) ≤ ((r + ρ : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      linarith
    have hbase_le : 2 * ((r : ℝ) + 1) / ((r : ℝ) + (ρ : ℝ)) ≤
        (((r + ρ : ℕ) : ℝ) - (ρ : ℝ) + 1) / (((r + ρ) / 2 : ℕ) : ℝ) := by
      have hhalf_pos : (0 : ℝ) < (((r + ρ) / 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < (r + ρ) / 2)
      have hnum_eq : ((r + ρ : ℕ) : ℝ) - (ρ : ℝ) + 1 = (r : ℝ) + 1 := by push_cast; ring
      rw [hnum_eq]
      have : 2 * ((r : ℝ) + 1) / ((r : ℝ) + (ρ : ℝ)) = ((r : ℝ) + 1) / (((r : ℝ) + (ρ : ℝ)) / 2) := by
        field_simp
      rw [this]
      exact div_le_div_of_nonneg_left (by positivity) hhalf_pos hhalf_le
    have hpow_le : (2 * ((r : ℝ) + 1) / ((r : ℝ) + (ρ : ℝ))) ^ ρ ≤
        ((r + ρ).choose ρ : ℝ) / (((r + ρ) / 2).choose ρ : ℝ) :=
      (pow_le_pow_left₀ (by positivity) hbase_le ρ).trans hc
    have hhalf_choose_pos : (0 : ℝ) < (((r + ρ) / 2).choose ρ : ℝ) :=
      by exact_mod_cast Nat.choose_pos hge
    have hcomb : (2 : ℝ) * (2 * ((r : ℝ) + 1) / ((r : ℝ) + (ρ : ℝ))) ^ ρ /
        (1 + 1 / (((r + ρ) / 2).choose ρ : ℝ)) ≤
        (2 : ℝ) * ((r + ρ).choose ρ : ℝ) / (1 + (((r + ρ) / 2).choose ρ : ℝ)) := by
      have hrew : (2 : ℝ) * ((r + ρ).choose ρ : ℝ) / (1 + (((r + ρ) / 2).choose ρ : ℝ)) =
          (2 : ℝ) * (((r + ρ).choose ρ : ℝ) / (((r + ρ) / 2).choose ρ : ℝ)) /
            (1 + 1 / (((r + ρ) / 2).choose ρ : ℝ)) := by
        field_simp [ne_of_gt hhalf_choose_pos]; ring
      rw [hrew]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) (by positivity)
    have hmu := hr₁ r hr1_le n hn
    have hlt_rhs : ((r + ρ).choose ρ : ℝ) * turanRatio n (r + ρ) r <
        (2 : ℝ) * ((r + ρ).choose ρ : ℝ) / (1 + (((r + ρ) / 2).choose ρ : ℝ)) :=
      calc ((r + ρ).choose ρ : ℝ) * turanRatio n (r + ρ) r ≤ muStar ρ + ε := hmu
        _ < t := hlt_t
        _ < (2 : ℝ) * (2 * ((r : ℝ) + 1) / ((r : ℝ) + (ρ : ℝ))) ^ ρ /
              (1 + 1 / (((r + ρ) / 2).choose ρ : ℝ)) := hr_t
        _ ≤ (2 : ℝ) * ((r + ρ).choose ρ : ℝ) / (1 + (((r + ρ) / 2).choose ρ : ℝ)) := hcomb
    have hcr_pos : (0 : ℝ) < ((r + ρ).choose ρ : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : ρ ≤ r + ρ)
    rw [lt_div_iff₀ (by positivity)] at hlt_rhs ⊢
    nlinarith
  exact eventually_atTop.mp hev_all

/-! ### Growing-Shift Sharpening of Liu–Pikhurko (2026) -/

private lemma choose_ratio_le_one_add_pow {a b ρ : ℕ} (hρ : ρ ≤ b) (hab : b ≤ a) :
    ((a.choose ρ : ℝ) / (b.choose ρ : ℝ)) ≤
      (1 + ((a : ℝ) - (b : ℝ)) / ((b : ℝ) - (ρ : ℝ) + 1)) ^ ρ := by
  rw [choose_ratio_prod_eq (by omega) hρ]
  have hconst : (1 + ((a : ℝ) - (b : ℝ)) / ((b : ℝ) - (ρ : ℝ) + 1)) ^ ρ =
      ∏ _i ∈ Finset.range ρ, (1 + ((a : ℝ) - (b : ℝ)) / ((b : ℝ) - (ρ : ℝ) + 1)) := by
    rw [Finset.prod_const, Finset.card_range]
  rw [hconst]
  refine prod_range_le_prod_range fun i hi_lt => ?_
  have hbi_pos : (0 : ℝ) < (b : ℝ) - (i : ℝ) := by
    have : (i : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : i < b)
    linarith
  have hai_nn : (0 : ℝ) ≤ (a : ℝ) - (i : ℝ) := by
    have : (i : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : i ≤ a)
    linarith
  have hbr_pos : (0 : ℝ) < (b : ℝ) - (ρ : ℝ) + 1 := by
    have : (ρ : ℝ) ≤ (b : ℝ) := by exact_mod_cast hρ
    linarith
  have hbr_le_bi : (b : ℝ) - (ρ : ℝ) + 1 ≤ (b : ℝ) - (i : ℝ) := by
    have : (i : ℝ) + 1 ≤ (ρ : ℝ) := by exact_mod_cast (by omega : i + 1 ≤ ρ)
    linarith
  have hsplit : ((a : ℝ) - (i : ℝ)) / ((b : ℝ) - (i : ℝ)) =
      1 + ((a : ℝ) - (b : ℝ)) / ((b : ℝ) - (i : ℝ)) := by
    field_simp [ne_of_gt hbi_pos]; ring
  have hab_nn : 0 ≤ (a : ℝ) - (b : ℝ) := by
    have : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast hab
    linarith
  refine ⟨div_nonneg hai_nn hbi_pos.le, ?_⟩
  rw [hsplit]
  linarith [div_le_div_of_nonneg_left hab_nn hbr_pos hbr_le_bi]

/-- Case 1 (`r ≤ 2 ρ ln ρ`) of `growing_shift_turan_bound`, setting `(k₁, k₂) = (r, ρ)`. -/
private lemma growing_shift_case1 {ε' : ℝ} (hε'_pos : 0 < ε') {ρ r n : ℕ}
    (hρ8 : 8 ≤ ρ) (hlog_bound : 2 + (ρ : ℝ) * Real.log (2 * (ρ : ℝ) * Real.log (ρ : ℝ)) ≤
      (1 + ε' / 3) * (ρ : ℝ) * Real.log (ρ : ℝ))
    (hρ_le_δr : (ρ : ℝ) ≤ (ε' / (2 * (1 + ε'))) * (r : ℝ))
    (h4ρ_le_r : 4 * ρ ≤ r) (hn : r + ρ ≤ n)
    (hcase : (r : ℝ) ≤ 2 * (ρ : ℝ) * Real.log (ρ : ℝ)) :
    ((r + ρ).choose ρ : ℝ) * turanRatio n (r + ρ) r ≤
      Real.exp ((1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ)) * (1 + ε') * (ρ : ℝ) * Real.log (ρ : ℝ) := by
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
  have hlog_gt1 : 1 < Real.log (ρ : ℝ) := by
    have h8 : (8 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ8
    have hexp1 : Real.exp 1 < (ρ : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h8
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (ρ : ℝ) := Real.log_lt_log (Real.exp_pos 1) hexp1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have htd := turanRatio_le_calibratedDensity (n := n) (r := r) (k₁ := r) (k₂ := ρ) (ρ := ρ)
    hn (le_refl ρ) (by omega) (le_refl r) (le_refl (r + ρ))
  have hN₁_ge2 : 2 ≤ r.choose ρ := by
    have hlt := choose_lt_choose_of_lt (by omega : 1 ≤ ρ) (le_refl ρ) (by omega : ρ < r)
    rw [Nat.choose_self] at hlt
    exact hlt
  have hcd := calibratedDensity_lt_two_add_log_div (N₁ := r.choose ρ) (N₂ := ρ.choose ρ)
    (Nat.choose_pos (le_refl ρ)) (by rw [Nat.choose_self]; omega) hN₁_ge2
  rw [Nat.choose_self] at htd
  rw [Nat.choose_self, Nat.cast_one, div_one] at hcd
  have hr_choose_le : (r.choose ρ : ℝ) ≤ (r : ℝ) ^ ρ := by
    have hnat : r.choose ρ ≤ r ^ ρ := by
      have h1 : r.choose ρ * Nat.factorial ρ = r.descFactorial ρ := by
        rw [mul_comm, Nat.descFactorial_eq_factorial_mul_choose]
      have h2 : r.descFactorial ρ ≤ r ^ ρ := Nat.descFactorial_le_pow r ρ
      have h3 : 1 ≤ Nat.factorial ρ := Nat.factorial_pos ρ
      nlinarith
    exact_mod_cast hnat
  have hlog_N₁ : Real.log (r.choose ρ : ℝ) ≤ (ρ : ℝ) * Real.log (2 * (ρ : ℝ) * Real.log (ρ : ℝ)) := by
    have hN₁_pos : (0 : ℝ) < (r.choose ρ : ℝ) := by exact_mod_cast (by omega : 0 < r.choose ρ)
    calc Real.log (r.choose ρ : ℝ) ≤ Real.log ((r : ℝ) ^ ρ) := Real.log_le_log hN₁_pos hr_choose_le
      _ = (ρ : ℝ) * Real.log (r : ℝ) := Real.log_pow (r : ℝ) ρ
      _ ≤ (ρ : ℝ) * Real.log (2 * (ρ : ℝ) * Real.log (ρ : ℝ)) :=
          mul_le_mul_of_nonneg_left (Real.log_le_log hr_pos hcase) (by positivity)
  have hratio : ((r + ρ).choose ρ : ℝ) / (r.choose ρ : ℝ) ≤
      Real.exp ((1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ)) := by
    have hc := choose_ratio_le_one_add_pow (a := r + ρ) (b := r) (ρ := ρ) (by omega) (by omega)
    have hbase_nn : 0 ≤ 1 + (((r + ρ : ℕ) : ℝ) - (r : ℝ)) / ((r : ℝ) - (ρ : ℝ) + 1) := by
      have h1 : (r : ℝ) ≤ ((r + ρ : ℕ) : ℝ) := by exact_mod_cast (by omega : r ≤ r + ρ)
      have h2 : (ρ : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : ρ ≤ r)
      have h3 : 0 ≤ (((r + ρ : ℕ) : ℝ) - (r : ℝ)) / ((r : ℝ) - (ρ : ℝ) + 1) :=
        div_nonneg (by linarith) (by linarith)
      linarith
    have hexp1 : (1 + (((r + ρ : ℕ) : ℝ) - (r : ℝ)) / ((r : ℝ) - (ρ : ℝ) + 1)) ^ ρ ≤
        Real.exp ((ρ : ℝ) * ((((r + ρ : ℕ) : ℝ) - (r : ℝ)) / ((r : ℝ) - (ρ : ℝ) + 1))) := by
      calc (1 + (((r + ρ : ℕ) : ℝ) - (r : ℝ)) / ((r : ℝ) - (ρ : ℝ) + 1)) ^ ρ
          ≤ (Real.exp ((((r + ρ : ℕ) : ℝ) - (r : ℝ)) / ((r : ℝ) - (ρ : ℝ) + 1))) ^ ρ := by
            apply pow_le_pow_left₀ hbase_nn
            simpa [add_comm] using Real.add_one_le_exp
              ((((r + ρ : ℕ) : ℝ) - (r : ℝ)) / ((r : ℝ) - (ρ : ℝ) + 1))
        _ = Real.exp ((ρ : ℝ) * ((((r + ρ : ℕ) : ℝ) - (r : ℝ)) / ((r : ℝ) - (ρ : ℝ) + 1))) := by
            rw [← Real.exp_nat_mul]
    have hden_ge : (r : ℝ) / (1 + ε') ≤ (r : ℝ) - (ρ : ℝ) + 1 := by
      have h1 : (ρ : ℝ) ≤ (ε' / (1 + ε')) * (r : ℝ) := by
        calc (ρ : ℝ) ≤ (ε' / (2 * (1 + ε'))) * (r : ℝ) := hρ_le_δr
          _ ≤ (ε' / (1 + ε')) * (r : ℝ) := by
              apply mul_le_mul_of_nonneg_right _ (le_of_lt hr_pos)
              exact div_le_div_of_nonneg_left hε'_pos.le (by positivity) (by linarith)
      have h2 : (r : ℝ) / (1 + ε') = (r : ℝ) - (ε' / (1 + ε')) * (r : ℝ) := by
        field_simp [(by positivity : 1 + ε' ≠ 0)]; ring
      linarith
    have hnum_eq : ((r + ρ : ℕ) : ℝ) - (r : ℝ) = (ρ : ℝ) := by push_cast; ring
    have hexp_le : (ρ : ℝ) * ((((r + ρ : ℕ) : ℝ) - (r : ℝ)) / ((r : ℝ) - (ρ : ℝ) + 1)) ≤
        (1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ) := by
      rw [hnum_eq]
      have hdiv : (ρ : ℝ) / ((r : ℝ) - (ρ : ℝ) + 1) ≤ (ρ : ℝ) / ((r : ℝ) / (1 + ε')) :=
        div_le_div_of_nonneg_left (by positivity) (div_pos hr_pos (by positivity)) hden_ge
      calc (ρ : ℝ) * ((ρ : ℝ) / ((r : ℝ) - (ρ : ℝ) + 1))
          ≤ (ρ : ℝ) * ((ρ : ℝ) / ((r : ℝ) / (1 + ε'))) := mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ) := by field_simp [(by positivity : 1 + ε' ≠ 0), ne_of_gt hr_pos]
    exact hc.trans (hexp1.trans (Real.exp_le_exp.mpr hexp_le))
  have hN₁_pos : (0 : ℝ) < (r.choose ρ : ℝ) := by exact_mod_cast (by omega : 0 < r.choose ρ)
  have hcomb : ((r + ρ).choose ρ : ℝ) * turanRatio n (r + ρ) r ≤
      (2 + (ρ : ℝ) * Real.log (2 * (ρ : ℝ) * Real.log (ρ : ℝ))) *
        (((r + ρ).choose ρ : ℝ) / (r.choose ρ : ℝ)) := by
    have h2_le : 2 + Real.log (r.choose ρ : ℝ) ≤
        2 + (ρ : ℝ) * Real.log (2 * (ρ : ℝ) * Real.log (ρ : ℝ)) := by linarith
    have h1 : turanRatio n (r + ρ) r ≤
        (2 + (ρ : ℝ) * Real.log (2 * (ρ : ℝ) * Real.log (ρ : ℝ))) / (r.choose ρ : ℝ) :=
      htd.trans ((le_of_lt hcd).trans (div_le_div_of_nonneg_right h2_le (le_of_lt hN₁_pos)))
    calc ((r + ρ).choose ρ : ℝ) * turanRatio n (r + ρ) r
        ≤ ((r + ρ).choose ρ : ℝ) *
            ((2 + (ρ : ℝ) * Real.log (2 * (ρ : ℝ) * Real.log (ρ : ℝ))) / (r.choose ρ : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 + (ρ : ℝ) * Real.log (2 * (ρ : ℝ) * Real.log (ρ : ℝ))) *
            (((r + ρ).choose ρ : ℝ) / (r.choose ρ : ℝ)) := by ring
  have hlog_nn : 0 ≤ 2 + (ρ : ℝ) * Real.log (2 * (ρ : ℝ) * Real.log (ρ : ℝ)) := by
    have h8 : (8 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ8
    have h1_le : 1 ≤ 2 * (ρ : ℝ) * Real.log (ρ : ℝ) := by nlinarith
    have hln_nn : 0 ≤ Real.log (2 * (ρ : ℝ) * Real.log (ρ : ℝ)) := Real.log_nonneg h1_le
    positivity
  calc ((r + ρ).choose ρ : ℝ) * turanRatio n (r + ρ) r
      ≤ (2 + (ρ : ℝ) * Real.log (2 * (ρ : ℝ) * Real.log (ρ : ℝ))) *
          Real.exp ((1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ)) :=
        hcomb.trans (mul_le_mul_of_nonneg_left hratio hlog_nn)
    _ ≤ ((1 + ε' / 3) * (ρ : ℝ) * Real.log (ρ : ℝ)) *
          Real.exp ((1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ)) :=
        mul_le_mul_of_nonneg_right hlog_bound (by positivity)
    _ ≤ Real.exp ((1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ)) * (1 + ε') * (ρ : ℝ) * Real.log (ρ : ℝ) := by
        have hpos_f : 0 ≤ Real.exp ((1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ)) * (ρ : ℝ) * Real.log (ρ : ℝ) := by
          exact mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) (by linarith)
        calc ((1 + ε' / 3) * (ρ : ℝ) * Real.log (ρ : ℝ)) * Real.exp ((1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ))
            = (1 + ε' / 3) * (Real.exp ((1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ)) * (ρ : ℝ) * Real.log (ρ : ℝ)) := by ring
          _ ≤ (1 + ε') * (Real.exp ((1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ)) * (ρ : ℝ) * Real.log (ρ : ℝ)) :=
              mul_le_mul_of_nonneg_right (by linarith) hpos_f
          _ = Real.exp ((1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ)) * (1 + ε') * (ρ : ℝ) * Real.log (ρ : ℝ) := by ring

private lemma growing_shift_case2 {ε' : ℝ} (hε'_pos : 0 < ε') (hε'_le1 : ε' ≤ 1) {ρ r n : ℕ}
    (hρ8 : 8 ≤ ρ)
    (hm_frac : 1 / ((ρ : ℝ) * Real.log (ρ : ℝ)) ≤ ε' / (2 * (1 + ε')))
    (hexp_bound : Real.exp (2 / Real.log (ρ : ℝ)) ≤ 1 + ε' / 3)
    (hlog_bound : 2 + (ρ : ℝ) * Real.log (2 * (ρ : ℝ) * Real.log (ρ : ℝ)) ≤
      (1 + ε' / 3) * (ρ : ℝ) * Real.log (ρ : ℝ))
    (hρ_le_δr : (ρ : ℝ) ≤ (ε' / (2 * (1 + ε'))) * (r : ℝ))
    (h4ρ_le_r : 4 * ρ ≤ r) (hn : r + ρ ≤ n)
    (hcase : 2 * (ρ : ℝ) * Real.log (ρ : ℝ) < (r : ℝ)) :
    ((r + ρ).choose ρ : ℝ) * turanRatio n (r + ρ) r ≤
      Real.exp ((1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ)) * (1 + ε') * (ρ : ℝ) * Real.log (ρ : ℝ) := by
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
  have hlog_gt1 : 1 < Real.log (ρ : ℝ) := by
    have h8 : (8 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ8
    have hexp1 : Real.exp 1 < (ρ : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h8
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (ρ : ℝ) := Real.log_lt_log (Real.exp_pos 1) hexp1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  let m : ℕ := Nat.floor ((r : ℝ) / ((ρ : ℝ) * Real.log (ρ : ℝ)))
  have hlog_mul_pos : 0 < (ρ : ℝ) * Real.log (ρ : ℝ) := mul_pos hρ_pos (by linarith)
  have hm_ge2 : 2 ≤ m := by
    dsimp only [m]
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hlog_mul_pos]
    norm_num; linarith
  have hm_le_real : (m : ℝ) ≤ (r : ℝ) / ((ρ : ℝ) * Real.log (ρ : ℝ)) :=
    Nat.floor_le (by positivity)
  have hm_ge_half : (r : ℝ) / (2 * (ρ : ℝ) * Real.log (ρ : ℝ)) ≤ (m : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((r : ℝ) / ((ρ : ℝ) * Real.log (ρ : ℝ)))
    have h2_le : 2 ≤ (r : ℝ) / ((ρ : ℝ) * Real.log (ρ : ℝ)) := by
      rw [le_div_iff₀ hlog_mul_pos]; linarith
    have h1 : (r : ℝ) / (2 * (ρ : ℝ) * Real.log (ρ : ℝ)) =
        ((r : ℝ) / ((ρ : ℝ) * Real.log (ρ : ℝ))) / 2 := by ring
    linarith
  have hm_le_quarter : (m : ℝ) ≤ (r : ℝ) / 4 := by
    calc (m : ℝ) ≤ (r : ℝ) / ((ρ : ℝ) * Real.log (ρ : ℝ)) := hm_le_real
      _ = (1 / ((ρ : ℝ) * Real.log (ρ : ℝ))) * (r : ℝ) := by ring
      _ ≤ (ε' / (2 * (1 + ε'))) * (r : ℝ) := mul_le_mul_of_nonneg_right hm_frac (le_of_lt hr_pos)
      _ ≤ (1 / 4 : ℝ) * (r : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (le_of_lt hr_pos)
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
      _ = (r : ℝ) / 4 := by ring
  have hm_nat_quarter : 4 * m ≤ r := by exact_mod_cast (by linarith : (4 : ℝ) * (m : ℝ) ≤ (r : ℝ))
  have hk2_lt_k1 : ρ + m < r - m := by omega
  have htd := turanRatio_le_calibratedDensity (n := n) (r := r) (k₁ := r - m) (k₂ := ρ + m) (ρ := ρ)
    hn (by omega) (le_of_lt hk2_lt_k1) (by omega) (by omega)
  have hN₂_pos : 0 < (ρ + m).choose ρ := Nat.choose_pos (by omega)
  have hN₁_ge2 : 2 ≤ (r - m).choose ρ := by
    have hlt := choose_lt_choose_of_lt (by omega : 1 ≤ ρ) (by omega : ρ ≤ ρ + m) hk2_lt_k1
    omega
  have hcd := calibratedDensity_lt_two_add_log_div (N₁ := (r - m).choose ρ) (N₂ := (ρ + m).choose ρ)
    hN₂_pos (le_of_lt (choose_lt_choose_of_lt (by omega : 1 ≤ ρ) (by omega : ρ ≤ ρ + m) hk2_lt_k1)) hN₁_ge2
  have hratio1 : ((r - m).choose ρ : ℝ) / ((ρ + m).choose ρ : ℝ) ≤
      (2 * (ρ : ℝ) * Real.log (ρ : ℝ)) ^ ρ := by
    have hc := choose_ratio_le_pow (a := r - m) (b := ρ + m) (ρ := ρ) (by omega) (le_of_lt hk2_lt_k1)
    have hden_eq : ((ρ + m : ℕ) : ℝ) - (ρ : ℝ) + 1 = (m : ℝ) + 1 := by push_cast; ring
    rw [hden_eq] at hc
    have hbase : ((r - m : ℕ) : ℝ) / ((m : ℝ) + 1) ≤ 2 * (ρ : ℝ) * Real.log (ρ : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
      have hrm_le : ((r - m : ℕ) : ℝ) ≤ (r : ℝ) := by exact_mod_cast (Nat.sub_le r m)
      calc ((r - m : ℕ) : ℝ) / ((m : ℝ) + 1) ≤ (r : ℝ) / (m : ℝ) :=
            div_le_div₀ (le_of_lt hr_pos) hrm_le hm_pos (by linarith)
        _ ≤ (r : ℝ) / ((r : ℝ) / (2 * (ρ : ℝ) * Real.log (ρ : ℝ))) :=
            div_le_div_of_nonneg_left (le_of_lt hr_pos) (by positivity) hm_ge_half
        _ = 2 * (ρ : ℝ) * Real.log (ρ : ℝ) := by
            field_simp [ne_of_gt hr_pos, ne_of_gt hlog_mul_pos]
    exact hc.trans (pow_le_pow_left₀ (by positivity) hbase ρ)
  have hlog_N : 2 + Real.log (((r - m).choose ρ : ℝ) / ((ρ + m).choose ρ : ℝ)) ≤
      (1 + ε' / 3) * (ρ : ℝ) * Real.log (ρ : ℝ) := by
    have hN₁_pos : (0 : ℝ) < ((r - m).choose ρ : ℝ) := by exact_mod_cast (by omega : 0 < (r - m).choose ρ)
    have hN₂_posR : (0 : ℝ) < ((ρ + m).choose ρ : ℝ) := by exact_mod_cast hN₂_pos
    have hlog_le : Real.log (((r - m).choose ρ : ℝ) / ((ρ + m).choose ρ : ℝ)) ≤
        (ρ : ℝ) * Real.log (2 * (ρ : ℝ) * Real.log (ρ : ℝ)) := by
      rw [← Real.log_pow]
      exact Real.log_le_log (div_pos hN₁_pos hN₂_posR) hratio1
    linarith
  have hratio2 : ((r + ρ).choose ρ : ℝ) / ((r - m).choose ρ : ℝ) ≤
      (1 + ε' / 3) * Real.exp ((1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ)) := by
    have hc := choose_ratio_le_one_add_pow (a := r + ρ) (b := r - m) (ρ := ρ) (by omega) (by omega)
    have hbase_nn : 0 ≤ 1 + (((r + ρ : ℕ) : ℝ) - ((r - m : ℕ) : ℝ)) / (((r - m : ℕ) : ℝ) - (ρ : ℝ) + 1) := by
      have h1 : ((r - m : ℕ) : ℝ) ≤ ((r + ρ : ℕ) : ℝ) := by exact_mod_cast (by omega : r - m ≤ r + ρ)
      have h2 : (ρ : ℝ) ≤ ((r - m : ℕ) : ℝ) := by exact_mod_cast (by omega : ρ ≤ r - m)
      have h3 : 0 ≤ (((r + ρ : ℕ) : ℝ) - ((r - m : ℕ) : ℝ)) / (((r - m : ℕ) : ℝ) - (ρ : ℝ) + 1) :=
        div_nonneg (by linarith) (by linarith)
      linarith
    have hexp1 : (1 + (((r + ρ : ℕ) : ℝ) - ((r - m : ℕ) : ℝ)) / (((r - m : ℕ) : ℝ) - (ρ : ℝ) + 1)) ^ ρ ≤
        Real.exp ((ρ : ℝ) * ((((r + ρ : ℕ) : ℝ) - ((r - m : ℕ) : ℝ)) / (((r - m : ℕ) : ℝ) - (ρ : ℝ) + 1))) := by
      calc (1 + (((r + ρ : ℕ) : ℝ) - ((r - m : ℕ) : ℝ)) / (((r - m : ℕ) : ℝ) - (ρ : ℝ) + 1)) ^ ρ
          ≤ (Real.exp ((((r + ρ : ℕ) : ℝ) - ((r - m : ℕ) : ℝ)) / (((r - m : ℕ) : ℝ) - (ρ : ℝ) + 1))) ^ ρ := by
            apply pow_le_pow_left₀ hbase_nn
            simpa [add_comm] using Real.add_one_le_exp
              ((((r + ρ : ℕ) : ℝ) - ((r - m : ℕ) : ℝ)) / (((r - m : ℕ) : ℝ) - (ρ : ℝ) + 1))
        _ = Real.exp ((ρ : ℝ) * ((((r + ρ : ℕ) : ℝ) - ((r - m : ℕ) : ℝ)) / (((r - m : ℕ) : ℝ) - (ρ : ℝ) + 1))) := by
            rw [← Real.exp_nat_mul]
    have hnum_eq : ((r + ρ : ℕ) : ℝ) - ((r - m : ℕ) : ℝ) = (ρ : ℝ) + (m : ℝ) := by
      rw [Nat.cast_add, Nat.cast_sub (by omega : m ≤ r)]; ring
    have hden_eq : ((r - m : ℕ) : ℝ) - (ρ : ℝ) + 1 = (r : ℝ) - (m : ℝ) - (ρ : ℝ) + 1 := by
      rw [Nat.cast_sub (by omega : m ≤ r)]
    rw [hnum_eq, hden_eq] at hc hexp1
    have hden_half : (r : ℝ) / 2 ≤ (r : ℝ) - (m : ℝ) - (ρ : ℝ) + 1 := by
      have hρ_quarter : (ρ : ℝ) ≤ (r : ℝ) / 4 := by
        have : (4 : ℝ) * (ρ : ℝ) ≤ (r : ℝ) := by exact_mod_cast h4ρ_le_r
        linarith
      linarith
    have hden_eps : (r : ℝ) / (1 + ε') ≤ (r : ℝ) - (m : ℝ) - (ρ : ℝ) + 1 := by
      have h1 : (m : ℝ) + (ρ : ℝ) ≤ (ε' / (1 + ε')) * (r : ℝ) := by
        have hm_le' : (m : ℝ) ≤ (ε' / (2 * (1 + ε'))) * (r : ℝ) := by
          calc (m : ℝ) ≤ (r : ℝ) / ((ρ : ℝ) * Real.log (ρ : ℝ)) := hm_le_real
            _ = (1 / ((ρ : ℝ) * Real.log (ρ : ℝ))) * (r : ℝ) := by ring
            _ ≤ (ε' / (2 * (1 + ε'))) * (r : ℝ) := mul_le_mul_of_nonneg_right hm_frac (le_of_lt hr_pos)
        calc (m : ℝ) + (ρ : ℝ)
            ≤ (ε' / (2 * (1 + ε'))) * (r : ℝ) + (ε' / (2 * (1 + ε'))) * (r : ℝ) := add_le_add hm_le' hρ_le_δr
          _ = (ε' / (1 + ε')) * (r : ℝ) := by
              field_simp [(by positivity : 1 + ε' ≠ 0), (by positivity : 2 * (1 + ε') ≠ 0)]; ring
      have h2 : (r : ℝ) / (1 + ε') = (r : ℝ) - (ε' / (1 + ε')) * (r : ℝ) := by
        field_simp [(by positivity : 1 + ε' ≠ 0)]; ring
      linarith
    have hsplit_exp : (ρ : ℝ) * (((ρ : ℝ) + (m : ℝ)) / ((r : ℝ) - (m : ℝ) - (ρ : ℝ) + 1)) =
        (ρ : ℝ) * (m : ℝ) / ((r : ℝ) - (m : ℝ) - (ρ : ℝ) + 1) +
        (ρ : ℝ) ^ 2 / ((r : ℝ) - (m : ℝ) - (ρ : ℝ) + 1) := by ring
    have hexp_part1 : (ρ : ℝ) * (m : ℝ) / ((r : ℝ) - (m : ℝ) - (ρ : ℝ) + 1) ≤ 2 / Real.log (ρ : ℝ) := by
      have hpm : (ρ : ℝ) * (m : ℝ) ≤ (r : ℝ) / Real.log (ρ : ℝ) := by
        calc (ρ : ℝ) * (m : ℝ) ≤ (ρ : ℝ) * ((r : ℝ) / ((ρ : ℝ) * Real.log (ρ : ℝ))) :=
              mul_le_mul_of_nonneg_left hm_le_real (by positivity)
          _ = (r : ℝ) / Real.log (ρ : ℝ) := by field_simp [ne_of_gt hρ_pos]
      calc (ρ : ℝ) * (m : ℝ) / ((r : ℝ) - (m : ℝ) - (ρ : ℝ) + 1)
          ≤ ((r : ℝ) / Real.log (ρ : ℝ)) / ((r : ℝ) / 2) :=
            div_le_div₀ (by positivity) hpm (by positivity) hden_half
        _ = 2 / Real.log (ρ : ℝ) := by field_simp [ne_of_gt hr_pos, ne_of_gt (by linarith : 0 < Real.log (ρ : ℝ))]
    have hexp_part2 : (ρ : ℝ) ^ 2 / ((r : ℝ) - (m : ℝ) - (ρ : ℝ) + 1) ≤ (1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ) := by
      calc (ρ : ℝ) ^ 2 / ((r : ℝ) - (m : ℝ) - (ρ : ℝ) + 1)
          ≤ (ρ : ℝ) ^ 2 / ((r : ℝ) / (1 + ε')) :=
            div_le_div_of_nonneg_left (by positivity) (div_pos hr_pos (by positivity)) hden_eps
        _ = (1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ) := by field_simp [(by positivity : 1 + ε' ≠ 0), ne_of_gt hr_pos]
    have hexp_prod : Real.exp ((ρ : ℝ) * (((ρ : ℝ) + (m : ℝ)) / ((r : ℝ) - (m : ℝ) - (ρ : ℝ) + 1))) ≤
        (1 + ε' / 3) * Real.exp ((1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ)) := by
      rw [hsplit_exp, Real.exp_add]
      exact mul_le_mul ((Real.exp_le_exp.mpr hexp_part1).trans hexp_bound)
        (Real.exp_le_exp.mpr hexp_part2) (by positivity) (by positivity)
    exact hc.trans (hexp1.trans hexp_prod)
  have hN₁_pos : (0 : ℝ) < ((r - m).choose ρ : ℝ) := by exact_mod_cast (by omega : 0 < (r - m).choose ρ)
  have hcomb : ((r + ρ).choose ρ : ℝ) * turanRatio n (r + ρ) r ≤
      (2 + Real.log (((r - m).choose ρ : ℝ) / ((ρ + m).choose ρ : ℝ))) *
        (((r + ρ).choose ρ : ℝ) / ((r - m).choose ρ : ℝ)) := by
    have h1 : turanRatio n (r + ρ) r ≤
        (2 + Real.log (((r - m).choose ρ : ℝ) / ((ρ + m).choose ρ : ℝ))) / ((r - m).choose ρ : ℝ) :=
      htd.trans (le_of_lt hcd)
    calc ((r + ρ).choose ρ : ℝ) * turanRatio n (r + ρ) r
        ≤ ((r + ρ).choose ρ : ℝ) *
            ((2 + Real.log (((r - m).choose ρ : ℝ) / ((ρ + m).choose ρ : ℝ))) / ((r - m).choose ρ : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = (2 + Real.log (((r - m).choose ρ : ℝ) / ((ρ + m).choose ρ : ℝ))) *
            (((r + ρ).choose ρ : ℝ) / ((r - m).choose ρ : ℝ)) := by ring
  have hlog_nn : 0 ≤ 2 + Real.log (((r - m).choose ρ : ℝ) / ((ρ + m).choose ρ : ℝ)) := by
    have hle : ((ρ + m).choose ρ : ℝ) ≤ ((r - m).choose ρ : ℝ) := by
      exact_mod_cast le_of_lt (choose_lt_choose_of_lt (by omega : 1 ≤ ρ) (by omega : ρ ≤ ρ + m) hk2_lt_k1)
    have h1 : 1 ≤ ((r - m).choose ρ : ℝ) / ((ρ + m).choose ρ : ℝ) := by
      rw [one_le_div (by exact_mod_cast hN₂_pos)]
      exact hle
    have hln : 0 ≤ Real.log (((r - m).choose ρ : ℝ) / ((ρ + m).choose ρ : ℝ)) := Real.log_nonneg h1
    positivity
  have hprod_bound : ((r + ρ).choose ρ : ℝ) * turanRatio n (r + ρ) r ≤
      ((1 + ε' / 3) * (ρ : ℝ) * Real.log (ρ : ℝ)) *
        ((1 + ε' / 3) * Real.exp ((1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ))) :=
    hcomb.trans (mul_le_mul hlog_N hratio2 (by positivity) (by positivity))
  have hsq_le : (1 + ε' / 3) * (1 + ε' / 3) ≤ 1 + ε' := by nlinarith
  have hpos_f : 0 ≤ Real.exp ((1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ)) * (ρ : ℝ) * Real.log (ρ : ℝ) :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)) (by linarith)
  calc ((r + ρ).choose ρ : ℝ) * turanRatio n (r + ρ) r
      ≤ ((1 + ε' / 3) * (1 + ε' / 3)) *
          (Real.exp ((1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ)) * (ρ : ℝ) * Real.log (ρ : ℝ)) :=
        hprod_bound.trans_eq (by ring)
    _ ≤ (1 + ε') * (Real.exp ((1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ)) * (ρ : ℝ) * Real.log (ρ : ℝ)) :=
        mul_le_mul_of_nonneg_right hsq_le hpos_f
    _ = Real.exp ((1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ)) * (1 + ε') * (ρ : ℝ) * Real.log (ρ : ℝ) := by ring

/-- Growing-shift Turán upper bound: for every `ε > 0`, there exist `ρ₀ : ℕ` and `δ > 0`
such that for all `ρ ≥ ρ₀`, `ρ ≤ δ * r`, and `n ≥ r + ρ`,
`C(r + ρ, ρ) * turanRatio n (r + ρ) r ≤ exp((1 + ε) ρ^2 / r) * (1 + ε) * ρ * ln ρ`.

While the inequality holds whenever `ρ ≤ δ * r`, it improves on prior bounds specifically
in the moderate growing-shift regime of Liu and Pikhurko (*Electron. J. Combin.* **33**(1),
2026, #P1.4, Theorem 2(ii), `ρ ≤ √(18 r ln r)` with `ρ^2 / r = O(ln ρ)`), sharpening the
exponential factor `exp(18 ρ^2 / r)` to `exp((1 + ε) ρ^2 / r)`. For faster-growing shifts
with `ρ^2 / r ≫ ln ρ`, Liu–Pikhurko Theorem 2(i) (`(1 + ε) ρ ln C(r + ρ, ρ)`) and
Sidorenko's bound dominate. -/
theorem growing_shift_turan_bound {ε : ℝ} (hε : 0 < ε) :
    ∃ (ρ₀ : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ ⦃ρ r n : ℕ⦄, ρ₀ ≤ ρ → (ρ : ℝ) ≤ δ * (r : ℝ) → r + ρ ≤ n →
        ((r + ρ).choose ρ : ℝ) * turanRatio n (r + ρ) r ≤
          Real.exp ((1 + ε) * (ρ : ℝ) ^ 2 / (r : ℝ)) * (1 + ε) * (ρ : ℝ) * Real.log (ρ : ℝ) := by
  let ε' : ℝ := min ε 1
  have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
  have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
  have hε'_leε : ε' ≤ ε := min_le_left ε 1
  let δ : ℝ := ε' / (2 * (1 + ε'))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_quarter : δ ≤ 1 / 4 := by
    dsimp only [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlog_nat : Tendsto (fun ρ : ℕ => Real.log (ρ : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hev_ge8 : ∀ᶠ ρ : ℕ in atTop, 8 ≤ ρ := eventually_ge_atTop 8
  have hev_m_frac : ∀ᶠ ρ : ℕ in atTop,
      1 / ((ρ : ℝ) * Real.log (ρ : ℝ)) ≤ ε' / (2 * (1 + ε')) := by
    have hmul : Tendsto (fun ρ : ℕ => (ρ : ℝ) * Real.log (ρ : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlog_nat
    have hz : Tendsto (fun ρ : ℕ => 1 / ((ρ : ℝ) * Real.log (ρ : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hmul
    exact hz.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < ε' / (2 * (1 + ε'))))
  have hev_exp : ∀ᶠ ρ : ℕ in atTop, Real.exp (2 / Real.log (ρ : ℝ)) ≤ 1 + ε' / 3 := by
    have hz : Tendsto (fun ρ : ℕ => 2 / Real.log (ρ : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_nat
    have he := (Real.continuous_exp.tendsto 0).comp hz
    rw [Real.exp_zero] at he
    exact he.eventually (eventually_le_nhds (by linarith : (1 : ℝ) < 1 + ε' / 3))
  have hev_log_term : ∀ᶠ ρ : ℕ in atTop,
      2 + (ρ : ℝ) * Real.log (2 * (ρ : ℝ) * Real.log (ρ : ℝ)) ≤
        (1 + ε' / 3) * (ρ : ℝ) * Real.log (ρ : ℝ) := by
    have ht1 : Tendsto (fun ρ : ℕ => 2 / ((ρ : ℝ) * Real.log (ρ : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_atTop₀ hlog_nat)
    have ht2 : Tendsto (fun ρ : ℕ => Real.log 2 / Real.log (ρ : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlog_nat
    have ht3 : Tendsto (fun ρ : ℕ => Real.log (Real.log (ρ : ℝ)) / Real.log (ρ : ℝ)) atTop (𝓝 0) := by
      have hsqrt_top : Tendsto (fun ρ : ℕ => Real.sqrt (Real.log (ρ : ℝ))) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro b
        obtain ⟨N, hN⟩ := eventually_atTop.mp (hlog_nat.eventually_ge_atTop ((max b 0) ^ 2))
        refine ⟨N, fun ρ hρ => ?_⟩
        calc b ≤ max b 0 := le_max_left b 0
          _ = Real.sqrt ((max b 0) ^ 2) := (Real.sqrt_sq (le_max_right b 0)).symm
          _ ≤ Real.sqrt (Real.log (ρ : ℝ)) := Real.sqrt_le_sqrt (hN ρ hρ)
      have hsqrt : Tendsto (fun ρ : ℕ => 2 / Real.sqrt (Real.log (ρ : ℝ))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hsqrt_top
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt ?_ ?_
      · filter_upwards [hev_ge8] with ρ hρ8
        have h8 : (8 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ8
        have hlog1 : 1 < Real.log (ρ : ℝ) := by
          have hexp1 : Real.exp 1 < (ρ : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h8
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ < Real.log (ρ : ℝ) := Real.log_lt_log (Real.exp_pos 1) hexp1
        exact div_nonneg (Real.log_nonneg (le_of_lt hlog1)) (by linarith)
      · filter_upwards [hev_ge8] with ρ hρ8
        have h8 : (8 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ8
        have hlog1 : 1 < Real.log (ρ : ℝ) := by
          have hexp1 : Real.exp 1 < (ρ : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h8
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ < Real.log (ρ : ℝ) := Real.log_lt_log (Real.exp_pos 1) hexp1
        have hsq : Real.log (Real.log (ρ : ℝ)) ≤ 2 * Real.sqrt (Real.log (ρ : ℝ)) := by
          have hs_pos : 0 < Real.sqrt (Real.log (ρ : ℝ)) := Real.sqrt_pos.mpr (by linarith)
          have h1 : Real.log (Real.sqrt (Real.log (ρ : ℝ))) ≤ Real.sqrt (Real.log (ρ : ℝ)) - 1 :=
            Real.log_le_sub_one_of_pos hs_pos
          have h2 : Real.log (Real.log (ρ : ℝ)) = 2 * Real.log (Real.sqrt (Real.log (ρ : ℝ))) := by
            rw [show (2 : ℝ) * Real.log (Real.sqrt (Real.log (ρ : ℝ))) = ((2 : ℕ) : ℝ) * Real.log (Real.sqrt (Real.log (ρ : ℝ))) by norm_num, ← Real.log_pow, Real.sq_sqrt (by linarith)]
          linarith
        have hdiv : Real.log (Real.log (ρ : ℝ)) / Real.log (ρ : ℝ) ≤
            (2 * Real.sqrt (Real.log (ρ : ℝ))) / Real.log (ρ : ℝ) :=
          div_le_div_of_nonneg_right hsq (by linarith)
        have heq : (2 * Real.sqrt (Real.log (ρ : ℝ))) / Real.log (ρ : ℝ) =
            2 / Real.sqrt (Real.log (ρ : ℝ)) := by
          have hs_pos : 0 < Real.sqrt (Real.log (ρ : ℝ)) := Real.sqrt_pos.mpr (by linarith)
          have hsq' : Real.log (ρ : ℝ) = Real.sqrt (Real.log (ρ : ℝ)) * Real.sqrt (Real.log (ρ : ℝ)) :=
            (Real.mul_self_sqrt (by linarith)).symm
          conv_lhs => rhs; rw [hsq']
          field_simp [ne_of_gt hs_pos]
        linarith
    have hsum := (ht1.add ht2).add ht3
    simp only [add_zero] at hsum
    have hev := hsum.eventually (eventually_le_nhds (by positivity : (0 : ℝ) < ε' / 3))
    filter_upwards [hev, hev_ge8] with ρ hρ_small hρ8
    have hlog_pos : 1 < Real.log (ρ : ℝ) := by
      have h8 : (8 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ8
      have hexp1 : Real.exp 1 < (ρ : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h8
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log (ρ : ℝ) := Real.log_lt_log (Real.exp_pos 1) hexp1
    have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
    have hlog_split : Real.log (2 * (ρ : ℝ) * Real.log (ρ : ℝ)) =
        Real.log 2 + Real.log (ρ : ℝ) + Real.log (Real.log (ρ : ℝ)) := by
      rw [Real.log_mul (by positivity) (ne_of_gt (by linarith : 0 < Real.log (ρ : ℝ))), Real.log_mul (by norm_num) (ne_of_gt hρ_pos)]
    rw [hlog_split]
    have hmul_pos : 0 < (ρ : ℝ) * Real.log (ρ : ℝ) := mul_pos hρ_pos (by linarith)
    have hdiv_le : (2 + (ρ : ℝ) * (Real.log 2 + Real.log (ρ : ℝ) + Real.log (Real.log (ρ : ℝ)))) /
        ((ρ : ℝ) * Real.log (ρ : ℝ)) ≤ 1 + ε' / 3 := by
      have h_eq : (2 + (ρ : ℝ) * (Real.log 2 + Real.log (ρ : ℝ) + Real.log (Real.log (ρ : ℝ)))) /
          ((ρ : ℝ) * Real.log (ρ : ℝ)) =
          1 + (2 / ((ρ : ℝ) * Real.log (ρ : ℝ)) + Real.log 2 / Real.log (ρ : ℝ) +
            Real.log (Real.log (ρ : ℝ)) / Real.log (ρ : ℝ)) := by
        field_simp [ne_of_gt hρ_pos, ne_of_gt (by linarith : 0 < Real.log (ρ : ℝ))]
        ring
      rw [h_eq]
      linarith
    rw [div_le_iff₀ hmul_pos] at hdiv_le
    linarith
  have hev_all : ∀ᶠ ρ : ℕ in atTop,
      8 ≤ ρ ∧
      1 / ((ρ : ℝ) * Real.log (ρ : ℝ)) ≤ ε' / (2 * (1 + ε')) ∧
      Real.exp (2 / Real.log (ρ : ℝ)) ≤ 1 + ε' / 3 ∧
      2 + (ρ : ℝ) * Real.log (2 * (ρ : ℝ) * Real.log (ρ : ℝ)) ≤
        (1 + ε' / 3) * (ρ : ℝ) * Real.log (ρ : ℝ) :=
    hev_ge8.and (hev_m_frac.and (hev_exp.and hev_log_term))
  obtain ⟨ρ₀, hρ₀⟩ := eventually_atTop.mp hev_all
  refine ⟨ρ₀, δ, hδ_pos, fun ρ r n hρ_ge hρ_le_δr hn => ?_⟩
  obtain ⟨hρ8, hm_frac, hexp_bound, hlog_bound⟩ := hρ₀ ρ hρ_ge
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by exact_mod_cast (by omega : 0 < ρ)
  have hlog_gt1 : 1 < Real.log (ρ : ℝ) := by
    have h8 : (8 : ℝ) ≤ (ρ : ℝ) := by exact_mod_cast hρ8
    have hexp1 : Real.exp 1 < (ρ : ℝ) := lt_of_lt_of_le (lt_trans Real.exp_one_lt_d9 (by norm_num)) h8
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (ρ : ℝ) := Real.log_lt_log (Real.exp_pos 1) hexp1
  have hr_pos : (0 : ℝ) < (r : ℝ) := by
    nlinarith [show (0 : ℝ) ≤ (r : ℝ) from by positivity]
  have h4ρ_le_r : 4 * ρ ≤ r := by
    have : (4 : ℝ) * (ρ : ℝ) ≤ (r : ℝ) := by nlinarith
    exact_mod_cast this
  have hgoal_mono : Real.exp ((1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ)) * (1 + ε') * (ρ : ℝ) * Real.log (ρ : ℝ) ≤
      Real.exp ((1 + ε) * (ρ : ℝ) ^ 2 / (r : ℝ)) * (1 + ε) * (ρ : ℝ) * Real.log (ρ : ℝ) := by
    have hexp_le : Real.exp ((1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ)) ≤
        Real.exp ((1 + ε) * (ρ : ℝ) ^ 2 / (r : ℝ)) := by
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (le_of_lt hr_pos)
    have hmul_le : Real.exp ((1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ)) * (1 + ε') ≤
        Real.exp ((1 + ε) * (ρ : ℝ) ^ 2 / (r : ℝ)) * (1 + ε) :=
      mul_le_mul hexp_le (by linarith) (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul_le (by positivity)) (by positivity)
  suffices hmain : ((r + ρ).choose ρ : ℝ) * turanRatio n (r + ρ) r ≤
      Real.exp ((1 + ε') * (ρ : ℝ) ^ 2 / (r : ℝ)) * (1 + ε') * (ρ : ℝ) * Real.log (ρ : ℝ) from
    hmain.trans hgoal_mono
  by_cases hcase : (r : ℝ) ≤ 2 * (ρ : ℝ) * Real.log (ρ : ℝ)
  · exact growing_shift_case1 hε'_pos hρ8 hlog_bound hρ_le_δr h4ρ_le_r hn hcase
  · exact growing_shift_case2 hε'_pos hε'_le1 hρ8 hm_frac hexp_bound hlog_bound hρ_le_δr h4ρ_le_r hn (lt_of_not_ge hcase)

end

end TruthMines.CalibratedTuranSystems
