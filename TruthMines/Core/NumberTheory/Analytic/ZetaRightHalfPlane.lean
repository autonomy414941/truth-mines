/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Analytic.ZetaVerticalBounds
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # An absolute Dirichlet-series bound for Riemann zeta -/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Analytic.ZetaVerticalBounds

open Filter MeasureTheory Set Complex
open scoped BigOperators Topology ComplexConjugate Real

noncomputable section

/-- In the half-plane of absolute convergence, the norm of Riemann zeta is at most
`1 + (Re(s) - 1)⁻¹`, by comparison of its Dirichlet series with the integral. -/
lemma norm_riemannZeta_le_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    ‖riemannZeta s‖ ≤ (1 / (s.re - 1)) + 1 := by
  have h1 : Summable (fun n : ℕ => ((n : ℝ) ^ (-s.re))) :=
    (Real.summable_nat_rpow (p := -s.re)).mpr (by linarith)
  have h2 : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (-s.re))) :=
    (summable_nat_add_iff 1).mpr h1
  have hterm : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ ≤ (((n + 1 : ℕ) : ℝ) ^ (-s.re)) := by
    intro n
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    have hc : ((n : ℂ) + 1) = (((n + 1 : ℕ) : ℝ) : ℂ) := by push_cast; ring
    rw [hc, one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hpos, ← Real.rpow_neg hpos.le]
  have hsumm_c : Summable (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) ^ s) :=
    Summable.of_norm_bounded h2 hterm
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  have hpartial : ∀ M : ℕ,
      ∑ n ∈ Finset.range M, (((n + 1 : ℕ) : ℝ) ^ (-s.re)) ≤ 1 + (1 / (s.re - 1)) := by
    intro M
    induction M with
    | zero =>
      simp only [Finset.sum_range_zero]
      have hpos0 : 0 < s.re - 1 := by linarith
      have : 0 ≤ 1 / (s.re - 1) := by positivity
      linarith
    | succ M ih =>
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp only [Finset.sum_range_one, zero_add, Nat.cast_one, Real.one_rpow]
        have hpos0 : 0 < s.re - 1 := by linarith
        have : 0 ≤ 1 / (s.re - 1) := by positivity
        linarith
      · have htele : ∀ m : ℕ, 1 ≤ m →
            (((m + 1 : ℕ) : ℝ) ^ (-s.re)) ≤
              (((m : ℝ) ^ (1 - s.re)) - (((m + 1 : ℕ) : ℝ) ^ (1 - s.re))) / (s.re - 1) := by
          intro m hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
          have hsub_pos : 0 < s.re - 1 := by linarith
          have hderiv : ∀ x ∈ Set.uIcc (m : ℝ) ((m : ℝ) + 1),
              HasDerivAt (fun t : ℝ => -(t ^ (1 - s.re)) / (s.re - 1)) (x ^ (-s.re)) x := by
            intro x hx
            rw [Set.uIcc_of_le (by linarith)] at hx
            have hx_pos : 0 < x := lt_of_lt_of_le hm_pos hx.1
            have hd := ((Real.hasDerivAt_rpow_const (p := 1 - s.re) (Or.inl hx_pos.ne')).neg).div_const (s.re - 1)
            refine hd.congr_deriv ?_
            have hexp : 1 - s.re - 1 = -s.re := by ring
            rw [hexp]
            field_simp [hsub_pos.ne']
            ring
          have hint : IntervalIntegrable (fun x : ℝ => x ^ (-s.re)) volume (m : ℝ) ((m : ℝ) + 1) := by
            rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)]
            refine (continuousOn_of_forall_continuousAt (fun x hx => ?_)).integrableOn_Icc
            exact Real.continuousAt_rpow_const x (-s.re) (Or.inl (lt_of_lt_of_le hm_pos hx.1).ne')
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
          have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          have hrhs : (-( ((m : ℝ) + 1) ^ (1 - s.re)) / (s.re - 1)) - (-( (m : ℝ) ^ (1 - s.re)) / (s.re - 1)) =
              (((m : ℝ) ^ (1 - s.re)) - (((m + 1 : ℕ) : ℝ) ^ (1 - s.re))) / (s.re - 1) := by
            rw [hcast]; ring
          rw [← hrhs, ← hftc]
          have hconst : (((m + 1 : ℕ) : ℝ) ^ (-s.re)) =
              ∫ _x : ℝ in (m : ℝ)..((m : ℝ) + 1), (((m + 1 : ℕ) : ℝ) ^ (-s.re)) := by simp
          rw [hconst]
          refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const hint (fun x hx => ?_)
          rw [hcast]
          exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hm_pos hx.1) hx.2 (by linarith)
        have hsum_tele : ∀ K : ℕ,
            ∑ n ∈ Finset.range (K + 1), (((n + 1 : ℕ) : ℝ) ^ (-s.re)) ≤
              1 + (1 - (((K + 1 : ℕ) : ℝ) ^ (1 - s.re))) / (s.re - 1) := by
          intro K
          induction K with
          | zero => simp
          | succ K ihK =>
            rw [Finset.sum_range_succ]
            have ht := htele (K + 1) (by omega)
            have hcombine :
                (1 - (((K + 1 : ℕ) : ℝ) ^ (1 - s.re))) / (s.re - 1) +
                  ((((K + 1 : ℕ) : ℝ) ^ (1 - s.re)) - (((K + 1 + 1 : ℕ) : ℝ) ^ (1 - s.re))) / (s.re - 1) =
                (1 - (((K + 1 + 1 : ℕ) : ℝ) ^ (1 - s.re))) / (s.re - 1) := by ring
            linarith
        have hst := hsum_tele M
        have hnonneg : 0 ≤ (((M + 1 : ℕ) : ℝ) ^ (1 - s.re)) / (s.re - 1) :=
          div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) (by linarith)
        have hdiv_eq : (1 - (((M + 1 : ℕ) : ℝ) ^ (1 - s.re))) / (s.re - 1) =
            1 / (s.re - 1) - (((M + 1 : ℕ) : ℝ) ^ (1 - s.re)) / (s.re - 1) := by ring
        linarith
  calc
    ‖∑' n : ℕ, (1 : ℂ) / ((n : ℂ) + 1) ^ s‖
        ≤ ∑' n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ := norm_tsum_le_tsum_norm hsumm_c.norm
    _ ≤ ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) ^ (-s.re)) := Summable.tsum_le_tsum hterm hsumm_c.norm h2
    _ ≤ 1 / (s.re - 1) + 1 := by
      have hlim := le_of_tendsto h2.hasSum.tendsto_sum_nat (Eventually.of_forall hpartial)
      linarith

end TruthMines.Core.NumberTheory.Analytic.ZetaVerticalBounds
