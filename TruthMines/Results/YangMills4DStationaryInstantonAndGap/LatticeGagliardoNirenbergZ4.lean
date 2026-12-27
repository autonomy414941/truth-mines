/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.DiscreteGagliardoNirenbergZ4
public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.Statement

/-!
# Self-Contained Lattice `ℓ³` Gagliardo–Nirenberg Inequality on `ℤ⁴`

Derives the unconditional `ℓ²(ℤ⁴) → ℓ³(ℤ⁴)` discrete Gagliardo–Nirenberg inequality with rational
leading constant `3903 / 50000 = 0.07806` (improving on `1001 / 12500 = 0.08008`) directly from
the 4D Gaussian Knothe–Rosenblatt optimal-transport continuum/cellwise theorem
`discrete_gagliardo_nirenberg_L3_Z4` (`cGN4D = (6561 * √6) / (65536 * π) ≈ 0.07805772`),
automatically establishing `BddAbove (Set.range h)` and discrete gradient `ℓ²` summability from
`Summable (fun x : SiteZ4 => h x ^ 2)`.
-/

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap

open TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.Results.YangMills4DStationaryGap
open scoped BigOperators

/-- Rational upper bound `cGN4D = (6561 * √6) / (65536 * π) < 3903 / 50000`. -/
public theorem cGN4D_lt_rational : cGN4D < (3903 / 50000 : ℝ) := by
  unfold cGN4D
  have hpi : (3141592 / 1000000 : ℝ) < Real.pi := by
    have h := Real.pi_gt_d6
    norm_num at h ⊢
    exact h
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hden_pos : (0 : ℝ) < 65536 * Real.pi := by positivity
  rw [div_lt_iff₀ hden_pos]
  have hsqrt : (50000 : ℝ) * (6561 * Real.sqrt 6) < 3903 * 65536 * (3141592 / 1000000) := by
    have hsq : ((50000 : ℝ) * (6561 * Real.sqrt 6)) ^ 2 <
        (3903 * 65536 * (3141592 / 1000000 : ℝ)) ^ 2 := by
      have hs6 : Real.sqrt 6 ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
      calc ((50000 : ℝ) * (6561 * Real.sqrt 6)) ^ 2
          = (50000 * 6561 : ℝ) ^ 2 * Real.sqrt 6 ^ 2 := by ring
        _ = (50000 * 6561 : ℝ) ^ 2 * 6 := by rw [hs6]
        _ < (3903 * 65536 * (3141592 / 1000000 : ℝ)) ^ 2 := by norm_num
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  have hrhs : (3903 / 50000 : ℝ) * (65536 * (3141592 / 1000000)) <
      (3903 / 50000 : ℝ) * (65536 * Real.pi) := by
    have h1 : 65536 * (3141592 / 1000000 : ℝ) < 65536 * Real.pi :=
      mul_lt_mul_of_pos_left hpi (by norm_num)
    exact mul_lt_mul_of_pos_left h1 (by norm_num)
  linarith

/-- Translation equivalence `x ↦ shiftSiteZ4 x i` on `SiteZ4`. -/
def shiftSiteZ4Equiv (i : Fin 4) : SiteZ4 ≃ SiteZ4 where
  toFun x := shiftSiteZ4 x i
  invFun x := unShiftSiteZ4 x i
  left_inv x := by
    ext μ
    by_cases h : μ = i
    · subst h; simp [shiftSiteZ4, unShiftSiteZ4]
    · simp [shiftSiteZ4, unShiftSiteZ4, h]
  right_inv x := by
    ext μ
    by_cases h : μ = i
    · subst h; simp [shiftSiteZ4, unShiftSiteZ4]
    · simp [shiftSiteZ4, unShiftSiteZ4, h]

/-- Nonnegative `ℓ²(ℤ⁴)` functions are uniformly bounded above by their `ℓ²` norm. -/
public theorem bddAbove_of_nonneg_summable_sq {h : SiteZ4 → ℝ}
    (hh_nn : ∀ x : SiteZ4, 0 ≤ h x)
    (hsum : Summable (fun x : SiteZ4 => h x ^ 2)) :
    BddAbove (Set.range h) := by
  refine ⟨Real.sqrt (∑' x : SiteZ4, h x ^ 2), ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [← Real.sqrt_sq (hh_nn x)]
  exact Real.sqrt_le_sqrt (hsum.le_tsum x (fun y _ => sq_nonneg (h y)))

/-- Every `h ∈ ℓ²(ℤ⁴)` has square-summable forward discrete gradient on `ℤ⁴`. -/
public theorem summable_grad_sq_of_summable_sq {h : SiteZ4 → ℝ}
    (hsum : Summable (fun x : SiteZ4 => h x ^ 2)) :
    Summable (fun x : SiteZ4 => ∑ i : Fin 4, (h (shiftSiteZ4 x i) - h x) ^ 2) := by
  refine summable_sum fun i _ => ?_
  have hshift : Summable (fun x : SiteZ4 => h (shiftSiteZ4 x i) ^ 2) :=
    (shiftSiteZ4Equiv i).summable_iff.mpr hsum
  have hdom : Summable (fun x : SiteZ4 => 2 * h (shiftSiteZ4 x i) ^ 2 + 2 * h x ^ 2) :=
    (hshift.mul_left 2).add (hsum.mul_left 2)
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun x => ?_) hdom
  nlinarith [sq_nonneg (h (shiftSiteZ4 x i) + h x)]

/-- Explicit upper-bound form of the rational discrete `ℓ³` Gagliardo–Nirenberg inequality on `ℤ⁴`
with constant `3903 / 50000 < 1001 / 12500`. -/
public theorem lattice_gagliardo_nirenberg_L3_Z4_of_le
    {h : SiteZ4 → ℝ} (hh_nn : ∀ x : SiteZ4, 0 ≤ h x)
    {M_inf : ℝ} (hh_le : ∀ x : SiteZ4, h x ≤ M_inf)
    (hsum_h2 : Summable (fun x : SiteZ4 => h x ^ 2)) :
    Summable (fun x : SiteZ4 => h x ^ 3) ∧
      (∑' x : SiteZ4, h x ^ 3) ≤
        ((3903 / 50000 : ℝ) * Real.sqrt (∑' x : SiteZ4, h x ^ 2) +
          (1 / 2 : ℝ) * M_inf) *
        (∑' x : SiteZ4, ∑ i : Fin 4, (h (shiftSiteZ4 x i) - h x) ^ 2) := by
  have hsum_dh := summable_grad_sq_of_summable_sq hsum_h2
  obtain ⟨hsum3, hgn⟩ :=
    discrete_gagliardo_nirenberg_L3_Z4 zero_lt_one le_rfl hh_nn hh_le hsum_h2 hsum_dh
  refine ⟨hsum3, le_trans hgn ?_⟩
  have hD_nn : 0 ≤ ∑' x : SiteZ4, ∑ i : Fin 4, (h (shiftSiteZ4 x i) - h x) ^ 2 :=
    tsum_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  refine mul_le_mul_of_nonneg_right ?_ hD_nn
  have hc : cGN4D ≤ (3903 / 50000 : ℝ) := le_of_lt cGN4D_lt_rational
  have h1 : (cGN4D / 1) * Real.sqrt (∑' x : SiteZ4, h x ^ 2) ≤
      (3903 / 50000 : ℝ) * Real.sqrt (∑' x : SiteZ4, h x ^ 2) := by
    rw [div_one]
    exact mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _)
  linarith

/-- Self-contained `⨆`-form discrete `ℓ³` Gagliardo–Nirenberg inequality on `ℤ⁴` with leading
constant `3903 / 50000 = 0.07806` (and hence `1001 / 12500 = 0.08008`). -/
public theorem lattice_gagliardo_nirenberg_L3_Z4
    {h : SiteZ4 → ℝ} (hh_nn : ∀ x : SiteZ4, 0 ≤ h x)
    (hsum_h2 : Summable (fun x : SiteZ4 => h x ^ 2)) :
    Summable (fun x : SiteZ4 => h x ^ 3) ∧
      (∑' x : SiteZ4, h x ^ 3) ≤
        ((3903 / 50000 : ℝ) * Real.sqrt (∑' x : SiteZ4, h x ^ 2) +
          (1 / 2 : ℝ) * (⨆ x : SiteZ4, h x)) *
        (∑' x : SiteZ4, ∑ i : Fin 4, (h (shiftSiteZ4 x i) - h x) ^ 2) :=
  lattice_gagliardo_nirenberg_L3_Z4_of_le hh_nn
    (fun x => le_ciSup (bddAbove_of_nonneg_summable_sq hh_nn hsum_h2) x) hsum_h2

end TruthMines.Results.YangMills4DStationaryInstantonAndGap
