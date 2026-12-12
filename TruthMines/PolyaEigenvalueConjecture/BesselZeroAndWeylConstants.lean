import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.NumberTheory.ZetaValues

/-!
# Weyl Constants, Szegő–Weinberger Volume Thresholds, Bessel Zeros, and the `ζ(3)` Forest Constant

This module develops the analytic constants and infinite-series identities underlying our improved
convex Neumann counting bounds and Pólya reductions across all dimensions `d ≥ 2`:

* **Euclidean Weyl Constants and Szegő–Weinberger Threshold Sequence (`two_le_szegoWeinbergerRatio`)**:
  defines the Euclidean unit-ball volume `unitBallVolume d = π^{d/2} / Γ(d/2 + 1)`, Weyl constant
  `weylConstant d = unitBallVolume d / (2π)^d`, Kröger factor `krogerFactor d = 2 / (d + 2)`, and
  Szegő–Weinberger ratio `szegoWeinbergerRatio d = 2^{d-1} Γ(d/2 + 1)^2 (d + 2)^{1 - d/2}`, proving
  the exact reciprocity identity and `2 ≤ szegoWeinbergerRatio d` for all `d ≥ 2` via two-step
  natural-power Bernoulli induction.
* **Exact `ζ(3)` / `π²` Nearest-Neighbor Forest Constant (`hasSum_forestLadderConstant`)**:
  defines `aperyZetaThree = ∑' n : ℕ, 1 / (n + 1)^3` and
  `forestLadderConstant = 2 * aperyZetaThree - π^2 / 3 + 1`, proves the exact infinite-series
  evaluations
  `∑' m : ℕ, 2 / ((m + 2)^3 * (m + 3)) = forestLadderConstant` and
  `∑' m : ℕ, (1 / (m + 2)^2 - 1 / (m + 3)^2) * (1 - 2 / (m + 3)) = forestLadderConstant`,
  and certifies `1141 / 10000 < forestLadderConstant ∧ forestLadderConstant < 1143 / 10000`
  (in particular `1 / 9 < forestLadderConstant`, more than doubling the single-cut factor `1 / 18`).
* **Universal Discrete Ladder Inequality (`forestLadderConstant_lt_normalizedLadderSum`)**:
  proves that for every integer `N ≥ 2`,
  `forestLadderConstant < (1 / N) * ∑ j ∈ Finset.Icc 2 N, 1 / (ladderScale N j)^2`,
  where `ladderScale N j = 2 + (N - j) / ((j + 1) / 2)`.
* **Mathlib `Complex.besselJ` Half-Order Zero (`besselJ_half_pi_eq_zero`)**:
  connects directly to Mathlib's `Complex.besselJ` to verify `Complex.besselJ (1 / 2) π = 0`
  (`j_3 = π`, the exact three-dimensional ball Bessel constant).
-/

set_option autoImplicit false

open scoped BigOperators Topology
open Filter

namespace TruthMines.PolyaEigenvalueConjecture

noncomputable section

/-! ## Section 1. Unit-Ball Volume, Weyl Constant, and Szegő–Weinberger Ratio `A_d ≥ 2` -/

/-- Volume `ω_d = π^{d/2} / Γ(d/2 + 1)` of the unit ball in `ℝ^d`. -/
def unitBallVolume (d : ℕ) : ℝ :=
  Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 + 1)

/-- Classical Weyl phase-space constant `C_W(d) = ω_d / (2π)^d`. -/
def weylConstant (d : ℕ) : ℝ :=
  unitBallVolume d / (2 * Real.pi) ^ d

/-- Kröger's universal Riesz-1 / counting factor `2 / (d + 2)`. -/
def krogerFactor (d : ℕ) : ℝ :=
  2 / ((d : ℝ) + 2)

/-- Szegő–Weinberger single-mode threshold sequence
`A_d = 2^{d - 1} Γ(d/2 + 1)^2 (d + 2)^{1 - d/2}`. -/
def szegoWeinbergerRatio (d : ℕ) : ℝ :=
  (2 : ℝ) ^ (d - 1) * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 * ((d : ℝ) + 2) ^ (1 - (d : ℝ) / 2)

lemma gamma_half_dim_add_one_pos (d : ℕ) : 0 < Real.Gamma ((d : ℝ) / 2 + 1) :=
  Real.Gamma_pos_of_pos (by positivity)

lemma unitBallVolume_pos (d : ℕ) : 0 < unitBallVolume d := by
  unfold unitBallVolume
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (gamma_half_dim_add_one_pos d)

lemma weylConstant_pos (d : ℕ) : 0 < weylConstant d := by
  unfold weylConstant
  have h2pi : 0 < (2 * Real.pi) ^ d := pow_pos (mul_pos two_pos Real.pi_pos) d
  exact div_pos (unitBallVolume_pos d) h2pi

lemma krogerFactor_pos (d : ℕ) : 0 < krogerFactor d := by
  unfold krogerFactor
  positivity

lemma szegoWeinbergerRatio_pos (d : ℕ) : 0 < szegoWeinbergerRatio d := by
  unfold szegoWeinbergerRatio
  have h1 : 0 < (2 : ℝ) ^ (d - 1) := by positivity
  have h2 : 0 < Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 := sq_pos_of_pos (gamma_half_dim_add_one_pos d)
  have h3 : 0 < ((d : ℝ) + 2) ^ (1 - (d : ℝ) / 2) := Real.rpow_pos_of_pos (by positivity) _
  positivity

/-- Exact reciprocity between the Szegő–Weinberger first positive eigenvalue bound
`|Ω| λ^{d/2} < (d + 2)^{d/2} ω_d` and `1 / szegoWeinbergerRatio d`. -/
theorem kroger_weyl_szegoWeinberger_reciprocity {d : ℕ} (hd : 1 ≤ d) :
    krogerFactor d * weylConstant d * (((d : ℝ) + 2) ^ ((d : ℝ) / 2) * unitBallVolume d) =
      1 / szegoWeinbergerRatio d := by
  unfold krogerFactor weylConstant unitBallVolume szegoWeinbergerRatio
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hd2_pos : 0 < (d : ℝ) + 2 := by positivity
  have hg_ne : Real.Gamma ((d : ℝ) / 2 + 1) ≠ 0 := ne_of_gt (gamma_half_dim_add_one_pos d)
  have hpi_sq : Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ ((d : ℝ) / 2) = Real.pi ^ d := by
    rw [← Real.rpow_add hpi_pos, add_halves, Real.rpow_natCast]
  have h2pi_pow : (2 * Real.pi) ^ d = (2 : ℝ) ^ d * Real.pi ^ d := mul_pow 2 Real.pi d
  have h2_pow : (2 : ℝ) ^ d = 2 * (2 : ℝ) ^ (d - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hd, pow_succ, mul_comm]
  have hd2_rpow : ((d : ℝ) + 2) ^ ((d : ℝ) / 2) * ((d : ℝ) + 2) ^ (1 - (d : ℝ) / 2) =
      (d : ℝ) + 2 := by
    rw [← Real.rpow_add hd2_pos]
    have hexp : (d : ℝ) / 2 + (1 - (d : ℝ) / 2) = 1 := by ring
    rw [hexp, Real.rpow_one]
  have hpi_pow_ne : Real.pi ^ d ≠ 0 := pow_ne_zero d (ne_of_gt hpi_pos)
  have h2_dm1_ne : (2 : ℝ) ^ (d - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hd2_ne : (d : ℝ) + 2 ≠ 0 := ne_of_gt hd2_pos
  have hd2_rp_ne : ((d : ℝ) + 2) ^ (1 - (d : ℝ) / 2) ≠ 0 :=
    ne_of_gt (Real.rpow_pos_of_pos hd2_pos _)
  rw [h2pi_pow, h2_pow]
  field_simp
  have h1m : ((2 : ℝ) - (d : ℝ)) / 2 = 1 - (d : ℝ) / 2 := by ring
  rw [sq, h1m]
  calc Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ ((d : ℝ) / 2) * ((d : ℝ) + 2) ^ ((d : ℝ) / 2) *
        ((d : ℝ) + 2) ^ (1 - (d : ℝ) / 2)
      = (Real.pi ^ ((d : ℝ) / 2) * Real.pi ^ ((d : ℝ) / 2)) *
        (((d : ℝ) + 2) ^ ((d : ℝ) / 2) * ((d : ℝ) + 2) ^ (1 - (d : ℝ) / 2)) := by ring
    _ = Real.pi ^ d * ((d : ℝ) + 2) := by rw [hpi_sq, hd2_rpow]
    _ = ((d : ℝ) + 2) * Real.pi ^ d := mul_comm _ _

lemma szegoWeinbergerRatio_two : szegoWeinbergerRatio 2 = 2 := by
  unfold szegoWeinbergerRatio
  norm_num [Real.Gamma_two]

lemma szegoWeinbergerRatio_three_gt_two : 2 ≤ szegoWeinbergerRatio 3 := by
  unfold szegoWeinbergerRatio
  push_cast
  have hg52 : Real.Gamma ((3 : ℝ) / 2 + 1) = (3 / 4 : ℝ) * √Real.pi := by
    have h1 : ((3 : ℝ) / 2 + 1) = (3 / 2 : ℝ) + 1 := rfl
    have h2 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h1, Real.Gamma_add_one (by norm_num), h2, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    ring
  have hexp : (1 - (3 : ℝ) / 2) = -(1 / 2 : ℝ) := by norm_num
  have h5_rpow : ((3 : ℝ) + 2) ^ (1 - (3 : ℝ) / 2) = (√(5 : ℝ))⁻¹ := by
    have h5 : (3 : ℝ) + 2 = 5 := by norm_num
    rw [h5, hexp, Real.rpow_neg (by norm_num), Real.sqrt_eq_rpow]
  rw [hg52, h5_rpow, mul_pow, Real.sq_sqrt (le_of_lt Real.pi_pos)]
  have hsqrt5_lt : √(5 : ℝ) < 9 / 4 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9 / 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt5_pos : 0 < √(5 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  rw [show (2 : ℝ) ^ 2 * ((3 / 4) ^ 2 * Real.pi) * (√(5 : ℝ))⁻¹ =
      (9 * Real.pi / 4) / √(5 : ℝ) by ring]
  rw [le_div_iff₀ hsqrt5_pos]
  linarith

lemma szegoWeinbergerRatio_add_two_ge {d : ℕ} (hd : 2 ≤ d) :
    szegoWeinbergerRatio d ≤ szegoWeinbergerRatio (d + 2) := by
  unfold szegoWeinbergerRatio
  have hd_r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hx_pos : 0 < (d : ℝ) + 2 := by linarith
  have hy_pos : 0 < (d : ℝ) + 4 := by linarith
  have hpow2 : (2 : ℝ) ^ (d + 2 - 1) = 4 * (2 : ℝ) ^ (d - 1) := by
    have hsub : d + 2 - 1 = (d - 1) + 2 := by omega
    rw [hsub, pow_add]; ring
  have hgamma : Real.Gamma (((d + 2 : ℕ) : ℝ) / 2 + 1) =
      (((d : ℝ) + 2) / 2) * Real.Gamma ((d : ℝ) / 2 + 1) := by
    have harg : ((d + 2 : ℕ) : ℝ) / 2 + 1 = ((d : ℝ) / 2 + 1) + 1 := by push_cast; ring
    have hcoef : (d : ℝ) / 2 + 1 = ((d : ℝ) + 2) / 2 := by ring
    rw [harg, Real.Gamma_add_one (by positivity), hcoef]
  have hrpow_split : (((d + 2 : ℕ) : ℝ) + 2) ^ (1 - ((d + 2 : ℕ) : ℝ) / 2) =
      ((d : ℝ) + 4) ^ (-(d : ℝ) / 2) := by
    have hbase : ((d + 2 : ℕ) : ℝ) + 2 = (d : ℝ) + 4 := by push_cast; ring
    have hexp : 1 - ((d + 2 : ℕ) : ℝ) / 2 = -(d : ℝ) / 2 := by push_cast; ring
    rw [hbase, hexp]
  have hx_split : ((d : ℝ) + 2) ^ (2 : ℕ) =
      ((d : ℝ) + 2) ^ (1 - (d : ℝ) / 2) * (((d : ℝ) + 2) * ((d : ℝ) + 2) ^ ((d : ℝ) / 2)) := by
    have h1 : ((d : ℝ) + 2) ^ (1 - (d : ℝ) / 2) * ((d : ℝ) + 2) ^ ((d : ℝ) / 2) =
        (d : ℝ) + 2 := by
      rw [← Real.rpow_add hx_pos, show (1 - (d : ℝ) / 2) + (d : ℝ) / 2 = 1 by ring, Real.rpow_one]
    calc ((d : ℝ) + 2) ^ (2 : ℕ) = ((d : ℝ) + 2) * ((d : ℝ) + 2) := sq _
      _ = (((d : ℝ) + 2) ^ (1 - (d : ℝ) / 2) * ((d : ℝ) + 2) ^ ((d : ℝ) / 2)) * ((d : ℝ) + 2) := by
        rw [h1]
      _ = ((d : ℝ) + 2) ^ (1 - (d : ℝ) / 2) * (((d : ℝ) + 2) * ((d : ℝ) + 2) ^ ((d : ℝ) / 2)) := by
        ring
  have hdiv_rpow : ((d : ℝ) + 2) ^ ((d : ℝ) / 2) * ((d : ℝ) + 4) ^ (-(d : ℝ) / 2) =
      (((d : ℝ) + 2) / ((d : ℝ) + 4)) ^ ((d : ℝ) / 2) := by
    rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg (le_of_lt hy_pos),
      ← div_eq_mul_inv, Real.div_rpow (le_of_lt hx_pos) (le_of_lt hy_pos)]
  let k : ℕ := (d + 1) / 2
  have hk_ge : (d : ℝ) / 2 ≤ (k : ℝ) := by
    have h2k : d ≤ 2 * k := by dsimp [k]; omega
    have h2k_r : (d : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast h2k
    linarith
  have hk_le : 2 * (k : ℝ) ≤ (d : ℝ) + 1 := by
    have h2k : 2 * k ≤ d + 1 := by dsimp [k]; omega
    exact_mod_cast h2k
  have hfrac_pos : 0 < ((d : ℝ) + 2) / ((d : ℝ) + 4) := div_pos hx_pos hy_pos
  have hfrac_le1 : ((d : ℝ) + 2) / ((d : ℝ) + 4) ≤ 1 := (div_le_one hy_pos).mpr (by linarith)
  have hrpow_ge_pow : (((d : ℝ) + 2) / ((d : ℝ) + 4)) ^ (k : ℕ) ≤
      (((d : ℝ) + 2) / ((d : ℝ) + 4)) ^ ((d : ℝ) / 2) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hfrac_pos hfrac_le1 hk_ge
  have hbern : 3 / ((d : ℝ) + 4) ≤ (((d : ℝ) + 2) / ((d : ℝ) + 4)) ^ (k : ℕ) := by
    have hrew : ((d : ℝ) + 2) / ((d : ℝ) + 4) = 1 + (-2 / ((d : ℝ) + 4)) := by
      field_simp; ring
    have hge_m1 : (-2 : ℝ) ≤ -2 / ((d : ℝ) + 4) := by
      rw [le_div_iff₀ hy_pos]; linarith
    rw [hrew]
    have hb := one_add_mul_le_pow hge_m1 k
    have hlin : 3 / ((d : ℝ) + 4) ≤ 1 + (k : ℝ) * (-2 / ((d : ℝ) + 4)) := by
      rw [show 1 + (k : ℝ) * (-2 / ((d : ℝ) + 4)) =
          ((d : ℝ) + 4 - 2 * (k : ℝ)) / ((d : ℝ) + 4) by field_simp; ring]
      exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hy_pos)
    exact hlin.trans hb
  have hmult_ge1 : 1 ≤ ((d : ℝ) + 2) * (((d : ℝ) + 2) / ((d : ℝ) + 4)) ^ ((d : ℝ) / 2) := by
    have h1 : 1 ≤ ((d : ℝ) + 2) * (3 / ((d : ℝ) + 4)) := by
      rw [mul_div_assoc', one_le_div hy_pos]; linarith
    exact h1.trans (mul_le_mul_of_nonneg_left (hbern.trans hrpow_ge_pow) (le_of_lt hx_pos))
  rw [hpow2, hgamma, hrpow_split]
  have hfact : 4 * (2 : ℝ) ^ (d - 1) * ((((d : ℝ) + 2) / 2) * Real.Gamma ((d : ℝ) / 2 + 1)) ^ 2 *
        ((d : ℝ) + 4) ^ (-(d : ℝ) / 2) =
      ((2 : ℝ) ^ (d - 1) * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 * ((d : ℝ) + 2) ^ (1 - (d : ℝ) / 2)) *
        (((d : ℝ) + 2) * (((d : ℝ) + 2) / ((d : ℝ) + 4)) ^ ((d : ℝ) / 2)) := by
    have h4 : 4 * (2 : ℝ) ^ (d - 1) * ((((d : ℝ) + 2) / 2) * Real.Gamma ((d : ℝ) / 2 + 1)) ^ 2 =
        (2 : ℝ) ^ (d - 1) * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 * ((d : ℝ) + 2) ^ (2 : ℕ) := by ring
    rw [h4, hx_split, ← hdiv_rpow]
    ring
  rw [hfact]
  have hbase_pos : 0 ≤ (2 : ℝ) ^ (d - 1) * Real.Gamma ((d : ℝ) / 2 + 1) ^ 2 *
      ((d : ℝ) + 2) ^ (1 - (d : ℝ) / 2) := le_of_lt (szegoWeinbergerRatio_pos d)
  exact le_mul_of_one_le_right hbase_pos hmult_ge1

/-- **Universal Szegő–Weinberger Volume Threshold (`A_d ≥ 2` for all `d ≥ 2`)**. -/
theorem two_le_szegoWeinbergerRatio {d : ℕ} (hd : 2 ≤ d) :
    2 ≤ szegoWeinbergerRatio d := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
  by_cases hd2 : d = 2
  · rw [hd2, szegoWeinbergerRatio_two]
  by_cases hd3 : d = 3
  · rw [hd3]; exact szegoWeinbergerRatio_three_gt_two
  have hd4 : 4 ≤ d := by omega
  have hprev := ih (d - 2) (by omega) (by omega)
  have hstep := szegoWeinbergerRatio_add_two_ge (d := d - 2) (by omega)
  have hadd : d - 2 + 2 = d := by omega
  rw [hadd] at hstep
  exact hprev.trans hstep

/-! ## Section 2. Exact `ζ(3)` / `π²` Nearest-Neighbor Forest Constant and Rational Enclosures -/

/-- Apéry's constant `ζ(3) = ∑' n : ℕ, 1 / (n + 1)^3`. -/
def aperyZetaThree : ℝ :=
  ∑' n : ℕ, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3

/-- Exact asymptotic Riesz-mean saving constant from the Nearest-Neighbor Forest Ladder:
`Σ_* = 2 ζ(3) - π² / 3 + 1 ≈ 0.1142456726...` (more than twice `1 / 18 ≈ 0.055555...`). -/
def forestLadderConstant : ℝ :=
  2 * aperyZetaThree - Real.pi ^ 2 / 3 + 1

lemma summable_shift_pow {p k : ℕ} (hp : 1 < p) :
    Summable (fun n : ℕ => (1 : ℝ) / ((n + k : ℕ) : ℝ) ^ p) := by
  have hs : Summable (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ p) :=
    Real.summable_one_div_nat_pow.mpr hp
  exact (summable_nat_add_iff k).mpr hs

lemma hasSum_aperyZetaThree :
    HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3) aperyZetaThree :=
  (summable_shift_pow (p := 3) (k := 1) (by decide)).hasSum

lemma hasSum_shift_sub {f : ℕ → ℝ} {S : ℝ} (hf : HasSum f S) (k : ℕ) :
    HasSum (fun n : ℕ => f (n + k)) (S - ∑ i ∈ Finset.range k, f i) := by
  have heq : S = (S - ∑ i ∈ Finset.range k, f i) + ∑ i ∈ Finset.range k, f i := by ring
  rw [heq] at hf
  exact (hasSum_nat_add_iff k).mpr hf

lemma hasSum_aperyZetaThree_from_two :
    HasSum (fun m : ℕ => (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 3) (aperyZetaThree - 1) := by
  have hshift := hasSum_shift_sub hasSum_aperyZetaThree 1
  simp only [Finset.sum_range_one, zero_add, Nat.cast_one, one_pow, div_one] at hshift
  exact hshift

lemma hasSum_zeta_two_from_two :
    HasSum (fun m : ℕ => (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6 - 1) := by
  have hshift := hasSum_shift_sub hasSum_zeta_two 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    one_pow, div_one] at hshift
  have hz0 : (1 : ℝ) / (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [hz0, zero_add, zero_add] at hshift
  exact hshift

lemma hasSum_telescoping_nonneg {g : ℕ → ℝ} (hanti : Antitone g)
    (htend : Tendsto g atTop (𝓝 0)) :
    HasSum (fun m : ℕ => g m - g (m + 1)) (g 0) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => sub_nonneg.mpr (hanti (Nat.le_succ m)))]
  have htel : ∀ n : ℕ, (∑ m ∈ Finset.range n, (g m - g (m + 1))) = g 0 - g n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  simp_rw [htel]
  simpa using tendsto_const_nhds.sub htend

lemma tendsto_one_div_add_const_pow_zero (k p : ℕ) (hp : 1 ≤ p) :
    Tendsto (fun m : ℕ => (1 : ℝ) / ((m + k : ℕ) : ℝ) ^ p) atTop (𝓝 0) := by
  have h1 : Tendsto (fun m : ℕ => ((m + k : ℕ) : ℝ)) atTop atTop := by
    have : (fun m : ℕ => ((m + k : ℕ) : ℝ)) = fun m : ℕ => (m : ℝ) + (k : ℝ) := by
      ext m; push_cast; ring
    rw [this]; exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hpow : Tendsto (fun m : ℕ => ((m + k : ℕ) : ℝ) ^ p) atTop atTop :=
    (tendsto_pow_atTop (by omega : p ≠ 0)).comp h1
  have hinv := tendsto_inv_atTop_zero.comp hpow
  simpa only [Function.comp_def, one_div] using hinv

lemma hasSum_reciprocal_diff_from_two :
    HasSum (fun m : ℕ => (1 : ℝ) / ((m + 2 : ℕ) : ℝ) - (1 : ℝ) / ((m + 3 : ℕ) : ℝ)) (1 / 2) := by
  let g : ℕ → ℝ := fun m => (1 : ℝ) / ((m + 2 : ℕ) : ℝ)
  have hanti : Antitone g := by
    intro a b hab
    dsimp [g]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 2)
  have htend : Tendsto g atTop (𝓝 0) := by
    simpa only [g, pow_one] using tendsto_one_div_add_const_pow_zero 2 1 (by decide)
  have h := hasSum_telescoping_nonneg hanti htend
  have hg0 : g 0 = 1 / 2 := rfl
  rw [hg0] at h
  exact h

/-- **Exact Infinite-Series Representation of `forestLadderConstant`**:
`∑' m ≥ 2, 2 / (m^3 (m + 1)) = 2 ζ(3) - π² / 3 + 1`. -/
theorem hasSum_forestLadderConstant :
    HasSum (fun m : ℕ => (2 : ℝ) / ((((m + 2 : ℕ) : ℝ) ^ 3) * ((m + 3 : ℕ) : ℝ)))
      forestLadderConstant := by
  have h1 := hasSum_aperyZetaThree_from_two.mul_left 2
  have h2 := hasSum_zeta_two_from_two.mul_left 2
  have h3 := hasSum_reciprocal_diff_from_two.mul_left 2
  have hcomb := (h1.sub h2).add h3
  have hval : 2 * (aperyZetaThree - 1) - 2 * (Real.pi ^ 2 / 6 - 1) + 2 * (1 / 2) =
      forestLadderConstant := by
    unfold forestLadderConstant; ring
  rw [hval] at hcomb
  refine hcomb.congr_fun (fun m => ?_)
  have hm2 : (((m + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hm3 : (((m + 3 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hstep : ((m + 3 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
  field_simp
  rw [hstep]
  ring

/-- **Abel-Summation Series Representation of `forestLadderConstant`**:
`∑' m ≥ 2, (1 / m² - 1 / (m + 1)²) * (1 - 2 / (m + 1)) = forestLadderConstant`. -/
theorem hasSum_abel_forestLadderConstant :
    HasSum (fun m : ℕ =>
        ((1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2 - (1 : ℝ) / ((m + 3 : ℕ) : ℝ) ^ 2) *
          (1 - (2 : ℝ) / ((m + 3 : ℕ) : ℝ)))
      forestLadderConstant := by
  let g1 : ℕ → ℝ := fun m => (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 2
  let g2 : ℕ → ℝ := fun m => (2 : ℝ) / ((m + 2 : ℕ) : ℝ) ^ 3
  have hanti1 : Antitone g1 := by
    intro a b hab; dsimp [g1]
    have ha : 0 < ((a + 2 : ℕ) : ℝ) := by positivity
    have hle : ((a + 2 : ℕ) : ℝ) ≤ ((b + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hab 2
    exact one_div_le_one_div_of_le (sq_pos_of_pos ha) (sq_le_sq' (by linarith) hle)
  have hanti2 : Antitone g2 := by
    intro a b hab; dsimp [g2]
    have ha : 0 < ((a + 2 : ℕ) : ℝ) := by positivity
    have hle : ((a + 2 : ℕ) : ℝ) ≤ ((b + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hab 2
    exact div_le_div_of_nonneg_left (by norm_num) (pow_pos ha 3) (pow_le_pow_left₀ (le_of_lt ha) hle 3)
  have ht1 : Tendsto g1 atTop (𝓝 0) := tendsto_one_div_add_const_pow_zero 2 2 (by decide)
  have ht2 : Tendsto g2 atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_const_pow_zero 2 3 (by decide)).const_mul 2
    simpa only [g2, mul_one_div, mul_zero] using h
  have hs1 := hasSum_telescoping_nonneg hanti1 ht1
  have hs2 := hasSum_telescoping_nonneg hanti2 ht2
  have h_tel : HasSum (fun m : ℕ => (g1 m - g2 m) - (g1 (m + 1) - g2 (m + 1))) 0 := by
    have hsub := hs1.sub hs2
    have h0 : g1 0 - g2 0 = 0 := by dsimp [g1, g2]; norm_num
    rw [h0] at hsub
    exact hsub.congr_fun (fun m => by ring)
  have hsum := hasSum_forestLadderConstant.add h_tel
  rw [add_zero] at hsum
  refine hsum.congr_fun (fun m => ?_)
  dsimp [g1, g2]
  have hm2 : (((m + 2 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hm3 : (((m + 3 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hstep : ((m + 3 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) + 1 := by push_cast; ring
  field_simp
  rw [hstep]
  ring

/-- Certified `5`-digit enclosure `1.20200 < ζ(3) < 1.20206` via `20`-term exact summation and
rational midpoint telescoping remainders. -/
theorem aperyZetaThree_bounds :
    (120200 : ℝ) / 100000 < aperyZetaThree ∧ aperyZetaThree < (120206 : ℝ) / 100000 := by
  let S20 : ℝ := ∑ n ∈ Finset.range 20, (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 3
  have htail_hasSum : HasSum (fun m : ℕ => (1 : ℝ) / ((m + 21 : ℕ) : ℝ) ^ 3)
      (aperyZetaThree - S20) :=
    hasSum_shift_sub hasSum_aperyZetaThree 20
  let gUp : ℕ → ℝ := fun m => (2 : ℝ) / (2 * ((m + 21 : ℕ) : ℝ) - 1) ^ 2
  have hgUp_anti : Antitone gUp := by
    intro a b hab; dsimp [gUp]
    have ha : 0 < 2 * ((a + 21 : ℕ) : ℝ) - 1 := by
      have : 21 ≤ a + 21 := by omega
      have hr : (21 : ℝ) ≤ ((a + 21 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    have hle : 2 * ((a + 21 : ℕ) : ℝ) - 1 ≤ 2 * ((b + 21 : ℕ) : ℝ) - 1 := by
      have hr : ((a + 21 : ℕ) : ℝ) ≤ ((b + 21 : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hab 21
      linarith
    exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos ha) (sq_le_sq' (by linarith) hle)
  have hgUp_tend : Tendsto gUp atTop (𝓝 0) := by
    have h1 : Tendsto (fun m : ℕ => 2 * ((m + 21 : ℕ) : ℝ) - 1) atTop atTop := by
      have : (fun m : ℕ => 2 * ((m + 21 : ℕ) : ℝ) - 1) = fun m : ℕ => 2 * (m : ℝ) + 41 := by
        ext m; push_cast; ring
      rw [this]
      exact (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos).atTop_add tendsto_const_nhds
    have hsq : Tendsto (fun m : ℕ => (2 * ((m + 21 : ℕ) : ℝ) - 1) ^ 2) atTop atTop := by
      simpa [sq] using h1.atTop_mul_atTop₀ h1
    simpa [gUp, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsq).const_mul 2
  have hUp_sum := hasSum_telescoping_nonneg hgUp_anti hgUp_tend
  let gLo : ℕ → ℝ := fun m =>
    (2 : ℝ) / ((2 * ((m + 21 : ℕ) : ℝ) - 1) * (2 * ((m + 21 : ℕ) : ℝ) + 1))
  have hgLo_anti : Antitone gLo := by
    intro a b hab; dsimp [gLo]
    have ha1 : 0 < 2 * ((a + 21 : ℕ) : ℝ) - 1 := by
      have hr : (21 : ℝ) ≤ ((a + 21 : ℕ) : ℝ) := by exact_mod_cast (by omega : 21 ≤ a + 21)
      linarith
    have ha2 : 0 < 2 * ((a + 21 : ℕ) : ℝ) + 1 := by linarith
    have hle : ((a + 21 : ℕ) : ℝ) ≤ ((b + 21 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hab 21
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos ha1 ha2)
      (mul_le_mul (by linarith) (by linarith) (le_of_lt ha2) (by linarith))
  have hgLo_tend : Tendsto gLo atTop (𝓝 0) := by
    refine squeeze_zero (fun m => by
      dsimp [gLo]
      have hr : (21 : ℝ) ≤ ((m + 21 : ℕ) : ℝ) := by exact_mod_cast (by omega : 21 ≤ m + 21)
      exact div_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith)))
      (fun m => by
        dsimp [gLo, gUp]
        have hr : (21 : ℝ) ≤ ((m + 21 : ℕ) : ℝ) := by exact_mod_cast (by omega : 21 ≤ m + 21)
        have hpos : 0 < 2 * ((m + 21 : ℕ) : ℝ) - 1 := by linarith
        exact div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hpos) (by nlinarith))
      hgUp_tend
  have hLo_sum := hasSum_telescoping_nonneg hgLo_anti hgLo_tend
  have hterm_lt_up : ∀ m : ℕ,
      (1 : ℝ) / ((m + 21 : ℕ) : ℝ) ^ 3 ≤ gUp m - gUp (m + 1) := by
    intro m; dsimp [gUp]
    have hr : (21 : ℝ) ≤ ((m + 21 : ℕ) : ℝ) := by exact_mod_cast (by omega : 21 ≤ m + 21)
    have hstep : ((m + 1 + 21 : ℕ) : ℝ) = ((m + 21 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hstep]
    have hp1 : 0 < ((m + 21 : ℕ) : ℝ) ^ 3 := by positivity
    have hp2 : 0 < (2 * ((m + 21 : ℕ) : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
    have hp3 : 0 < (2 * (((m + 21 : ℕ) : ℝ) + 1) - 1) ^ 2 := sq_pos_of_pos (by linarith)
    rw [div_sub_div _ _ (ne_of_gt hp2) (ne_of_gt hp3), div_le_div_iff₀ hp1 (mul_pos hp2 hp3)]
    nlinarith
  have hterm_gt_lo : ∀ m : ℕ,
      gLo m - gLo (m + 1) ≤ (1 : ℝ) / ((m + 21 : ℕ) : ℝ) ^ 3 := by
    intro m; dsimp [gLo]
    have hr : (21 : ℝ) ≤ ((m + 21 : ℕ) : ℝ) := by exact_mod_cast (by omega : 21 ≤ m + 21)
    have hstep : ((m + 1 + 21 : ℕ) : ℝ) = ((m + 21 : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [hstep]
    set X : ℝ := ((m + 21 : ℕ) : ℝ)
    have hX : 21 ≤ X := hr
    have hp1 : 0 < (2 * X - 1) * (2 * X + 1) := by nlinarith
    have hp2 : 0 < (2 * (X + 1) - 1) * (2 * (X + 1) + 1) := by nlinarith
    have hp3 : 0 < X ^ 3 := by positivity
    rw [div_sub_div _ _ (ne_of_gt hp1) (ne_of_gt hp2), div_le_div_iff₀ (mul_pos hp1 hp2) hp3]
    nlinarith
  have htail_le : aperyZetaThree - S20 ≤ gUp 0 := hasSum_le hterm_lt_up htail_hasSum hUp_sum
  have htail_ge : gLo 0 ≤ aperyZetaThree - S20 := hasSum_le hterm_gt_lo hLo_sum htail_hasSum
  have hgUp0 : gUp 0 = (2 : ℝ) / 1681 := by dsimp [gUp]; norm_num
  have hgLo0 : gLo 0 = (2 : ℝ) / 1763 := by dsimp [gLo]; norm_num
  rw [hgUp0] at htail_le
  rw [hgLo0] at htail_ge
  have hS20_bounds : (1200867 : ℝ) / 1000000 < S20 ∧ S20 < (1200868 : ℝ) / 1000000 := by
    dsimp [S20]
    norm_num [Finset.sum_range_succ]
  constructor <;> linarith

/-- Certified rational enclosure `0.1141 < forestLadderConstant < 0.1143`, strictly exceeding
`1 / 9 = 2 * (1 / 18)`. -/
theorem forestLadderConstant_bounds :
    (1141 : ℝ) / 10000 < forestLadderConstant ∧
    forestLadderConstant < (1143 : ℝ) / 10000 ∧
    (1 : ℝ) / 9 < forestLadderConstant := by
  obtain ⟨hz_lo, hz_hi⟩ := aperyZetaThree_bounds
  have hpi_lo : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hpi_hi : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_sq_lo : (3.141592 : ℝ) ^ 2 < Real.pi ^ 2 := sq_lt_sq' (by linarith) hpi_lo
  have hpi_sq_hi : Real.pi ^ 2 < (3.141593 : ℝ) ^ 2 := sq_lt_sq' (by linarith) hpi_hi
  unfold forestLadderConstant
  refine ⟨by linarith, by linarith, by linarith⟩

/-! ## Section 3. Universal Discrete Ladder Sum Inequality (`∀ N ≥ 2`) -/

/-- Exact Nearest-Neighbor Forest scale index `m(j, N) = 2 + ⌊(N - j) / ⌈j / 2⌉⌋` for `2 ≤ j ≤ N`. -/
def ladderScale (N j : ℕ) : ℕ :=
  2 + (N - j) / ((j + 1) / 2)

/-- Normalized Riesz-mean saving `(1 / N) * ∑_{j=2}^N 1 / ladderScale(N, j)^2`. -/
def normalizedLadderSum (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) * ∑ j ∈ Finset.Icc 2 N, (1 : ℝ) / ((ladderScale N j : ℝ) ^ 2)

lemma two_le_ladderScale (N j : ℕ) : 2 ≤ ladderScale N j :=
  Nat.le_add_right 2 _

lemma ladderScale_le_self {N j : ℕ} (hj : 2 ≤ j) (hN : 2 ≤ N) : ladderScale N j ≤ N := by
  unfold ladderScale
  exact (Nat.add_le_add_left (Nat.div_le_self (N - j) ((j + 1) / 2)) 2).trans (by omega)

lemma ladderScale_le_of_three_le {N j : ℕ} (hj : 3 ≤ j) (_hN : 3 ≤ N) :
    ladderScale N j ≤ (N + 1) / 2 := by
  unfold ladderScale
  have hc : 2 ≤ (j + 1) / 2 := by omega
  set d2 : ℕ := (N - 3) / 2
  have hdiv : (N - j) / ((j + 1) / 2) ≤ d2 := by
    calc (N - j) / ((j + 1) / 2) ≤ (N - j) / 2 := Nat.div_le_div_left hc (by decide)
      _ ≤ (N - 3) / 2 := Nat.div_le_div_right (by omega)
  have hd2 : 2 + d2 ≤ (N + 1) / 2 := by dsimp [d2]; omega
  exact (Nat.add_le_add_left hdiv 2).trans hd2

lemma ladderScale_le_two_mul_div {N j : ℕ} (hj : 1 ≤ j) (hjN : j ≤ N) :
    ladderScale N j ≤ (2 * N) / j := by
  unfold ladderScale
  set c := (j + 1) / 2
  have hj_le_2c : j ≤ 2 * c := by omega
  set q := (N - j) / c
  have hqc : q * c ≤ N - j := Nat.div_mul_le_self (N - j) c
  have hmul : (2 + q) * j ≤ 2 * N := by
    calc (2 + q) * j = 2 * j + q * j := by ring
      _ ≤ 2 * j + q * (2 * c) := Nat.add_le_add_left (Nat.mul_le_mul_left q hj_le_2c) _
      _ = 2 * j + 2 * (q * c) := by ring
      _ ≤ 2 * j + 2 * (N - j) := Nat.add_le_add_left (Nat.mul_le_mul_left 2 hqc) _
      _ = 2 * N := by omega
  exact (Nat.le_div_iff_mul_le (by omega)).mpr hmul

lemma ladderScale_exceeds_contradiction {N j M : ℕ} (hj : 2 ≤ j) (hjM : j ≤ M)
    (hMN : M + (ladderScale N j - 1) * ((M + 1) / 2) ≤ N) : False := by
  have hcj_le : (j + 1) / 2 ≤ (M + 1) / 2 := Nat.div_le_div_right (by omega)
  have hmono : j + (ladderScale N j - 1) * ((j + 1) / 2) ≤ N := by
    calc j + (ladderScale N j - 1) * ((j + 1) / 2)
        ≤ M + (ladderScale N j - 1) * ((M + 1) / 2) :=
          Nat.add_le_add hjM (Nat.mul_le_mul_left _ hcj_le)
      _ ≤ N := hMN
  have hjN : j ≤ N := by omega
  have hc_pos : 0 < (j + 1) / 2 := by omega
  have hsub : ladderScale N j - 1 = (N - j) / ((j + 1) / 2) + 1 := by
    unfold ladderScale
    rw [Nat.add_comm 2, Nat.add_sub_assoc (by decide : 1 ≤ 2)]
  have hgt : N - j < (ladderScale N j - 1) * ((j + 1) / 2) := by
    rw [hsub]
    have hmod := Nat.div_add_mod (N - j) ((j + 1) / 2)
    have hlt := Nat.mod_lt (N - j) hc_pos
    calc N - j
        = ((j + 1) / 2) * ((N - j) / ((j + 1) / 2)) + (N - j) % ((j + 1) / 2) := hmod.symm
      _ < ((j + 1) / 2) * ((N - j) / ((j + 1) / 2)) + ((j + 1) / 2) := Nat.add_lt_add_left hlt _
      _ = ((N - j) / ((j + 1) / 2) + 1) * ((j + 1) / 2) := by ring
  have hltN : N < j + (ladderScale N j - 1) * ((j + 1) / 2) := by
    calc N = j + (N - j) := (Nat.add_sub_of_le hjN).symm
      _ < j + (ladderScale N j - 1) * ((j + 1) / 2) := Nat.add_lt_add_left hgt j
  exact absurd hltN (not_lt.mpr hmono)

private lemma small_normalizedLadderSum_ge {N : ℕ} (h2 : 2 ≤ N) (h15 : N ≤ 15) :
    (1145 : ℝ) / 10000 < normalizedLadderSum N := by
  have hcases : N = 2 ∨ N = 3 ∨ N = 4 ∨ N = 5 ∨ N = 6 ∨ N = 7 ∨ N = 8 ∨
      N = 9 ∨ N = 10 ∨ N = 11 ∨ N = 12 ∨ N = 13 ∨ N = 14 ∨ N = 15 := by omega
  unfold normalizedLadderSum ladderScale
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show Finset.Icc 2 2 = {2} by decide]; norm_num
  · rw [show Finset.Icc 2 3 = {2, 3} by decide]; norm_num
  · rw [show Finset.Icc 2 4 = {2, 3, 4} by decide]; norm_num
  · rw [show Finset.Icc 2 5 = {2, 3, 4, 5} by decide]; norm_num
  · rw [show Finset.Icc 2 6 = {2, 3, 4, 5, 6} by decide]; norm_num
  · rw [show Finset.Icc 2 7 = {2, 3, 4, 5, 6, 7} by decide]; norm_num
  · rw [show Finset.Icc 2 8 = {2, 3, 4, 5, 6, 7, 8} by decide]; norm_num
  · rw [show Finset.Icc 2 9 = {2, 3, 4, 5, 6, 7, 8, 9} by decide]; norm_num
  · rw [show Finset.Icc 2 10 = {2, 3, 4, 5, 6, 7, 8, 9, 10} by decide]; norm_num
  · rw [show Finset.Icc 2 11 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11} by decide]; norm_num
  · rw [show Finset.Icc 2 12 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12} by decide]; norm_num
  · rw [show Finset.Icc 2 13 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13} by decide]; norm_num
  · rw [show Finset.Icc 2 14 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14} by decide]; norm_num
  · rw [show Finset.Icc 2 15 = {2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} by decide]; norm_num

private lemma sum_Ico_inv_sq_diff (r M : ℕ) (hM : r ≤ M) :
    ∑ m ∈ Finset.Ico r M, ((1 : ℝ) / (m : ℝ) ^ 2 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) =
      (1 : ℝ) / (r : ℝ) ^ 2 - (1 : ℝ) / (M : ℝ) ^ 2 := by
  induction M with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; simp
  | succ M ih =>
    by_cases hrM : r ≤ M
    · rw [Finset.sum_Ico_succ_top hrM, ih hrM]; ring
    · have hrEq : r = M + 1 := by omega
      subst hrEq; simp

private lemma normalizedLadderSum_abel_lower_bound {N : ℕ} (hN16 : 16 ≤ N) :
    let k : ℕ := (N + 1) / 2
    (∑ m ∈ Finset.Ico 2 k,
      ((1 : ℝ) / (m : ℝ) ^ 2 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) *
        (1 - (2 : ℝ) / ((m + 1 : ℕ) : ℝ))) +
    (1 : ℝ) / (k : ℝ) ^ 2 -
    ((2 : ℝ) / (N : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2 - (1 : ℝ) / (N : ℝ) ^ 2) +
      (1 : ℝ) / (N : ℝ) ^ 3) ≤ normalizedLadderSum N := by
  intro k
  have hN_pos : 0 < (N : ℝ) := by positivity
  have h_abel_pt : ∀ r : ℕ, 2 ≤ r → r ≤ N →
      (1 : ℝ) / (r : ℝ) ^ 2 =
        (∑ m ∈ Finset.Ico 2 N,
          if r ≤ m then ((1 : ℝ) / (m : ℝ) ^ 2 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) else 0) +
        (1 : ℝ) / (N : ℝ) ^ 2 := by
    intro r hr2 hrN
    have hsplit_ico : Finset.Ico 2 N = Finset.Ico 2 r ∪ Finset.Ico r N :=
      (Finset.Ico_union_Ico_eq_Ico hr2 hrN).symm
    have hdisj_ico : Disjoint (Finset.Ico 2 r) (Finset.Ico r N) :=
      Finset.Ico_disjoint_Ico_consecutive 2 r N
    rw [hsplit_ico, Finset.sum_union hdisj_ico]
    have hzero_left : ∑ m ∈ Finset.Ico 2 r,
        (if r ≤ m then ((1 : ℝ) / (m : ℝ) ^ 2 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) else 0) = 0 := by
      refine Finset.sum_eq_zero (fun m hm => ?_)
      have hlt : m < r := (Finset.mem_Ico.mp hm).2
      simp [not_le.mpr hlt]
    have hfull_right : ∑ m ∈ Finset.Ico r N,
        (if r ≤ m then ((1 : ℝ) / (m : ℝ) ^ 2 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) else 0) =
        (1 : ℝ) / (r : ℝ) ^ 2 - (1 : ℝ) / (N : ℝ) ^ 2 := by
      have hcongr : ∑ m ∈ Finset.Ico r N,
          (if r ≤ m then ((1 : ℝ) / (m : ℝ) ^ 2 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) else 0) =
          ∑ m ∈ Finset.Ico r N, ((1 : ℝ) / (m : ℝ) ^ 2 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) := by
        refine Finset.sum_congr rfl (fun m hm => ?_)
        simp [(Finset.mem_Ico.mp hm).1]
      rw [hcongr]
      exact sum_Ico_inv_sq_diff r N hrN
    rw [hzero_left, zero_add, hfull_right]; ring
  have h_sum_abel : normalizedLadderSum N =
      (∑ m ∈ Finset.Ico 2 N,
        ((1 : ℝ) / (m : ℝ) ^ 2 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) *
          (((Finset.Icc 2 N).filter (fun j => ladderScale N j ≤ m)).card : ℝ) / (N : ℝ)) +
      ((N : ℝ) - 1) / (N : ℝ) ^ 3 := by
    unfold normalizedLadderSum
    have h1 : ∑ j ∈ Finset.Icc 2 N, (1 : ℝ) / ((ladderScale N j : ℝ) ^ 2) =
        (∑ j ∈ Finset.Icc 2 N, ∑ m ∈ Finset.Ico 2 N,
          if ladderScale N j ≤ m then ((1 : ℝ) / (m : ℝ) ^ 2 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) else 0) +
        ∑ _j ∈ Finset.Icc 2 N, (1 : ℝ) / (N : ℝ) ^ 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j hj => ?_)
      obtain ⟨hj2, hjN⟩ := Finset.mem_Icc.mp hj
      exact h_abel_pt (ladderScale N j) (two_le_ladderScale N j)
        (ladderScale_le_self hj2 (hj2.trans hjN))
    rw [h1, Finset.sum_comm, Finset.sum_const, Nat.card_Icc]
    have hcard_r : ((N + 1 - 2 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      have : N + 1 - 2 = N - 1 := by omega
      rw [this, Nat.cast_sub (by omega), Nat.cast_one]
    have hinner : ∀ m ∈ Finset.Ico 2 N,
        (∑ x ∈ Finset.Icc 2 N,
          if ladderScale N x ≤ m then ((1 : ℝ) / (m : ℝ) ^ 2 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) else 0) =
        ((1 : ℝ) / (m : ℝ) ^ 2 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) *
          (((Finset.Icc 2 N).filter (fun j => ladderScale N j ≤ m)).card : ℝ) := by
      intro m _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [Finset.sum_congr rfl hinner, nsmul_eq_mul, hcard_r, mul_add, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl (fun m _ => by ring)
    · field_simp
  have hk8 : 8 ≤ k := by dsimp [k]; omega
  have hk_lt_N : k < N := by dsimp [k]; omega
  have hcount_low : ∀ m ∈ Finset.Ico 2 k,
      1 - (2 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
        (((Finset.Icc 2 N).filter (fun j => ladderScale N j ≤ m)).card : ℝ) / (N : ℝ) := by
    intro m hm
    obtain ⟨hm2, hmk⟩ := Finset.mem_Ico.mp hm
    let q := (2 * N) / (m + 1)
    have hq_ge2 : 2 ≤ q := by
      dsimp [q]
      rw [Nat.le_div_iff_mul_le (by omega)]
      dsimp [k] at hmk; omega
    have hsub_flt : Finset.Icc (q + 1) N ⊆ (Finset.Icc 2 N).filter (fun j => ladderScale N j ≤ m) := by
      intro j hj
      obtain ⟨hjq, hjN⟩ := Finset.mem_Icc.mp hj
      have hj2 : 2 ≤ j := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj2, hjN⟩, ?_⟩
      refine (ladderScale_le_two_mul_div (by omega) hjN).trans ?_
      have hmul_gt : 2 * N < (m + 1) * j := by
        have h1 : 2 * N < (m + 1) * (q + 1) := by
          dsimp [q]
          have hmod := Nat.div_add_mod (2 * N) (m + 1)
          have hlt := Nat.mod_lt (2 * N) (by omega : 0 < m + 1)
          calc 2 * N = (m + 1) * ((2 * N) / (m + 1)) + (2 * N) % (m + 1) := hmod.symm
            _ < (m + 1) * ((2 * N) / (m + 1)) + (m + 1) := Nat.add_lt_add_left hlt _
            _ = (m + 1) * (((2 * N) / (m + 1)) + 1) := by ring
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_left (m + 1) hjq)
      have hdiv_lt : (2 * N) / j < m + 1 := (Nat.div_lt_iff_lt_mul (by omega)).mpr hmul_gt
      omega
    have hcard_ge : N - q ≤ ((Finset.Icc 2 N).filter (fun j => ladderScale N j ≤ m)).card := by
      have hle := Finset.card_le_card hsub_flt
      rw [Nat.card_Icc] at hle
      omega
    have hq_le_real : (q : ℝ) ≤ (2 * (N : ℝ)) / ((m + 1 : ℕ) : ℝ) := by
      have hm1_pos : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
      rw [le_div_iff₀ hm1_pos]
      have hmul : q * (m + 1) ≤ 2 * N := Nat.div_mul_le_self (2 * N) (m + 1)
      have hmul_r : ((q * (m + 1) : ℕ) : ℝ) ≤ ((2 * N : ℕ) : ℝ) := by exact_mod_cast hmul
      simpa [Nat.cast_mul] using hmul_r
    by_cases hqN : q ≤ N
    · have hsub_r : (N : ℝ) - (q : ℝ) ≤
          (((Finset.Icc 2 N).filter (fun j => ladderScale N j ≤ m)).card : ℝ) := by
        have h1 : ((N - q : ℕ) : ℝ) ≤
            (((Finset.Icc 2 N).filter (fun j => ladderScale N j ≤ m)).card : ℝ) :=
          (Nat.cast_le (α := ℝ)).mpr hcard_ge
        rwa [Nat.cast_sub hqN] at h1
      rw [le_div_iff₀ hN_pos]
      have hm1_pos : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
      have h2 : (1 - (2 : ℝ) / ((m + 1 : ℕ) : ℝ)) * (N : ℝ) =
          (N : ℝ) - (2 * (N : ℝ)) / ((m + 1 : ℕ) : ℝ) := by ring
      linarith
    · push Not at hqN
      have hq_gt : (N : ℝ) < (q : ℝ) := by exact_mod_cast hqN
      have hneg : 1 - (2 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ 0 := by
        have hm1_pos : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
        have : (N : ℝ) < (2 * (N : ℝ)) / ((m + 1 : ℕ) : ℝ) := lt_of_lt_of_le hq_gt hq_le_real
        rw [lt_div_iff₀ hm1_pos] at this
        have hm_lt2 : ((m + 1 : ℕ) : ℝ) < 2 := by nlinarith
        rw [sub_nonpos, one_le_div hm1_pos]; linarith
      exact hneg.trans (by positivity)
  have hcount_high : ∀ m ∈ Finset.Ico k N,
      1 - (2 : ℝ) / (N : ℝ) ≤
        (((Finset.Icc 2 N).filter (fun j => ladderScale N j ≤ m)).card : ℝ) / (N : ℝ) := by
    intro m hm
    obtain ⟨hmk, _⟩ := Finset.mem_Ico.mp hm
    have hsub3 : Finset.Icc 3 N ⊆ (Finset.Icc 2 N).filter (fun j => ladderScale N j ≤ m) := by
      intro j hj
      obtain ⟨hj3, hjN⟩ := Finset.mem_Icc.mp hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hjN⟩,
        (ladderScale_le_of_three_le hj3 (by omega)).trans hmk⟩
    have hcard_ge : N - 2 ≤ ((Finset.Icc 2 N).filter (fun j => ladderScale N j ≤ m)).card := by
      have hle := Finset.card_le_card hsub3
      rw [Nat.card_Icc] at hle; omega
    have hcard_r : (N : ℝ) - 2 ≤
        (((Finset.Icc 2 N).filter (fun j => ladderScale N j ≤ m)).card : ℝ) := by
      have h1 : ((N - 2 : ℕ) : ℝ) ≤
          (((Finset.Icc 2 N).filter (fun j => ladderScale N j ≤ m)).card : ℝ) :=
        (Nat.cast_le (α := ℝ)).mpr hcard_ge
      rwa [Nat.cast_sub (by omega), Nat.cast_two] at h1
    rw [le_div_iff₀ hN_pos]
    have : (1 - (2 : ℝ) / (N : ℝ)) * (N : ℝ) = (N : ℝ) - 2 := by field_simp
    linarith
  have hdiff_sq_nonneg : ∀ m : ℕ, 1 ≤ m →
      0 ≤ (1 : ℝ) / (m : ℝ) ^ 2 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2 := by
    intro m hm1
    rw [sub_nonneg]
    have hm_pos : 0 < (m : ℝ) := by positivity
    have hle : (m : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ m
    exact one_div_le_one_div_of_le (sq_pos_of_pos hm_pos) (sq_le_sq' (by linarith) hle)
  have hsplit_kN : Finset.Ico 2 N = Finset.Ico 2 k ∪ Finset.Ico k N :=
    (Finset.Ico_union_Ico_eq_Ico (by omega) (le_of_lt hk_lt_N)).symm
  have hdisj_kN : Disjoint (Finset.Ico 2 k) (Finset.Ico k N) :=
    Finset.Ico_disjoint_Ico_consecutive 2 k N
  have hhigh_tel : ∑ m ∈ Finset.Ico k N,
      ((1 : ℝ) / (m : ℝ) ^ 2 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) * (1 - (2 : ℝ) / (N : ℝ)) =
      ((1 : ℝ) / (k : ℝ) ^ 2 - (1 : ℝ) / (N : ℝ) ^ 2) * (1 - (2 : ℝ) / (N : ℝ)) := by
    rw [← Finset.sum_mul, sum_Ico_inv_sq_diff k N (le_of_lt hk_lt_N)]
  rw [h_sum_abel, hsplit_kN, Finset.sum_union hdisj_kN]
  have hle1 : ∑ m ∈ Finset.Ico 2 k,
      ((1 : ℝ) / (m : ℝ) ^ 2 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) *
        (1 - (2 : ℝ) / ((m + 1 : ℕ) : ℝ)) ≤
      ∑ m ∈ Finset.Ico 2 k,
      ((1 : ℝ) / (m : ℝ) ^ 2 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) *
        (((Finset.Icc 2 N).filter (fun j => ladderScale N j ≤ m)).card : ℝ) / (N : ℝ) := by
    refine Finset.sum_le_sum (fun m hm => ?_)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hcount_low m hm)
      (hdiff_sq_nonneg m (by have := (Finset.mem_Ico.mp hm).1; omega))
  have hle2 : ((1 : ℝ) / (k : ℝ) ^ 2 - (1 : ℝ) / (N : ℝ) ^ 2) * (1 - (2 : ℝ) / (N : ℝ)) ≤
      ∑ m ∈ Finset.Ico k N,
      ((1 : ℝ) / (m : ℝ) ^ 2 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) *
        (((Finset.Icc 2 N).filter (fun j => ladderScale N j ≤ m)).card : ℝ) / (N : ℝ) := by
    rw [← hhigh_tel]
    refine Finset.sum_le_sum (fun m hm => ?_)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hcount_high m hm)
      (hdiff_sq_nonneg m (by have := (Finset.mem_Ico.mp hm).1; omega))
  have halg : ((1 : ℝ) / (k : ℝ) ^ 2 - (1 : ℝ) / (N : ℝ) ^ 2) * (1 - (2 : ℝ) / (N : ℝ)) +
      ((N : ℝ) - 1) / (N : ℝ) ^ 3 =
      (1 : ℝ) / (k : ℝ) ^ 2 -
      ((2 : ℝ) / (N : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2 - (1 : ℝ) / (N : ℝ) ^ 2) +
        (1 : ℝ) / (N : ℝ) ^ 3) := by
    field_simp; ring
  linarith

private lemma forestLadderConstant_abel_tail_lower_bound {k : ℕ} (hk8 : 8 ≤ k) :
    (4 / 3 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) ≤
      (1 : ℝ) / (k : ℝ) ^ 2 -
        (forestLadderConstant -
          ∑ m ∈ Finset.Ico 2 k,
            ((1 : ℝ) / (m : ℝ) ^ 2 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) *
              (1 - (2 : ℝ) / ((m + 1 : ℕ) : ℝ))) := by
  let fAbel : ℕ → ℝ := fun idx =>
    ((1 : ℝ) / ((idx + 2 : ℕ) : ℝ) ^ 2 - (1 : ℝ) / ((idx + 3 : ℕ) : ℝ) ^ 2) *
      (1 - (2 : ℝ) / ((idx + 3 : ℕ) : ℝ))
  have hsplit_flc := hasSum_shift_sub hasSum_abel_forestLadderConstant (k - 2)
  have hprefix_eq : ∑ idx ∈ Finset.range (k - 2), fAbel idx =
      ∑ m ∈ Finset.Ico 2 k,
        ((1 : ℝ) / (m : ℝ) ^ 2 - (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ^ 2) *
          (1 - (2 : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
    refine Finset.sum_bij (fun idx _ => idx + 2) ?_ ?_ ?_ ?_
    · intro idx hidx
      have hlt : idx < k - 2 := Finset.mem_range.mp hidx
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro i₁ _ i₂ _ h; omega
    · intro m hm
      obtain ⟨hm2, hmk⟩ := Finset.mem_Ico.mp hm
      exact ⟨m - 2, Finset.mem_range.mpr (by omega), by omega⟩
    · intro idx _
      dsimp [fAbel]
  have hsq_tail : HasSum (fun j : ℕ =>
      (1 : ℝ) / ((j + k : ℕ) : ℝ) ^ 2 - (1 : ℝ) / ((j + k + 1 : ℕ) : ℝ) ^ 2)
      ((1 : ℝ) / (k : ℝ) ^ 2) := by
    let gSq : ℕ → ℝ := fun j => (1 : ℝ) / ((j + k : ℕ) : ℝ) ^ 2
    have hanti : Antitone gSq := by
      intro a b hab; dsimp [gSq]
      have ha : 0 < ((a + k : ℕ) : ℝ) := by positivity
      have hle : ((a + k : ℕ) : ℝ) ≤ ((b + k : ℕ) : ℝ) := by
        exact_mod_cast Nat.add_le_add_right hab k
      exact one_div_le_one_div_of_le (sq_pos_of_pos ha) (sq_le_sq' (by linarith) hle)
    have htend : Tendsto gSq atTop (𝓝 0) :=
      tendsto_one_div_add_const_pow_zero k 2 (by decide)
    have h := hasSum_telescoping_nonneg hanti htend
    have hg0 : gSq 0 = (1 : ℝ) / (k : ℝ) ^ 2 := by dsimp [gSq]; simp
    rw [hg0] at h
    refine h.congr_fun (fun j => ?_)
    dsimp [gSq]
    have hstep : j + 1 + k = j + k + 1 := by omega
    rw [hstep]
  have hsub_rem : HasSum (fun j : ℕ =>
      ((1 : ℝ) / ((j + k : ℕ) : ℝ) ^ 2 - (1 : ℝ) / ((j + k + 1 : ℕ) : ℝ) ^ 2) *
        ((2 : ℝ) / ((j + k + 1 : ℕ) : ℝ)))
      ((1 : ℝ) / (k : ℝ) ^ 2 -
        (forestLadderConstant - ∑ idx ∈ Finset.range (k - 2), fAbel idx)) := by
    have h1 := hsq_tail.sub hsplit_flc
    refine h1.congr_fun (fun j => ?_)
    have hjk : j + (k - 2) + 2 = j + k := by omega
    have hjk1 : j + (k - 2) + 3 = j + k + 1 := by omega
    rw [hjk, hjk1]
    ring
  let gCub : ℕ → ℝ := fun j =>
    (4 / 3 : ℝ) / (((j + k : ℕ) : ℝ) * ((j + k + 1 : ℕ) : ℝ) * ((j + k + 2 : ℕ) : ℝ))
  have hgCub_anti : Antitone gCub := by
    intro a b hab; dsimp [gCub]
    have ha0 : 0 < ((a + k : ℕ) : ℝ) := by positivity
    have ha1 : 0 < ((a + k + 1 : ℕ) : ℝ) := by positivity
    have ha2 : 0 < ((a + k + 2 : ℕ) : ℝ) := by positivity
    have h0 : ((a + k : ℕ) : ℝ) ≤ ((b + k : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hab k
    have h1 : ((a + k + 1 : ℕ) : ℝ) ≤ ((b + k + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hab (k + 1)
    have h2 : ((a + k + 2 : ℕ) : ℝ) ≤ ((b + k + 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_le_add_right hab (k + 2)
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (mul_pos ha0 ha1) ha2)
      (mul_le_mul (mul_le_mul h0 h1 (le_of_lt ha1) (by positivity)) h2 (le_of_lt ha2) (by positivity))
  have hgCub_tend : Tendsto gCub atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => ((j + k : ℕ) : ℝ)) atTop atTop := by
      have : (fun j : ℕ => ((j + k : ℕ) : ℝ)) = fun j : ℕ => (j : ℝ) + (k : ℝ) := by
        ext j; push_cast; ring
      rw [this]; exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have hinv : Tendsto (fun j : ℕ => (4 / 3 : ℝ) * (((j + k : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp h1).const_mul (4 / 3 : ℝ)
    refine squeeze_zero (fun j => by dsimp [gCub]; positivity) (fun j => ?_) hinv
    dsimp [gCub]
    have ha0 : 0 < ((j + k : ℕ) : ℝ) := by positivity
    have ha12 : (1 : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) * ((j + k + 2 : ℕ) : ℝ) := by
      have h1 : (1 : ℝ) ≤ ((j + k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ j + k + 1)
      have h2 : (1 : ℝ) ≤ ((j + k + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 1 ≤ j + k + 2)
      nlinarith
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [inv_le_inv₀ (by nlinarith) ha0]
    nlinarith
  have hgCub_sum := hasSum_telescoping_nonneg hgCub_anti hgCub_tend
  have hterm_cub_le : ∀ j : ℕ,
      gCub j - gCub (j + 1) ≤
        ((1 : ℝ) / ((j + k : ℕ) : ℝ) ^ 2 - (1 : ℝ) / ((j + k + 1 : ℕ) : ℝ) ^ 2) *
          ((2 : ℝ) / ((j + k + 1 : ℕ) : ℝ)) := by
    intro j; dsimp [gCub]
    set m : ℝ := ((j + k : ℕ) : ℝ)
    have hm_pos : 0 < m := by positivity
    have h1 : ((j + k + 1 : ℕ) : ℝ) = m + 1 := by dsimp [m]; push_cast; ring
    have h2 : ((j + k + 2 : ℕ) : ℝ) = m + 2 := by dsimp [m]; push_cast; ring
    have h1' : ((j + 1 + k : ℕ) : ℝ) = m + 1 := by dsimp [m]; push_cast; ring
    have h2' : ((j + 1 + k + 1 : ℕ) : ℝ) = m + 2 := by dsimp [m]; push_cast; ring
    have h3' : ((j + 1 + k + 2 : ℕ) : ℝ) = m + 3 := by dsimp [m]; push_cast; ring
    rw [h1, h2, h1', h2', h3']
    have hlhs_eq : (4 / 3 : ℝ) / (m * (m + 1) * (m + 2)) -
        (4 / 3 : ℝ) / ((m + 1) * (m + 2) * (m + 3)) =
        4 / (m * (m + 1) * (m + 2) * (m + 3)) := by
      field_simp; ring
    have hrhs_eq : ((1 : ℝ) / m ^ 2 - (1 : ℝ) / (m + 1) ^ 2) * ((2 : ℝ) / (m + 1)) =
        (4 * m + 2) / (m ^ 2 * (m + 1) ^ 3) := by
      field_simp; ring
    rw [hlhs_eq, hrhs_eq, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hcub_le := hasSum_le hterm_cub_le hgCub_sum hsub_rem
  have hgCub0 : gCub 0 = (4 / 3 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    dsimp [gCub]; push_cast; ring
  rwa [hgCub0, hprefix_eq] at hcub_le

private lemma ladder_tail_error_lt_cubic_bound {N : ℕ} (hN16 : 16 ≤ N) :
    let k : ℕ := (N + 1) / 2
    (2 : ℝ) / (N : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2 - (1 : ℝ) / (N : ℝ) ^ 2) +
      (1 : ℝ) / (N : ℝ) ^ 3 <
    (4 / 3 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
  intro k
  have hk8 : 8 ≤ k := by dsimp [k]; omega
  have hN_pos : 0 < (N : ℝ) := by positivity
  have hk_pos : 0 < (k : ℝ) := by positivity
  have hk8_r : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk8
  have h2k_ge : (N : ℝ) ≤ 2 * (k : ℝ) := by
    have : N ≤ 2 * k := by dsimp [k]; omega
    exact_mod_cast this
  have h2k_le : 2 * (k : ℝ) - 1 ≤ (N : ℝ) := by
    have : 2 * k ≤ N + 1 := by dsimp [k]; omega
    have hr : (2 * (k : ℝ)) ≤ (N : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hlhs_simp : (2 : ℝ) / (N : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2 - (1 : ℝ) / (N : ℝ) ^ 2) +
      (1 : ℝ) / (N : ℝ) ^ 3 =
      (2 * (N : ℝ) ^ 2 - (k : ℝ) ^ 2) / ((N : ℝ) ^ 3 * (k : ℝ) ^ 2) := by
    field_simp; ring
  have hnum_le : 2 * (N : ℝ) ^ 2 - (k : ℝ) ^ 2 ≤ (7 / 4 : ℝ) * (N : ℝ) ^ 2 := by
    nlinarith
  have hstep1 : (2 * (N : ℝ) ^ 2 - (k : ℝ) ^ 2) / ((N : ℝ) ^ 3 * (k : ℝ) ^ 2) ≤
      ((7 / 4 : ℝ) * (N : ℝ) ^ 2) / ((N : ℝ) ^ 3 * (k : ℝ) ^ 2) :=
    div_le_div_of_nonneg_right hnum_le (by positivity)
  have hcancel : ((7 / 4 : ℝ) * (N : ℝ) ^ 2) / ((N : ℝ) ^ 3 * (k : ℝ) ^ 2) =
      (7 / 4 : ℝ) / ((N : ℝ) * (k : ℝ) ^ 2) := by
    field_simp
  have hstep2 : (7 / 4 : ℝ) / ((N : ℝ) * (k : ℝ) ^ 2) ≤
      (7 / 4 : ℝ) / ((2 * (k : ℝ) - 1) * (k : ℝ) ^ 2) := by
    have hpos_d : 0 < (2 * (k : ℝ) - 1) * (k : ℝ) ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_left (by norm_num) hpos_d
      (mul_le_mul_of_nonneg_right h2k_le (sq_nonneg _))
  have hstep3 : (7 / 4 : ℝ) / ((2 * (k : ℝ) - 1) * (k : ℝ) ^ 2) <
      (4 / 3 : ℝ) / ((k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2)) := by
    have hpos_l : 0 < (2 * (k : ℝ) - 1) * (k : ℝ) ^ 2 := by nlinarith
    have hpos_r : 0 < (k : ℝ) * ((k : ℝ) + 1) * ((k : ℝ) + 2) := by positivity
    rw [div_lt_div_iff₀ hpos_l hpos_r]
    have hquad : 0 < 11 * (k : ℝ) ^ 2 - 79 * (k : ℝ) - 42 := by nlinarith
    nlinarith [mul_pos hk_pos hquad]
  rw [hlhs_simp]
  exact (hstep1.trans_eq hcancel).trans_lt (hstep2.trans_lt hstep3)

/-- **Universal Discrete Ladder Inequality (`∀ N ≥ 2`)**:
The exact discrete Riesz-mean saving `normalizedLadderSum N` strictly exceeds the asymptotic
transcendental constant `forestLadderConstant = 2 ζ(3) - π² / 3 + 1` for every integer `N ≥ 2`. -/
theorem forestLadderConstant_lt_normalizedLadderSum {N : ℕ} (hN : 2 ≤ N) :
    forestLadderConstant < normalizedLadderSum N := by
  by_cases h15 : N ≤ 15
  · exact (forestLadderConstant_bounds.2.1.trans (by norm_num)).trans
      (small_normalizedLadderSum_ge hN h15)
  have hN16 : 16 ≤ N := by omega
  have hk8 : 8 ≤ (N + 1) / 2 := by omega
  have h1 := normalizedLadderSum_abel_lower_bound hN16
  have h2 := forestLadderConstant_abel_tail_lower_bound hk8
  have h3 := ladder_tail_error_lt_cubic_bound hN16
  dsimp only at h1 h3
  linarith

/-! ## Section 4. Three-Dimensional Bessel Constant `J_{1/2}(π) = 0` via Mathlib `Complex.besselJ` -/

private lemma factorial_mul_gamma_three_halves_add (k : ℕ) :
    (k.factorial : ℝ) * Real.Gamma ((3 / 2 : ℝ) + (k : ℝ)) =
      (((2 * k + 1).factorial : ℝ) / (4 : ℝ) ^ k) * (√Real.pi / 2) := by
  induction k with
  | zero =>
    simp only [Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, add_zero, one_mul,
      mul_zero, zero_add, pow_zero, div_one]
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  | succ k ih =>
    have harg : (3 / 2 : ℝ) + ((k + 1 : ℕ) : ℝ) = ((3 / 2 : ℝ) + (k : ℝ)) + 1 := by
      push_cast; ring
    rw [harg, Real.Gamma_add_one (by positivity), Nat.factorial_succ, Nat.cast_mul]
    have hrew : (((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)) *
        (((3 / 2 : ℝ) + (k : ℝ)) * Real.Gamma ((3 / 2 : ℝ) + (k : ℝ))) =
        (((k + 1 : ℕ) : ℝ) * ((3 / 2 : ℝ) + (k : ℝ))) *
          ((k.factorial : ℝ) * Real.Gamma ((3 / 2 : ℝ) + (k : ℝ))) := by ring
    rw [hrew, ih]
    have hfac2 : (2 * (k + 1) + 1).factorial =
        (2 * k + 3) * ((2 * k + 2) * (2 * k + 1).factorial) := by
      have h1 : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
      have h2 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ]
    rw [hfac2, pow_succ]
    push_cast
    field_simp
    ring

private lemma regularizedHGFunCoeff_three_halves (k : ℕ) :
    Complex.regularizedHGFunCoeff 0 {(3 / 2 : ℂ)} k =
      ((2 / √Real.pi * (4 : ℝ) ^ k / ((2 * k + 1).factorial : ℝ) : ℝ) : ℂ) := by
  unfold Complex.regularizedHGFunCoeff
  simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.map_singleton, Multiset.prod_singleton]
  have hgam_c : (k.factorial : ℂ) * Complex.Gamma ((3 / 2 : ℂ) + (k : ℂ)) =
      ((((2 * k + 1).factorial : ℝ) / (4 : ℝ) ^ k * (√Real.pi / 2) : ℝ) : ℂ) := by
    have hcast : ((3 / 2 : ℂ) + (k : ℂ)) = (((3 / 2 : ℝ) + (k : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, Complex.Gamma_ofReal, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
      factorial_mul_gamma_three_halves_add k]
  rw [hgam_c]
  have hpi_ne : (√Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos))
  have hfac_ne : ((2 * k + 1).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h4_ne : (4 : ℂ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  push_cast
  field_simp

/-- Exact closed-form evaluation `J_{1/2}(x) = √(2 / (π x)) sin x` for every `x > 0` directly from
Mathlib's `Complex.besselJ`. -/
theorem besselJ_one_half_ofReal {x : ℝ} (hx : 0 < x) :
    Complex.besselJ (1 / 2 : ℂ) (x : ℂ) =
      ((√(2 / (Real.pi * x)) * Real.sin x : ℝ) : ℂ) := by
  unfold Complex.besselJ Complex.regularizedHGFun Complex.regularizedHGFunSeries
  rw [← FormalMultilinearSeries.ofScalarsSum, FormalMultilinearSeries.ofScalars_sum_eq]
  have h1 : (1 / 2 : ℂ) + 1 = (3 / 2 : ℂ) := by norm_num
  rw [h1]
  have hsin := (Complex.hasSum_sin (x : ℂ)).mul_left (((2 / √Real.pi / x : ℝ) : ℂ))
  have hhg_eq : (∑' n : ℕ,
      Complex.regularizedHGFunCoeff 0 {(3 / 2 : ℂ)} n • (-(((x : ℂ) / 2) ^ 2)) ^ n) =
      ((2 / √Real.pi / x : ℝ) : ℂ) * Complex.sin (x : ℂ) := by
    refine (hsin.congr_fun (fun n => ?_)).tsum_eq
    rw [smul_eq_mul, regularizedHGFunCoeff_three_halves n]
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
    have h4_ne : (4 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    have hfac_ne : ((2 * n + 1).factorial : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hpow : (-(((x : ℂ) / 2) ^ 2)) ^ n = (-1 : ℂ) ^ n * ((x : ℂ) ^ (2 * n) / (4 : ℂ) ^ n) := by
      have hneg : -(((x : ℂ) / 2) ^ 2) = (-1 : ℂ) * ((x : ℂ) ^ 2 / 4) := by ring
      rw [hneg, mul_pow, div_pow, ← pow_mul]
    push_cast
    rw [hpow]
    field_simp
    exact (pow_succ (x : ℂ) (2 * n)).symm
  rw [hhg_eq, ← Complex.ofReal_sin]
  have hcpow : ((x : ℂ) / 2) ^ (1 / 2 : ℂ) = ((√(x / 2) : ℝ) : ℂ) := by
    have hdiv : ((x : ℂ) / 2) = (((x / 2 : ℝ) : ℂ)) := by push_cast; rfl
    have hhalf : (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) := by push_cast; rfl
    rw [hdiv, hhalf, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
  rw [hcpow, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hrad : √(x / 2) * (2 / √Real.pi / x) = √(2 / (Real.pi * x)) := by
    have hpos_l : 0 ≤ √(x / 2) * (2 / √Real.pi / x) := by positivity
    rw [← Real.sqrt_sq hpos_l]
    congr 1
    rw [mul_pow, Real.sq_sqrt (by positivity), div_pow, div_pow, Real.sq_sqrt (le_of_lt hpi_pos)]
    field_simp
  rw [← mul_assoc, hrad]

/-- Exact evaluation `Complex.besselJ (1 / 2) π = 0` and strict positivity on `(0, π)`, proving
from Mathlib's `Complex.besselJ` that `j_3 = π` is the first positive zero of `J_{1/2}`. -/
theorem besselJ_one_half_pi_eq_zero_and_pos_on_Ioo :
    Complex.besselJ (1 / 2 : ℂ) (Real.pi : ℂ) = 0 ∧
    ∀ x ∈ Set.Ioo (0 : ℝ) Real.pi, 0 < (Complex.besselJ (1 / 2 : ℂ) (x : ℂ)).re := by
  refine ⟨?_, ?_⟩
  · rw [besselJ_one_half_ofReal Real.pi_pos, Real.sin_pi, mul_zero, Complex.ofReal_zero]
  · intro x hx
    rw [besselJ_one_half_ofReal hx.1, Complex.ofReal_re]
    have hsin_pos : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hsqrt_pos : 0 < √(2 / (Real.pi * x)) :=
      Real.sqrt_pos.mpr (div_pos two_pos (mul_pos hpi_pos hx.1))
    exact mul_pos hsqrt_pos hsin_pos

end

end TruthMines.PolyaEigenvalueConjecture
