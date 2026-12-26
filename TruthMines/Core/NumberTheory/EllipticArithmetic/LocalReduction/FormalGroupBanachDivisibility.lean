/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.EllipticArithmetic.AffinePointChange
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Formula
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Banach-contraction formal-group `[m]`-divisibility over complete normed fields

This module establishes uniform analytic formal-group `[m]`-divisibility near the point at
infinity on any short Weierstrass curve `y² = x³ + a x + b` over an arbitrary complete normed
field `K` of characteristic `0` (`[NormedField K] [CompleteSpace K] [CharZero K]`), covering
archimedean (`ℝ`, `ℂ`) and non-archimedean (`ℚ_[p]`, finite number-field completions `K_v`
including `p ∣ m`) fields uniformly without integrality or ultrametric hypotheses.

## Main results

- `existsUnique_fixedPoint_on_closedBall`: Banach contraction fixed-point theorem on a closed
  ball in a complete normed field.
- `formalW`, `formalPt`: analytic formal-group coordinate chart `z = -x / y`, solving
  `w = z³ + a z w² + b w³` on `‖z‖ ≤ formalWRadius a b`.
- `formalAdd`, `formalPt_add`, `norm_formalAddErr_sub_le`: explicit formal group addition law
  matching `WeierstrassCurve.Affine.Point` addition with quadratic-error Lipschitz bounds.
- `formalNsmul`, `formalNsmul_norm_and_pt`, `norm_formalNsmulRem_sub_le`: formal `[k]`-multiple
  with uniform Lipschitz remainder estimate.
- `exists_formalNsmul_neighborhood`: for every `m > 0`, there exists `η > 0` such that every
  affine point `(x, y)` on `shortWeierstrassCurve a b` with `y ≠ 0`, `‖1 / y‖ ≤ η`, and
  `‖x / y‖ ≤ η` lies in `m • (shortWeierstrassCurve a b).toAffine.Point`.
- `exists_banach_sqrt_near`: uniform Banach square-root lifting near any nonzero `y₀ ∈ K`.

## References

- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Ch. IV, §§1–2.
- J.-P. Serre, *Lie Algebras and Lie Groups*, LG 3–4 (openness of `[m]` on local analytic
  Lie groups over complete characteristic-`0` valued fields).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open Polynomial WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
open TruthMines.Core.NumberTheory.EllipticArithmetic (shortWeierstrassCurve)

namespace TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

section FormalGroupBanachDivisibility


/-- Reusable Banach contraction fixed-point theorem on a closed ball `{x : K | ‖x - c‖ ≤ r}` in any
complete normed field `K`: if `g : K → K` maps `{x | ‖x - c‖ ≤ r}` (`0 ≤ r`) into itself with
Lipschitz factor `0 ≤ q < 1`, then `g` has a unique fixed point in `{x | ‖x - c‖ ≤ r}`. -/
theorem existsUnique_fixedPoint_on_closedBall {K : Type*} [NormedField K] [CompleteSpace K]
    (c : K) {r q : ℝ} (hr : 0 ≤ r) (hq_nonneg : 0 ≤ q) (hq_lt : q < 1)
    (g : K → K)
    (hmap : ∀ x : K, ‖x - c‖ ≤ r → ‖g x - c‖ ≤ r)
    (hlip : ∀ x y : K, ‖x - c‖ ≤ r → ‖y - c‖ ≤ r → ‖g x - g y‖ ≤ q * ‖x - y‖) :
    ∃! x : K, ‖x - c‖ ≤ r ∧ g x = x := by
  let B := Metric.closedBall c r
  have _ : CompleteSpace B := (Metric.isClosed_closedBall (x := c) (ε := r)).completeSpace_coe
  have _ : Nonempty B := ⟨⟨c, Metric.mem_closedBall_self hr⟩⟩
  have hmem_norm : ∀ u : B, ‖u.1 - c‖ ≤ r := by
    intro u
    have hu : dist u.1 c ≤ r := Metric.mem_closedBall.mp u.2
    rwa [dist_eq_norm] at hu
  let q_nn : NNReal := ⟨q, hq_nonneg⟩
  have hq_nn_lt : q_nn < 1 := by exact_mod_cast hq_lt
  let gB : B → B := fun x ↦
    ⟨g x.1, by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hmap x.1 (hmem_norm x)⟩
  have hlipB : LipschitzWith q_nn gB := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    change dist (g x.1) (g y.1) ≤ q * dist x.1 y.1
    rw [dist_eq_norm, dist_eq_norm]
    exact hlip x.1 y.1 (hmem_norm x) (hmem_norm y)
  have hcontr : ContractingWith q_nn gB := ⟨hq_nn_lt, hlipB⟩
  let x₀ : B := hcontr.fixedPoint gB
  have hfp : gB x₀ = x₀ := hcontr.fixedPoint_isFixedPt
  have hx₀_ball : ‖x₀.1 - c‖ ≤ r := hmem_norm x₀
  have hx₀_eq : g x₀.1 = x₀.1 := congrArg Subtype.val hfp
  refine ⟨x₀.1, ⟨hx₀_ball, hx₀_eq⟩, ?_⟩
  rintro y ⟨hy_ball, hy_eq⟩
  have hy_mem : y ∈ B := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact hy_ball
  have hy_fp : Function.IsFixedPt gB ⟨y, hy_mem⟩ := Subtype.ext hy_eq
  exact congrArg Subtype.val (hcontr.fixedPoint_unique hy_fp)

/-- Upper scale `M(a, b) = max 1 (max ‖a‖ ‖b‖) ≥ 1` controlling formal-group radii on
`shortWeierstrassCurve a b`. -/
def formalScale {K : Type*} [NormedField K] (a b : K) : ℝ :=
  max 1 (max ‖a‖ ‖b‖)

theorem one_le_formalScale {K : Type*} [NormedField K] (a b : K) :
    1 ≤ formalScale a b :=
  le_max_left _ _

theorem formalScale_pos {K : Type*} [NormedField K] (a b : K) :
    0 < formalScale a b :=
  lt_of_lt_of_le zero_lt_one (one_le_formalScale a b)

theorem norm_a_le_formalScale {K : Type*} [NormedField K] (a b : K) :
    ‖a‖ ≤ formalScale a b :=
  le_trans (le_max_left ‖a‖ ‖b‖) (le_max_right 1 _)

theorem norm_b_le_formalScale {K : Type*} [NormedField K] (a b : K) :
    ‖b‖ ≤ formalScale a b :=
  le_trans (le_max_right ‖a‖ ‖b‖) (le_max_right 1 _)

/-- Radius `r_w(a, b) = 1 / (8 * formalScale a b)` on which `w = z^3 + a z w^2 + b w^3` has a
unique contraction fixed point for `‖z‖ ≤ r_w(a, b)`. -/
def formalWRadius {K : Type*} [NormedField K] (a b : K) : ℝ :=
  1 / (8 * formalScale a b)

theorem formalWRadius_pos {K : Type*} [NormedField K] (a b : K) :
    0 < formalWRadius a b := by
  unfold formalWRadius
  have hM := formalScale_pos a b
  positivity

theorem formalScale_mul_formalWRadius {K : Type*} [NormedField K] (a b : K) :
    formalScale a b * formalWRadius a b = 1 / 8 := by
  unfold formalWRadius
  have hM : formalScale a b ≠ 0 := (formalScale_pos a b).ne'
  field_simp [hM]

theorem formalWRadius_le_one_eighth {K : Type*} [NormedField K] (a b : K) :
    formalWRadius a b ≤ 1 / 8 := by
  have h1 : 1 * formalWRadius a b ≤ formalScale a b * formalWRadius a b :=
    mul_le_mul_of_nonneg_right (one_le_formalScale a b) (formalWRadius_pos a b).le
  linarith [formalScale_mul_formalWRadius a b]

/-- Key contraction step for `w ↦ z^3 + a z w^2 + b w^3` on `‖w‖ ≤ formalWRadius a b`. -/
theorem formalW_step_lip_factor {K : Type*} [NormedField K] (a b z w₁ w₂ : K)
    (hz : ‖z‖ ≤ formalWRadius a b) (hw₁ : ‖w₁‖ ≤ formalWRadius a b)
    (hw₂ : ‖w₂‖ ≤ formalWRadius a b) :
    ‖a * z * (w₁ + w₂) + b * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)‖ ≤ 1 / 2 := by
  have hM_nn : 0 ≤ formalScale a b := (formalScale_pos a b).le
  have hM_rw := formalScale_mul_formalWRadius a b
  have hrw_le := formalWRadius_le_one_eighth a b
  have hrw_nn := (formalWRadius_pos a b).le
  have ha := norm_a_le_formalScale a b
  have hb := norm_b_le_formalScale a b
  have h1 : ‖a * z * (w₁ + w₂)‖ ≤ (1 : ℝ) / 32 := by
    have hmul1 : ‖a‖ * ‖z‖ ≤ formalScale a b * formalWRadius a b :=
      mul_le_mul ha hz (norm_nonneg z) hM_nn
    have hsum1 : ‖w₁ + w₂‖ ≤ 2 * formalWRadius a b := by
      linarith [norm_add_le w₁ w₂]
    calc ‖a * z * (w₁ + w₂)‖
        = (‖a‖ * ‖z‖) * ‖w₁ + w₂‖ := by rw [norm_mul, norm_mul]
      _ ≤ (formalScale a b * formalWRadius a b) * (2 * formalWRadius a b) :=
          mul_le_mul hmul1 hsum1 (norm_nonneg _) (by positivity)
      _ = (1 / 4) * formalWRadius a b := by rw [hM_rw]; ring
      _ ≤ 1 / 32 := by linarith
  have h2 : ‖b * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)‖ ≤ (3 : ℝ) / 64 := by
    have hsq : ‖w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2‖ ≤ 3 * (formalWRadius a b) ^ 2 := by
      calc ‖w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2‖
          ≤ ‖w₁ ^ 2 + w₁ * w₂‖ + ‖w₂ ^ 2‖ := norm_add_le _ _
        _ ≤ ‖w₁ ^ 2‖ + ‖w₁ * w₂‖ + ‖w₂ ^ 2‖ := by gcongr; exact norm_add_le _ _
        _ = ‖w₁‖ ^ 2 + ‖w₁‖ * ‖w₂‖ + ‖w₂‖ ^ 2 := by
            rw [norm_pow, norm_mul, norm_pow]
        _ ≤ formalWRadius a b ^ 2 + formalWRadius a b * formalWRadius a b +
              formalWRadius a b ^ 2 := by
            nlinarith [norm_nonneg w₁, norm_nonneg w₂]
        _ = 3 * (formalWRadius a b) ^ 2 := by ring
    calc ‖b * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)‖
        = ‖b‖ * ‖w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2‖ := norm_mul _ _
      _ ≤ formalScale a b * (3 * (formalWRadius a b) ^ 2) :=
          mul_le_mul hb hsq (norm_nonneg _) hM_nn
      _ = 3 * (formalScale a b * formalWRadius a b) * formalWRadius a b := by ring
      _ ≤ 3 / 64 := by rw [hM_rw]; linarith
  calc ‖a * z * (w₁ + w₂) + b * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)‖
      ≤ ‖a * z * (w₁ + w₂)‖ + ‖b * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)‖ := norm_add_le _ _
    _ ≤ 1 / 2 := by linarith

/-- Existence and uniqueness of the formal-group `w`-coordinate solving
`z^3 + a z w^2 + b w^3 = w` in `‖w‖ ≤ formalWRadius a b` for `‖z‖ ≤ formalWRadius a b`. -/
theorem existsUnique_formalW {K : Type*} [NormedField K] [CompleteSpace K]
    (a b z : K) (hz : ‖z‖ ≤ formalWRadius a b) :
    ∃! w : K, ‖w‖ ≤ formalWRadius a b ∧ z ^ 3 + a * z * w ^ 2 + b * w ^ 3 = w := by
  have hrw_pos := formalWRadius_pos a b
  have hrw_le := formalWRadius_le_one_eighth a b
  let g : K → K := fun w ↦ z ^ 3 + a * z * w ^ 2 + b * w ^ 3
  have hdiff : ∀ w₁ w₂ : K,
      g w₁ - g w₂ = (w₁ - w₂) * (a * z * (w₁ + w₂) + b * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) := by
    intro w₁ w₂; dsimp [g]; ring
  have hlip : ∀ w₁ w₂ : K, ‖w₁ - 0‖ ≤ formalWRadius a b → ‖w₂ - 0‖ ≤ formalWRadius a b →
      ‖g w₁ - g w₂‖ ≤ (1 / 2 : ℝ) * ‖w₁ - w₂‖ := by
    intro w₁ w₂ hw₁ hw₂
    rw [sub_zero] at hw₁ hw₂
    rw [hdiff, norm_mul, mul_comm]
    gcongr
    exact formalW_step_lip_factor a b z w₁ w₂ hz hw₁ hw₂
  have hg0 : ‖g 0‖ ≤ formalWRadius a b / 2 := by
    have h1 : ‖g 0‖ = ‖z‖ ^ 3 := by dsimp [g]; simp [norm_pow]
    rw [h1]
    have hz_nn : 0 ≤ ‖z‖ := norm_nonneg z
    have hz_le_eighth : ‖z‖ ≤ 1 / 8 := le_trans hz hrw_le
    calc ‖z‖ ^ 3 = ‖z‖ ^ 2 * ‖z‖ := by ring
      _ ≤ (1 / 8) ^ 2 * formalWRadius a b := by nlinarith
      _ ≤ formalWRadius a b / 2 := by linarith
  have hmap : ∀ w : K, ‖w - 0‖ ≤ formalWRadius a b → ‖g w - 0‖ ≤ formalWRadius a b := by
    intro w hw
    have hlip0 := hlip w 0 hw (by simp [hrw_pos.le])
    rw [sub_zero] at hw hlip0 ⊢
    calc ‖g w‖ = ‖(g w - g 0) + g 0‖ := by ring_nf
      _ ≤ ‖g w - g 0‖ + ‖g 0‖ := norm_add_le _ _
      _ ≤ (1 / 2) * ‖w‖ + formalWRadius a b / 2 := by linarith
      _ ≤ formalWRadius a b := by linarith
  simpa [sub_zero] using
    existsUnique_fixedPoint_on_closedBall (0 : K) hrw_pos.le (by norm_num) (by norm_num)
      g hmap hlip

/-- Total formal-group `w`-coordinate function `formalW a b z` on `K`. -/
def formalW {K : Type*} [NormedField K] [CompleteSpace K] (a b z : K) : K :=
  if hz : ‖z‖ ≤ formalWRadius a b then
    Classical.choose (existsUnique_formalW a b z hz).exists
  else
    0

theorem formalW_spec {K : Type*} [NormedField K] [CompleteSpace K] (a b z : K)
    (hz : ‖z‖ ≤ formalWRadius a b) :
    ‖formalW a b z‖ ≤ formalWRadius a b ∧
      z ^ 3 + a * z * (formalW a b z) ^ 2 + b * (formalW a b z) ^ 3 = formalW a b z := by
  unfold formalW
  split_ifs
  exact Classical.choose_spec (existsUnique_formalW a b z hz).exists

theorem formalW_unique {K : Type*} [NormedField K] [CompleteSpace K] (a b z w : K)
    (hz : ‖z‖ ≤ formalWRadius a b) (hw : ‖w‖ ≤ formalWRadius a b)
    (heq : z ^ 3 + a * z * w ^ 2 + b * w ^ 3 = w) :
    w = formalW a b z := by
  obtain ⟨w₀, _, huniq⟩ := existsUnique_formalW a b z hz
  have hw_eq : w = w₀ := huniq w ⟨hw, heq⟩
  have hfw_eq : formalW a b z = w₀ := huniq (formalW a b z) (formalW_spec a b z hz)
  exact hw_eq.trans hfw_eq.symm

theorem formalW_zero {K : Type*} [NormedField K] [CompleteSpace K] (a b : K) :
    formalW a b 0 = 0 :=
  (formalW_unique a b 0 0 (by simp [(formalWRadius_pos a b).le])
    (by simp [(formalWRadius_pos a b).le]) (by ring)).symm

theorem norm_formalW_le_two_cube {K : Type*} [NormedField K] [CompleteSpace K] (a b z : K)
    (hz : ‖z‖ ≤ formalWRadius a b) :
    ‖formalW a b z‖ ≤ 2 * ‖z‖ ^ 3 := by
  obtain ⟨hw_rad, heq⟩ := formalW_spec a b z hz
  let w := formalW a b z
  have hfactor : w = z ^ 3 + w * (a * z * (w + 0) + b * (w ^ 2 + w * 0 + 0 ^ 2)) := by
    calc w = z ^ 3 + a * z * w ^ 2 + b * w ^ 3 := heq.symm
      _ = z ^ 3 + w * (a * z * (w + 0) + b * (w ^ 2 + w * 0 + 0 ^ 2)) := by ring
  have hstep := formalW_step_lip_factor a b z w 0 hz hw_rad (by simp [(formalWRadius_pos a b).le])
  have h1 : ‖w‖ ≤ ‖z‖ ^ 3 + (1 / 2) * ‖w‖ := by
    calc ‖w‖ = ‖z ^ 3 + w * (a * z * (w + 0) + b * (w ^ 2 + w * 0 + 0 ^ 2))‖ :=
          congrArg norm hfactor
      _ ≤ ‖z ^ 3‖ + ‖w * (a * z * (w + 0) + b * (w ^ 2 + w * 0 + 0 ^ 2))‖ := norm_add_le _ _
      _ = ‖z‖ ^ 3 + ‖w‖ * ‖a * z * (w + 0) + b * (w ^ 2 + w * 0 + 0 ^ 2)‖ := by
          rw [norm_pow, norm_mul]
      _ ≤ ‖z‖ ^ 3 + ‖w‖ * (1 / 2) := by gcongr
      _ = ‖z‖ ^ 3 + (1 / 2) * ‖w‖ := by ring
  linarith

theorem formalW_eq_zero_iff {K : Type*} [NormedField K] [CompleteSpace K] (a b z : K)
    (hz : ‖z‖ ≤ formalWRadius a b) :
    formalW a b z = 0 ↔ z = 0 := by
  constructor
  · intro hw0
    have heq := (formalW_spec a b z hz).2
    rw [hw0] at heq
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at heq
    exact eq_zero_of_pow_eq_zero heq
  · rintro rfl
    exact formalW_zero a b

theorem norm_formalW_sub_le {K : Type*} [NormedField K] [CompleteSpace K] (a b : K)
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ : δ ≤ formalWRadius a b)
    {z₁ z₂ : K} (hz₁ : ‖z₁‖ ≤ δ) (hz₂ : ‖z₂‖ ≤ δ) :
    ‖formalW a b z₁ - formalW a b z₂‖ ≤ 8 * δ ^ 2 * ‖z₁ - z₂‖ := by
  have hM_nn : 0 ≤ formalScale a b := (formalScale_pos a b).le
  have hz₁_rw : ‖z₁‖ ≤ formalWRadius a b := le_trans hz₁ hδ
  have hz₂_rw : ‖z₂‖ ≤ formalWRadius a b := le_trans hz₂ hδ
  obtain ⟨hw₁_rw, heq₁⟩ := formalW_spec a b z₁ hz₁_rw
  obtain ⟨hw₂_rw, heq₂⟩ := formalW_spec a b z₂ hz₂_rw
  let w₁ := formalW a b z₁
  let w₂ := formalW a b z₂
  have hdiff : w₁ - w₂ =
      (z₁ - z₂) * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + a * w₁ ^ 2) +
        (w₁ - w₂) * (a * z₂ * (w₁ + w₂) + b * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) := by
    linear_combination heq₂ - heq₁
  have hlip := formalW_step_lip_factor a b z₂ w₁ w₂ hz₂_rw hw₁_rw hw₂_rw
  have hw₁_cube := norm_formalW_le_two_cube a b z₁ hz₁_rw
  have hδ_eighth : δ ≤ 1 / 8 := le_trans hδ (formalWRadius_le_one_eighth a b)
  have haw₁ : ‖a * w₁ ^ 2‖ ≤ δ ^ 2 := by
    have hw₁_le : ‖w₁‖ ≤ 2 * δ ^ 3 := le_trans hw₁_cube (by gcongr)
    have hsq_le : ‖w₁‖ ^ 2 ≤ (2 * δ ^ 3) ^ 2 := by gcongr
    have hMδ : formalScale a b * δ ≤ 1 / 8 := by
      calc formalScale a b * δ ≤ formalScale a b * formalWRadius a b :=
            mul_le_mul_of_nonneg_left hδ hM_nn
        _ = 1 / 8 := formalScale_mul_formalWRadius a b
    have hδ3 : δ ^ 3 ≤ (1 / 8) ^ 3 := by gcongr
    have hprod : (formalScale a b * δ) * δ ^ 3 ≤ (1 / 8) * (1 / 8) ^ 3 :=
      mul_le_mul hMδ hδ3 (by positivity) (by norm_num)
    calc ‖a * w₁ ^ 2‖ = ‖a‖ * ‖w₁‖ ^ 2 := by rw [norm_mul, norm_pow]
      _ ≤ formalScale a b * (2 * δ ^ 3) ^ 2 :=
          mul_le_mul (norm_a_le_formalScale a b) hsq_le (by positivity) hM_nn
      _ = 4 * ((formalScale a b * δ) * δ ^ 3) * δ ^ 2 := by ring
      _ ≤ 4 * ((1 / 8) * (1 / 8) ^ 3) * δ ^ 2 := by
          have h4 : 4 * ((formalScale a b * δ) * δ ^ 3) ≤ 4 * ((1 / 8) * (1 / 8) ^ 3) := by
            linarith
          exact mul_le_mul_of_nonneg_right h4 (sq_nonneg δ)
      _ ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
  have hnum : ‖z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + a * w₁ ^ 2‖ ≤ 4 * δ ^ 2 := by
    calc ‖z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + a * w₁ ^ 2‖
        ≤ ‖z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2‖ + ‖a * w₁ ^ 2‖ := norm_add_le _ _
      _ ≤ (‖z₁ ^ 2 + z₁ * z₂‖ + ‖z₂ ^ 2‖) + δ ^ 2 := by
          gcongr; exact norm_add_le _ _
      _ ≤ (‖z₁ ^ 2‖ + ‖z₁ * z₂‖ + ‖z₂ ^ 2‖) + δ ^ 2 := by
          gcongr; exact norm_add_le _ _
      _ = ‖z₁‖ ^ 2 + ‖z₁‖ * ‖z₂‖ + ‖z₂‖ ^ 2 + δ ^ 2 := by
          rw [norm_pow, norm_mul, norm_pow]
      _ ≤ δ ^ 2 + δ * δ + δ ^ 2 + δ ^ 2 := by
          nlinarith [norm_nonneg z₁, norm_nonneg z₂]
      _ = 4 * δ ^ 2 := by ring
  have hmain : ‖w₁ - w₂‖ ≤ 4 * δ ^ 2 * ‖z₁ - z₂‖ + (1 / 2) * ‖w₁ - w₂‖ := by
    calc ‖w₁ - w₂‖
        = ‖(z₁ - z₂) * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + a * w₁ ^ 2) +
            (w₁ - w₂) * (a * z₂ * (w₁ + w₂) + b * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2))‖ :=
          congrArg norm hdiff
      _ ≤ ‖(z₁ - z₂) * (z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + a * w₁ ^ 2)‖ +
            ‖(w₁ - w₂) * (a * z₂ * (w₁ + w₂) + b * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2))‖ :=
          norm_add_le _ _
      _ = ‖z₁ - z₂‖ * ‖z₁ ^ 2 + z₁ * z₂ + z₂ ^ 2 + a * w₁ ^ 2‖ +
            ‖w₁ - w₂‖ * ‖a * z₂ * (w₁ + w₂) + b * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖z₁ - z₂‖ * (4 * δ ^ 2) + ‖w₁ - w₂‖ * (1 / 2) := by gcongr
      _ = 4 * δ ^ 2 * ‖z₁ - z₂‖ + (1 / 2) * ‖w₁ - w₂‖ := by ring
  linarith

/-- Any point `(x, y)` on `shortWeierstrassCurve a b` (`y^2 = x^3 + a x + b`) with `y ≠ 0` is
automatically nonsingular (`2 y ≠ 0` in characteristic `0`). -/
theorem shortWeierstrassCurve_nonsingular_of_y_ne_zero {K : Type*} [Field K] [CharZero K]
    (a b x y : K) (heq : y ^ 2 = x ^ 3 + a * x + b) (hy : y ≠ 0) :
    (shortWeierstrassCurve a b).toAffine.Nonsingular x y := by
  rw [WeierstrassCurve.Affine.nonsingular_iff']
  refine ⟨?_, Or.inr ?_⟩
  · simp only [shortWeierstrassCurve, WeierstrassCurve.Affine.Equation,
      WeierstrassCurve.Affine.polynomial, evalEval_add, evalEval_sub, evalEval_mul, evalEval_pow,
      evalEval_C, evalEval_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    linear_combination heq
  · simp only [shortWeierstrassCurve, zero_mul, add_zero]
    exact mul_ne_zero two_ne_zero hy

/-- Projective formal-group parameterization `formalPt a b z ∈ (shortWeierstrassCurve a b).toAffine.Point`
for `‖z‖ ≤ formalWRadius a b`: maps `0 ↦ 0` and nonzero `z ↦ (z / w(z), -1 / w(z))`. -/
def formalPt {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K]
    (a b z : K) : (shortWeierstrassCurve a b).toAffine.Point :=
  if hz_rad : ‖z‖ ≤ formalWRadius a b then
    if hz0 : z = 0 then
      0
    else
      let w := formalW a b z
      have hw_ne : w ≠ 0 := fun hw0 ↦ hz0 ((formalW_eq_zero_iff a b z hz_rad).mp hw0)
      have hcurve : (-1 / w) ^ 2 = (z / w) ^ 3 + a * (z / w) + b := by
        have hw_eq := (formalW_spec a b z hz_rad).2
        have hw3_ne : w ^ 3 ≠ 0 := pow_ne_zero 3 hw_ne
        field_simp [hw_ne, hw3_ne]
        linear_combination -hw_eq
      Point.some (z / w) (-1 / w)
        (shortWeierstrassCurve_nonsingular_of_y_ne_zero a b (z / w) (-1 / w) hcurve
          (div_ne_zero (neg_ne_zero.mpr one_ne_zero) hw_ne))
  else
    0

theorem formalPt_zero {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K] (a b : K) :
    formalPt a b 0 = 0 := by
  have h0_rad : ‖(0 : K)‖ ≤ formalWRadius a b := by simp [(formalWRadius_pos a b).le]
  unfold formalPt
  rw [dite_eq_left_of_eq_true (eq_true h0_rad), dite_eq_left_of_eq_true (eq_true rfl)]

theorem exists_formalPt_eq_some {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K]
    (a b z : K) (hz_rad : ‖z‖ ≤ formalWRadius a b) (hz0 : z ≠ 0) :
    ∃ hns : (shortWeierstrassCurve a b).toAffine.Nonsingular
        (z / formalW a b z) (-1 / formalW a b z),
      formalPt a b z = Point.some (z / formalW a b z) (-1 / formalW a b z) hns := by
  unfold formalPt
  rw [dite_eq_left_of_eq_true (eq_true hz_rad), dite_eq_right_of_eq_false (eq_false hz0)]
  exact ⟨_, rfl⟩

/-- Every affine point `Point.some x y hns` on `shortWeierstrassCurve a b` with `y ≠ 0`,
`‖1 / y‖ ≤ formalWRadius a b`, and `‖x / y‖ ≤ formalWRadius a b` equals `formalPt a b (-x / y)`. -/
theorem formalPt_neg_div_of_some {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K]
    (a b x y : K) (hns : (shortWeierstrassCurve a b).toAffine.Nonsingular x y)
    (hy : y ≠ 0) (hw_le : ‖1 / y‖ ≤ formalWRadius a b) (hz_le : ‖x / y‖ ≤ formalWRadius a b) :
    formalPt a b (-x / y) = Point.some x y hns := by
  have hy_eq : y ^ 2 = x ^ 3 + a * x + b := by
    have heq := hns.1
    simp only [shortWeierstrassCurve, WeierstrassCurve.Affine.Equation,
      WeierstrassCurve.Affine.polynomial, evalEval_add, evalEval_sub, evalEval_mul, evalEval_pow,
      evalEval_C, evalEval_X, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X] at heq
    linear_combination heq
  let z := -x / y
  let w := -1 / y
  have hz_rad : ‖z‖ ≤ formalWRadius a b := by
    have h1 : z = -(x / y) := neg_div y x
    rw [h1, norm_neg]; exact hz_le
  have hw_rad : ‖w‖ ≤ formalWRadius a b := by
    have h1 : w = -(1 / y) := neg_div y 1
    rw [h1, norm_neg]; exact hw_le
  have hw_eq : z ^ 3 + a * z * w ^ 2 + b * w ^ 3 = w := by
    dsimp [z, w]
    have hy3 : y ^ 3 ≠ 0 := pow_ne_zero 3 hy
    field_simp [hy, hy3]
    linear_combination hy_eq
  have hw_formal : w = formalW a b z := formalW_unique a b z w hz_rad hw_rad hw_eq
  have hw_ne : w ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) hy
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, formalW_zero] at hw_formal
    exact hw_ne hw_formal
  change (if hz_r : ‖z‖ ≤ formalWRadius a b then
      if hz_0 : z = 0 then 0 else _ else 0) = Point.some x y hns
  rw [dite_eq_left_of_eq_true (eq_true hz_rad), dite_eq_right_of_eq_false (eq_false hz0), Point.some.injEq]
  change (z / formalW a b z = x) ∧ (-1 / formalW a b z = y)
  rw [← hw_formal]
  dsimp [z, w]
  constructor <;> field_simp [hy]

/-- Formal-group chord/tangent slope `λ(z₁, z₂)` on `shortWeierstrassCurve a b`. -/
def formalLam {K : Type*} [NormedField K] [CompleteSpace K] (a b z₁ z₂ : K) : K :=
  let w₁ := formalW a b z₁
  let w₂ := formalW a b z₂
  (z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 + a * w₁ ^ 2) /
    (1 - a * z₂ * (w₂ + w₁) - b * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2))

/-- Formal-group intercept `ν(z₁, z₂) = w(z₁) - λ(z₁, z₂) z₁`. -/
def formalNu {K : Type*} [NormedField K] [CompleteSpace K] (a b z₁ z₂ : K) : K :=
  formalW a b z₁ - formalLam a b z₁ z₂ * z₁

/-- Nonlinear remainder `E(z₁, z₂) = F(z₁, z₂) - (z₁ + z₂)` of the formal-group addition law. -/
def formalAddErr {K : Type*} [NormedField K] [CompleteSpace K] (a b z₁ z₂ : K) : K :=
  let lam := formalLam a b z₁ z₂
  let nu := formalNu a b z₁ z₂
  (2 * a * lam * nu + 3 * b * lam ^ 2 * nu) / (1 + a * lam ^ 2 + b * lam ^ 3)

/-- Exact formal-group addition law `F(z₁, z₂) = z₁ + z₂ + E(z₁, z₂)` near `0`. -/
def formalAdd {K : Type*} [NormedField K] [CompleteSpace K] (a b z₁ z₂ : K) : K :=
  z₁ + z₂ + formalAddErr a b z₁ z₂

/-- Safe formal-group addition radius `formalAddRadius a b = 1 / (128 * formalScale a b)`. -/
def formalAddRadius {K : Type*} [NormedField K] (a b : K) : ℝ :=
  1 / (128 * formalScale a b)

theorem formalAddRadius_pos {K : Type*} [NormedField K] (a b : K) :
    0 < formalAddRadius a b := by
  unfold formalAddRadius
  have hM := formalScale_pos a b
  positivity

theorem formalScale_mul_formalAddRadius {K : Type*} [NormedField K] (a b : K) :
    formalScale a b * formalAddRadius a b = 1 / 128 := by
  unfold formalAddRadius
  have hM : formalScale a b ≠ 0 := (formalScale_pos a b).ne'
  field_simp [hM]

theorem formalAddRadius_le_formalWRadius {K : Type*} [NormedField K] (a b : K) :
    formalAddRadius a b ≤ formalWRadius a b := by
  have hM_pos := formalScale_pos a b
  have h1 : formalWRadius a b = 16 * formalAddRadius a b := by
    unfold formalWRadius formalAddRadius
    have hM_ne : formalScale a b ≠ 0 := hM_pos.ne'
    field_simp [hM_ne]; ring
  linarith [formalAddRadius_pos a b]

theorem formalAddRadius_le_inv_128 {K : Type*} [NormedField K] (a b : K) :
    formalAddRadius a b ≤ 1 / 128 := by
  have h1 : 1 * formalAddRadius a b ≤ formalScale a b * formalAddRadius a b :=
    mul_le_mul_of_nonneg_right (one_le_formalScale a b) (formalAddRadius_pos a b).le
  linarith [formalScale_mul_formalAddRadius a b]

/-- Uniform denominator, magnitude, and curve-closure bounds for `formalLam`, `formalNu`, and
`formalAdd` when `‖z₁‖, ‖z₂‖ ≤ δ ≤ formalAddRadius a b`. -/
theorem formalAdd_bounds {K : Type*} [NormedField K] [CompleteSpace K] (a b : K)
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ : δ ≤ formalAddRadius a b)
    {z₁ z₂ : K} (hz₁ : ‖z₁‖ ≤ δ) (hz₂ : ‖z₂‖ ≤ δ) :
    let w₁ := formalW a b z₁
    let w₂ := formalW a b z₂
    let den_lam := 1 - a * z₂ * (w₂ + w₁) - b * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)
    let lam := formalLam a b z₁ z₂
    let nu := formalNu a b z₁ z₂
    let D := 1 + a * lam ^ 2 + b * lam ^ 3
    (1 / 2 : ℝ) ≤ ‖den_lam‖ ∧
    den_lam ≠ 0 ∧
    ‖lam‖ ≤ 8 * δ ^ 2 ∧
    ‖nu‖ ≤ 10 * δ ^ 3 ∧
    (1 / 2 : ℝ) ≤ ‖D‖ ∧
    D ≠ 0 ∧
    b * nu ^ 2 - 1 ≠ 0 ∧
    ‖formalAddErr a b z₁ z₂‖ ≤ δ ^ 2 ∧
    ‖formalAdd a b z₁ z₂‖ ≤ 3 * δ ∧
    ‖formalAdd a b z₁ z₂‖ ≤ formalWRadius a b ∧
    ‖lam * formalAdd a b z₁ z₂ - nu‖ ≤ formalWRadius a b := by
  intro w₁ w₂ den_lam lam nu D
  have hM_pos := formalScale_pos a b
  have hM_nn := hM_pos.le
  have hδ_rw : δ ≤ formalWRadius a b := le_trans hδ (formalAddRadius_le_formalWRadius a b)
  have hδ_128 : δ ≤ 1 / 128 := le_trans hδ (formalAddRadius_le_inv_128 a b)
  have hMδ : formalScale a b * δ ≤ 1 / 128 := by
    calc formalScale a b * δ ≤ formalScale a b * formalAddRadius a b :=
          mul_le_mul_of_nonneg_left hδ hM_nn
      _ = 1 / 128 := formalScale_mul_formalAddRadius a b
  have hz₁_rw : ‖z₁‖ ≤ formalWRadius a b := le_trans hz₁ hδ_rw
  have hz₂_rw : ‖z₂‖ ≤ formalWRadius a b := le_trans hz₂ hδ_rw
  have hw₁_rw := (formalW_spec a b z₁ hz₁_rw).1
  have hw₂_rw := (formalW_spec a b z₂ hz₂_rw).1
  have hw₁_cube : ‖w₁‖ ≤ 2 * δ ^ 3 :=
    le_trans (norm_formalW_le_two_cube a b z₁ hz₁_rw) (by gcongr)
  have hw₂_cube : ‖w₂‖ ≤ 2 * δ ^ 3 :=
    le_trans (norm_formalW_le_two_cube a b z₂ hz₂_rw) (by gcongr)
  have hden_sub : ‖1 - den_lam‖ ≤ 1 / 2 := by
    have hEq : 1 - den_lam = a * z₂ * (w₂ + w₁) + b * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2) := by
      dsimp [den_lam]; ring
    rw [hEq]
    exact formalW_step_lip_factor a b z₂ w₂ w₁ hz₂_rw hw₂_rw hw₁_rw
  have hden_ge : (1 / 2 : ℝ) ≤ ‖den_lam‖ := by
    have htri : ‖(1 : K)‖ ≤ ‖1 - den_lam‖ + ‖den_lam‖ := by
      simpa using norm_add_le (1 - den_lam) den_lam
    rw [norm_one] at htri
    linarith
  have hden_ne : den_lam ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hden_ge; linarith
  have hδ2 : δ ^ 2 ≤ (1 / 128) ^ 2 := by gcongr
  have hδ3 : δ ^ 3 ≤ (1 / 128) ^ 3 := by gcongr
  have hδ4 : δ ^ 4 ≤ (1 / 128) ^ 4 := by gcongr
  have hδ5 : δ ^ 5 ≤ (1 / 128) ^ 5 := by gcongr
  have haw₁ : ‖a * w₁ ^ 2‖ ≤ δ ^ 2 := by
    have hw₁_sq : ‖w₁‖ ^ 2 ≤ (2 * δ ^ 3) ^ 2 := by gcongr
    have hprod : (formalScale a b * δ) * δ ^ 3 ≤ (1 / 128) * (1 / 128) ^ 3 :=
      mul_le_mul hMδ hδ3 (by positivity) (by norm_num)
    calc ‖a * w₁ ^ 2‖ = ‖a‖ * ‖w₁‖ ^ 2 := by rw [norm_mul, norm_pow]
      _ ≤ formalScale a b * (2 * δ ^ 3) ^ 2 :=
          mul_le_mul (norm_a_le_formalScale a b) hw₁_sq (by positivity) hM_nn
      _ = 4 * ((formalScale a b * δ) * δ ^ 3) * δ ^ 2 := by ring
      _ ≤ 4 * ((1 / 128) * (1 / 128) ^ 3) * δ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)
      _ ≤ δ ^ 2 := by nlinarith [sq_nonneg δ]
  have hnum_lam : ‖z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 + a * w₁ ^ 2‖ ≤ 4 * δ ^ 2 := by
    calc ‖z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 + a * w₁ ^ 2‖
        ≤ ‖z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2‖ + ‖a * w₁ ^ 2‖ := norm_add_le _ _
      _ ≤ (‖z₂ ^ 2 + z₁ * z₂‖ + ‖z₁ ^ 2‖) + δ ^ 2 := by gcongr; exact norm_add_le _ _
      _ ≤ (‖z₂ ^ 2‖ + ‖z₁ * z₂‖ + ‖z₁ ^ 2‖) + δ ^ 2 := by gcongr; exact norm_add_le _ _
      _ = ‖z₂‖ ^ 2 + ‖z₁‖ * ‖z₂‖ + ‖z₁‖ ^ 2 + δ ^ 2 := by
          rw [norm_pow, norm_mul, norm_pow]
      _ ≤ δ ^ 2 + δ * δ + δ ^ 2 + δ ^ 2 := by nlinarith [norm_nonneg z₁, norm_nonneg z₂]
      _ = 4 * δ ^ 2 := by ring
  have hlam_le : ‖lam‖ ≤ 8 * δ ^ 2 := by
    change ‖(z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 + a * w₁ ^ 2) / den_lam‖ ≤ 8 * δ ^ 2
    rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hden_ge)]
    have h1 : 8 * δ ^ 2 * (1 / 2 : ℝ) ≤ 8 * δ ^ 2 * ‖den_lam‖ :=
      mul_le_mul_of_nonneg_left hden_ge (by positivity)
    linarith
  have hnu_le : ‖nu‖ ≤ 10 * δ ^ 3 := by
    calc ‖nu‖ = ‖w₁ - lam * z₁‖ := rfl
      _ ≤ ‖w₁‖ + ‖lam * z₁‖ := norm_sub_le _ _
      _ = ‖w₁‖ + ‖lam‖ * ‖z₁‖ := by rw [norm_mul]
      _ ≤ 2 * δ ^ 3 + (8 * δ ^ 2) * δ := by gcongr
      _ = 10 * δ ^ 3 := by ring
  have hD_sub : ‖D - 1‖ ≤ 1 / 2 := by
    have hEq : D - 1 = a * lam ^ 2 + b * lam ^ 3 := by dsimp [D]; ring
    rw [hEq]
    have hlam2 : ‖lam‖ ^ 2 ≤ (8 * δ ^ 2) ^ 2 := by gcongr
    have hlam3 : ‖lam‖ ^ 3 ≤ (8 * δ ^ 2) ^ 3 := by gcongr
    have hprod3 : (formalScale a b * δ) * δ ^ 3 ≤ (1 / 128) * (1 / 128) ^ 3 :=
      mul_le_mul hMδ hδ3 (by positivity) (by norm_num)
    have hprod5 : (formalScale a b * δ) * δ ^ 5 ≤ (1 / 128) * (1 / 128) ^ 5 :=
      mul_le_mul hMδ hδ5 (by positivity) (by norm_num)
    have h1 : ‖a * lam ^ 2‖ ≤ 1 / 4 := by
      calc ‖a * lam ^ 2‖ = ‖a‖ * ‖lam‖ ^ 2 := by rw [norm_mul, norm_pow]
        _ ≤ formalScale a b * (8 * δ ^ 2) ^ 2 :=
            mul_le_mul (norm_a_le_formalScale a b) hlam2 (by positivity) hM_nn
        _ = 64 * ((formalScale a b * δ) * δ ^ 3) := by ring
        _ ≤ 1 / 4 := by linarith
    have h2 : ‖b * lam ^ 3‖ ≤ 1 / 4 := by
      calc ‖b * lam ^ 3‖ = ‖b‖ * ‖lam‖ ^ 3 := by rw [norm_mul, norm_pow]
        _ ≤ formalScale a b * (8 * δ ^ 2) ^ 3 :=
            mul_le_mul (norm_b_le_formalScale a b) hlam3 (by positivity) hM_nn
        _ = 512 * ((formalScale a b * δ) * δ ^ 5) := by ring
        _ ≤ 1 / 4 := by linarith
    calc ‖a * lam ^ 2 + b * lam ^ 3‖ ≤ ‖a * lam ^ 2‖ + ‖b * lam ^ 3‖ := norm_add_le _ _
      _ ≤ 1 / 2 := by linarith
  have hD_ge : (1 / 2 : ℝ) ≤ ‖D‖ := by
    have htri : ‖(1 : K)‖ ≤ ‖D - 1‖ + ‖D‖ := by
      have h1 : (1 : K) = -(D - 1) + D := by ring
      calc ‖(1 : K)‖ = ‖-(D - 1) + D‖ := congrArg norm h1
        _ ≤ ‖-(D - 1)‖ + ‖D‖ := norm_add_le _ _
        _ = ‖D - 1‖ + ‖D‖ := by rw [norm_neg]
    rw [norm_one] at htri
    linarith
  have hD_ne : D ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hD_ge; linarith
  have hbnu_ne : b * nu ^ 2 - 1 ≠ 0 := by
    intro h0
    have hbeq : b * nu ^ 2 = 1 := sub_eq_zero.mp h0
    have hnu2 : ‖nu‖ ^ 2 ≤ (10 * δ ^ 3) ^ 2 := by gcongr
    have hprod5 : (formalScale a b * δ) * δ ^ 5 ≤ (1 / 128) * (1 / 128) ^ 5 :=
      mul_le_mul hMδ hδ5 (by positivity) (by norm_num)
    have hbnorm : ‖b * nu ^ 2‖ < 1 := by
      calc ‖b * nu ^ 2‖ = ‖b‖ * ‖nu‖ ^ 2 := by rw [norm_mul, norm_pow]
        _ ≤ formalScale a b * (10 * δ ^ 3) ^ 2 :=
            mul_le_mul (norm_b_le_formalScale a b) hnu2 (by positivity) hM_nn
        _ = 100 * ((formalScale a b * δ) * δ ^ 5) := by ring
        _ < 1 := by linarith
    rw [hbeq, norm_one] at hbnorm
    linarith
  have hC2_le : ‖2 * a * lam * nu + 3 * b * lam ^ 2 * nu‖ ≤ (1 / 2) * δ ^ 2 := by
    have h2norm : ‖(2 : K)‖ ≤ 2 := by
      simpa [one_add_one_eq_two] using norm_add_le (1 : K) 1
    have h3norm : ‖(3 : K)‖ ≤ 3 := by
      have h3eq : (3 : K) = (2 : K) + 1 := by norm_num
      calc ‖(3 : K)‖ = ‖(2 : K) + 1‖ := congrArg norm h3eq
        _ ≤ ‖(2 : K)‖ + ‖(1 : K)‖ := norm_add_le _ _
        _ ≤ 3 := by rw [norm_one]; linarith
    have h1 : ‖2 * a * lam * nu‖ ≤ (1 / 4) * δ ^ 2 := by
      have hm1 : ‖(2 : K)‖ * ‖a‖ ≤ 2 * formalScale a b :=
        mul_le_mul h2norm (norm_a_le_formalScale a b) (norm_nonneg a) (by norm_num)
      have hm2 : ‖lam‖ * ‖nu‖ ≤ (8 * δ ^ 2) * (10 * δ ^ 3) :=
        mul_le_mul hlam_le hnu_le (norm_nonneg nu) (by positivity)
      have hprod2 : (formalScale a b * δ) * δ ^ 2 ≤ (1 / 128) * (1 / 128) ^ 2 :=
        mul_le_mul hMδ hδ2 (by positivity) (by norm_num)
      calc ‖2 * a * lam * nu‖ = (‖(2 : K)‖ * ‖a‖) * (‖lam‖ * ‖nu‖) := by
            rw [norm_mul, norm_mul, norm_mul]; ring
        _ ≤ (2 * formalScale a b) * ((8 * δ ^ 2) * (10 * δ ^ 3)) :=
            mul_le_mul hm1 hm2 (by positivity) (by positivity)
        _ = 160 * ((formalScale a b * δ) * δ ^ 2) * δ ^ 2 := by ring
        _ ≤ 160 * ((1 / 128) * (1 / 128) ^ 2) * δ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)
        _ ≤ (1 / 4) * δ ^ 2 := by nlinarith [sq_nonneg δ]
    have h2 : ‖3 * b * lam ^ 2 * nu‖ ≤ (1 / 4) * δ ^ 2 := by
      have hm1 : ‖(3 : K)‖ * ‖b‖ ≤ 3 * formalScale a b :=
        mul_le_mul h3norm (norm_b_le_formalScale a b) (norm_nonneg b) (by norm_num)
      have hlam2 : ‖lam‖ ^ 2 ≤ (8 * δ ^ 2) ^ 2 := by gcongr
      have hm2 : ‖lam‖ ^ 2 * ‖nu‖ ≤ (8 * δ ^ 2) ^ 2 * (10 * δ ^ 3) :=
        mul_le_mul hlam2 hnu_le (norm_nonneg nu) (by positivity)
      have hprod4 : (formalScale a b * δ) * δ ^ 4 ≤ (1 / 128) * (1 / 128) ^ 4 :=
        mul_le_mul hMδ hδ4 (by positivity) (by norm_num)
      calc ‖3 * b * lam ^ 2 * nu‖ = (‖(3 : K)‖ * ‖b‖) * (‖lam‖ ^ 2 * ‖nu‖) := by
            rw [norm_mul, norm_mul, norm_mul, norm_pow]; ring
        _ ≤ (3 * formalScale a b) * ((8 * δ ^ 2) ^ 2 * (10 * δ ^ 3)) :=
            mul_le_mul hm1 hm2 (by positivity) (by positivity)
        _ = 1920 * ((formalScale a b * δ) * δ ^ 4) * δ ^ 2 := by ring
        _ ≤ 1920 * ((1 / 128) * (1 / 128) ^ 4) * δ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)
        _ ≤ (1 / 4) * δ ^ 2 := by nlinarith [sq_nonneg δ]
    calc ‖2 * a * lam * nu + 3 * b * lam ^ 2 * nu‖
        ≤ ‖2 * a * lam * nu‖ + ‖3 * b * lam ^ 2 * nu‖ := norm_add_le _ _
      _ ≤ (1 / 2) * δ ^ 2 := by linarith
  have herr_le : ‖formalAddErr a b z₁ z₂‖ ≤ δ ^ 2 := by
    change ‖(2 * a * lam * nu + 3 * b * lam ^ 2 * nu) / D‖ ≤ δ ^ 2
    rw [norm_div, div_le_iff₀ (lt_of_lt_of_le (by norm_num) hD_ge)]
    have h1 : δ ^ 2 * (1 / 2 : ℝ) ≤ δ ^ 2 * ‖D‖ :=
      mul_le_mul_of_nonneg_left hD_ge (sq_nonneg δ)
    linarith
  have hadd_le : ‖formalAdd a b z₁ z₂‖ ≤ 3 * δ := by
    calc ‖formalAdd a b z₁ z₂‖ = ‖z₁ + z₂ + formalAddErr a b z₁ z₂‖ := rfl
      _ ≤ ‖z₁ + z₂‖ + ‖formalAddErr a b z₁ z₂‖ := norm_add_le _ _
      _ ≤ (‖z₁‖ + ‖z₂‖) + δ ^ 2 := by gcongr; exact norm_add_le _ _
      _ ≤ δ + δ + (1 / 128) * δ := by nlinarith
      _ ≤ 3 * δ := by linarith
  have hrw_eq_16 : formalWRadius a b = 16 * formalAddRadius a b := by
    unfold formalWRadius formalAddRadius
    have hM_ne : formalScale a b ≠ 0 := hM_pos.ne'
    field_simp [hM_ne]; ring
  have h3δ_le_rw : 3 * δ ≤ formalWRadius a b := by
    rw [hrw_eq_16]
    linarith [formalAddRadius_pos a b]
  have hadd_rw : ‖formalAdd a b z₁ z₂‖ ≤ formalWRadius a b := le_trans hadd_le h3δ_le_rw
  have hw3_rw : ‖lam * formalAdd a b z₁ z₂ - nu‖ ≤ formalWRadius a b := by
    calc ‖lam * formalAdd a b z₁ z₂ - nu‖
        ≤ ‖lam * formalAdd a b z₁ z₂‖ + ‖nu‖ := norm_sub_le _ _
      _ = ‖lam‖ * ‖formalAdd a b z₁ z₂‖ + ‖nu‖ := by rw [norm_mul]
      _ ≤ (8 * δ ^ 2) * (3 * δ) + 10 * δ ^ 3 := by gcongr
      _ = (34 * δ ^ 2) * δ := by ring
      _ ≤ (34 * (1 / 128) ^ 2) * formalAddRadius a b :=
          mul_le_mul (by linarith) hδ hδ_nn (by norm_num)
      _ ≤ formalWRadius a b := by
          rw [hrw_eq_16]
          linarith [formalAddRadius_pos a b]
  exact ⟨hden_ge, hden_ne, hlam_le, hnu_le, hD_ge, hD_ne, hbnu_ne, herr_le, hadd_le, hadd_rw,
    hw3_rw⟩

/-- **Exact Group-Homomorphism Property of `formalPt` Near `0`**:
For all `z₁, z₂ ∈ K` with `‖z₁‖, ‖z₂‖ ≤ formalAddRadius a b`,
`formalPt a b z₁ + formalPt a b z₂ = formalPt a b (formalAdd a b z₁ z₂)`. -/
theorem formalPt_add {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K]
    (a b z₁ z₂ : K) (hz₁ : ‖z₁‖ ≤ formalAddRadius a b) (hz₂ : ‖z₂‖ ≤ formalAddRadius a b) :
    formalPt a b z₁ + formalPt a b z₂ = formalPt a b (formalAdd a b z₁ z₂) := by
  have hrad_nn := (formalAddRadius_pos a b).le
  obtain ⟨_, hden_ne, _, _, _, hD_ne, _, _, _, hadd_rw, hw3_rw⟩ :=
    formalAdd_bounds a b hrad_nn le_rfl hz₁ hz₂
  have hz₁_rw : ‖z₁‖ ≤ formalWRadius a b :=
    le_trans hz₁ (formalAddRadius_le_formalWRadius a b)
  have hz₂_rw : ‖z₂‖ ≤ formalWRadius a b :=
    le_trans hz₂ (formalAddRadius_le_formalWRadius a b)
  let w₁ := formalW a b z₁
  let w₂ := formalW a b z₂
  have heq₁ := (formalW_spec a b z₁ hz₁_rw).2
  have heq₂ := (formalW_spec a b z₂ hz₂_rw).2
  let den_lam := 1 - a * z₂ * (w₂ + w₁) - b * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)
  let lam := formalLam a b z₁ z₂
  let nu := formalNu a b z₁ z₂
  let D := 1 + a * lam ^ 2 + b * lam ^ 3
  let C₂ := 2 * a * lam * nu + 3 * b * lam ^ 2 * nu
  let C₁ := a * nu ^ 2 + 3 * b * lam * nu ^ 2 - lam
  let C₀ := b * nu ^ 3 - nu
  have hlam_mul : lam * den_lam = z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 + a * w₁ ^ 2 :=
    div_mul_cancel₀ _ hden_ne
  have hw₁_line : lam * z₁ + nu = w₁ := by dsimp [nu, formalNu]; ring
  have hw₂_sub_den : (w₂ - w₁) * den_lam =
      (z₂ - z₁) * (z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 + a * w₁ ^ 2) := by
    dsimp [den_lam, w₁, w₂]
    linear_combination heq₁ - heq₂
  have hw₂_sub : w₂ - w₁ = lam * (z₂ - z₁) := by
    apply mul_right_cancel₀ hden_ne
    rw [hw₂_sub_den]
    calc (z₂ - z₁) * (z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 + a * w₁ ^ 2)
        = (z₂ - z₁) * (lam * den_lam) := by rw [hlam_mul]
      _ = lam * (z₂ - z₁) * den_lam := by ring
  have hw₂_line : lam * z₂ + nu = w₂ := by
    dsimp [nu, formalNu]
    linear_combination -hw₂_sub
  -- Case 1: z₁ = 0
  by_cases hz₁0 : z₁ = 0
  · subst hz₁0
    have hw₁0 : w₁ = 0 := formalW_zero a b
    have hnu0 : nu = 0 := by dsimp [nu, formalNu, w₁] at hw₁0 ⊢; rw [hw₁0, mul_zero, sub_self]
    have herr0 : formalAddErr a b 0 z₂ = 0 := by
      change (2 * a * lam * nu + 3 * b * lam ^ 2 * nu) / D = 0
      rw [hnu0]; simp
    have hF : formalAdd a b 0 z₂ = z₂ := by
      unfold formalAdd; rw [herr0, zero_add, add_zero]
    rw [formalPt_zero, zero_add, hF]
  -- Case 2: z₂ = 0
  by_cases hz₂0 : z₂ = 0
  · subst hz₂0
    have hw₂0 : w₂ = 0 := formalW_zero a b
    have hnu0 : nu = 0 := by
      have h1 := hw₂_line
      rw [mul_zero, zero_add] at h1
      exact h1.trans hw₂0
    have herr0 : formalAddErr a b z₁ 0 = 0 := by
      change (2 * a * lam * nu + 3 * b * lam ^ 2 * nu) / D = 0
      rw [hnu0]; simp
    have hF : formalAdd a b z₁ 0 = z₁ := by
      unfold formalAdd; rw [herr0, add_zero, add_zero]
    rw [formalPt_zero, add_zero, hF]
  -- Both z₁ ≠ 0 and z₂ ≠ 0 (so w₁ ≠ 0 and w₂ ≠ 0)
  have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ hz₁0 ((formalW_eq_zero_iff a b z₁ hz₁_rw).mp h0)
  have hw₂_ne : w₂ ≠ 0 := fun h0 ↦ hz₂0 ((formalW_eq_zero_iff a b z₂ hz₂_rw).mp h0)
  let F := formalAdd a b z₁ z₂
  let z_int := -F
  let w_int := lam * z_int + nu
  have hE₁ : D * z₁ ^ 3 + C₂ * z₁ ^ 2 + C₁ * z₁ + C₀ = 0 := by
    have h1 : D * z₁ ^ 3 + C₂ * z₁ ^ 2 + C₁ * z₁ + C₀ =
        z₁ ^ 3 + a * z₁ * (lam * z₁ + nu) ^ 2 + b * (lam * z₁ + nu) ^ 3 - (lam * z₁ + nu) := by
      dsimp [D, C₂, C₁, C₀]; ring
    rw [h1, hw₁_line, heq₁, sub_self]
  have hP₂ : D * z₂ ^ 3 + C₂ * z₂ ^ 2 + C₁ * z₂ + C₀ = 0 := by
    have h1 : D * z₂ ^ 3 + C₂ * z₂ ^ 2 + C₁ * z₂ + C₀ =
        z₂ ^ 3 + a * z₂ * (lam * z₂ + nu) ^ 2 + b * (lam * z₂ + nu) ^ 3 - (lam * z₂ + nu) := by
      dsimp [D, C₂, C₁, C₀]; ring
    rw [h1, hw₂_line, heq₂, sub_self]
  have hE₂ : D * (z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2) + C₂ * (z₂ + z₁) + C₁ = 0 := by
    by_cases hz12 : z₂ = z₁
    · have hw12 : w₂ = w₁ := by dsimp [w₂, w₁]; rw [hz12]
      have hden1 : den_lam = 1 - 2 * a * z₁ * w₁ - 3 * b * w₁ ^ 2 := by
        dsimp [den_lam]; rw [hz12, hw12]; ring
      have hlam1 : lam * (1 - 2 * a * z₁ * w₁ - 3 * b * w₁ ^ 2) = 3 * z₁ ^ 2 + a * w₁ ^ 2 := by
        rw [← hden1, hlam_mul, hz12]; ring
      have hrew : D * (z₁ ^ 2 + z₁ * z₁ + z₁ ^ 2) + C₂ * (z₁ + z₁) + C₁ =
          3 * z₁ ^ 2 + a * (lam * z₁ + nu) ^ 2 -
            lam * (1 - 2 * a * z₁ * (lam * z₁ + nu) - 3 * b * (lam * z₁ + nu) ^ 2) := by
        dsimp [D, C₂, C₁]; ring
      rw [hz12, hrew, hw₁_line, hlam1, sub_self]
    · have hsub : (z₂ - z₁) * (D * (z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2) + C₂ * (z₂ + z₁) + C₁) = 0 := by
        linear_combination hP₂ - hE₁
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hz12)
  have hE₃ : D * (z₁ + z₂ + z_int) + C₂ = 0 := by
    have hF_def : F = z₁ + z₂ + C₂ / D := rfl
    have hCD : (C₂ / D) * D = C₂ := div_mul_cancel₀ C₂ hD_ne
    dsimp [z_int]
    rw [hF_def]
    linear_combination -hCD
  have hV₂ : D * (z₁ + z₂ + z_int) + C₂ = 0 := hE₃
  have hV₁ : D * (z₁ * z₂ + z₁ * z_int + z₂ * z_int) - C₁ = 0 := by
    linear_combination (z₁ + z₂) * hE₃ - hE₂
  have hV₀ : D * z₁ * z₂ * z_int + C₀ = 0 := by
    linear_combination z₁ * z₂ * hE₃ - z₁ * hE₂ + hE₁
  have hP_int : z_int ^ 3 + a * z_int * w_int ^ 2 + b * w_int ^ 3 - w_int = 0 := by
    have h1 : z_int ^ 3 + a * z_int * w_int ^ 2 + b * w_int ^ 3 - w_int =
        D * z_int ^ 3 + C₂ * z_int ^ 2 + C₁ * z_int + C₀ := by
      dsimp [w_int, D, C₂, C₁, C₀]; ring
    rw [h1]
    linear_combination z_int ^ 2 * hV₂ - z_int * hV₁ + hV₀
  let w₃ := lam * F - nu
  have hw₃_neg : w₃ = -w_int := by dsimp [w₃, w_int, z_int]; ring
  have hw₃_curve : F ^ 3 + a * F * w₃ ^ 2 + b * w₃ ^ 3 = w₃ := by
    have h1 : F = -z_int := by dsimp [z_int]; ring
    rw [h1, hw₃_neg]
    linear_combination -hP_int
  have hw₃_formal : w₃ = formalW a b F := formalW_unique a b F w₃ hadd_rw hw3_rw hw₃_curve
  let x₁ := z₁ / w₁
  let y₁ := -1 / w₁
  let x₂ := z₂ / w₂
  let y₂ := -1 / w₂
  have hpt₁ : ∃ hns₁, formalPt a b z₁ = Point.some x₁ y₁ hns₁ :=
    exists_formalPt_eq_some a b z₁ hz₁_rw hz₁0
  have hpt₂ : ∃ hns₂, formalPt a b z₂ = Point.some x₂ y₂ hns₂ :=
    exists_formalPt_eq_some a b z₂ hz₂_rw hz₂0
  obtain ⟨hns₁, hpt₁_eq⟩ := hpt₁
  obtain ⟨hns₂, hpt₂_eq⟩ := hpt₂
  rw [hpt₁_eq, hpt₂_eq]
  -- Subcase A: nu = 0 (opposite points)
  by_cases hnu0 : nu = 0
  · have hC₀0 : C₀ = 0 := by dsimp [C₀]; rw [hnu0]; ring
    have hprod0 : D * z₁ * z₂ * z_int = 0 := by linear_combination hV₀ - hC₀0
    have hz_int0 : z_int = 0 := by
      rcases mul_eq_zero.mp hprod0 with h12 | hz3
      · rcases mul_eq_zero.mp h12 with h1 | hz2
        · rcases mul_eq_zero.mp h1 with hD0 | hz1
          · exact False.elim (hD_ne hD0)
          · exact False.elim (hz₁0 hz1)
        · exact False.elim (hz₂0 hz2)
      · exact hz3
    have hF0 : F = 0 := by dsimp [z_int] at hz_int0; exact neg_eq_zero.mp hz_int0
    have hw₁_lam : w₁ = lam * z₁ := by linear_combination -hw₁_line + hnu0
    have hw₂_lam : w₂ = lam * z₂ := by linear_combination -hw₂_line + hnu0
    have hlam_ne : lam ≠ 0 := fun h0 ↦ hw₁_ne (by rw [hw₁_lam, h0, zero_mul])
    have hx_eq : x₁ = x₂ := by
      dsimp [x₁, x₂]
      rw [hw₁_lam, hw₂_lam]
      field_simp [hlam_ne, hz₁0, hz₂0]
    have hz_sum0 : z₁ + z₂ = 0 := by
      have hC₂0 : C₂ = 0 := by dsimp [C₂]; rw [hnu0]; ring
      have h1 : D * (z₁ + z₂) = 0 := by
        rw [hz_int0, add_zero] at hV₂
        linear_combination hV₂ - hC₂0
      exact (mul_eq_zero.mp h1).resolve_left hD_ne
    have hy_neg : y₁ = (shortWeierstrassCurve a b).toAffine.negY x₂ y₂ := by
      have hz2_eq : z₂ = -z₁ := eq_neg_of_add_eq_zero_right hz_sum0
      have hw2_eq : w₂ = -w₁ := by rw [hw₂_lam, hz2_eq, hw₁_lam]; ring
      unfold WeierstrassCurve.Affine.negY
      simp only [shortWeierstrassCurve, zero_mul]
      dsimp [y₁, y₂]
      rw [hw2_eq]
      field_simp [hw₁_ne]
      ring
    change Point.some x₁ y₁ hns₁ + Point.some x₂ y₂ hns₂ = formalPt a b F
    rw [Point.add_of_Y_eq hx_eq hy_neg, hF0, formalPt_zero]
  -- Subcase B: nu ≠ 0
  have hprod_w : D * w₁ * w₂ * w_int = nu ^ 3 := by
    have h1 : D * (lam * z₁ + nu) * (lam * z₂ + nu) * (lam * z_int + nu) - nu ^ 3 =
        lam ^ 3 * (D * z₁ * z₂ * z_int + C₀) +
          lam ^ 2 * nu * (D * (z₁ * z₂ + z₁ * z_int + z₂ * z_int) - C₁) +
          lam * nu ^ 2 * (D * (z₁ + z₂ + z_int) + C₂) := by
      dsimp [D, C₂, C₁, C₀]; ring
    have h2 : D * w₁ * w₂ * w_int - nu ^ 3 = 0 := by
      rw [← hw₁_line, ← hw₂_line]
      dsimp [w_int]
      rw [h1, hV₀, hV₁, hV₂]
      ring
    exact sub_eq_zero.mp h2
  have hw_int_ne : w_int ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod_w
    exact pow_ne_zero 3 hnu0 hprod_w.symm
  have hw₃_ne : w₃ ≠ 0 := by
    rw [hw₃_neg]; exact neg_ne_zero.mpr hw_int_ne
  have hF_ne : F ≠ 0 := by
    intro hF0
    have hwF0 : formalW a b F = 0 := by rw [hF0, formalW_zero]
    exact hw₃_ne (hw₃_formal.trans hwF0)
  let x₃ := F / w₃
  let y₃ := -1 / w₃
  have hpt₃ : ∃ hns₃, formalPt a b F = Point.some x₃ y₃ hns₃ := by
    obtain ⟨hnsF, hF_pt⟩ := exists_formalPt_eq_some a b F hadd_rw hF_ne
    have hx3_eq : F / formalW a b F = x₃ := by dsimp [x₃]; rw [← hw₃_formal]
    have hy3_eq : -1 / formalW a b F = y₃ := by dsimp [y₃]; rw [← hw₃_formal]
    have hns₃ : (shortWeierstrassCurve a b).toAffine.Nonsingular x₃ y₃ := by
      rwa [← hx3_eq, ← hy3_eq]
    refine ⟨hns₃, hF_pt.trans ?_⟩
    rw [Point.some.injEq]
    exact ⟨hx3_eq, hy3_eq⟩
  obtain ⟨hns₃, hpt₃_eq⟩ := hpt₃
  change Point.some x₁ y₁ hns₁ + Point.some x₂ y₂ hns₂ = formalPt a b F
  rw [hpt₃_eq]
  let m_sl := lam / nu
  let c_sl := -1 / nu
  have hy₁_line : y₁ = m_sl * x₁ + c_sl := by
    dsimp [y₁, x₁, m_sl, c_sl]
    have h1 := hw₁_line
    field_simp [hw₁_ne, hnu0]
    linear_combination -h1
  have hy₂_line : y₂ = m_sl * x₂ + c_sl := by
    dsimp [y₂, x₂, m_sl, c_sl]
    have h2 := hw₂_line
    field_simp [hw₂_ne, hnu0]
    linear_combination -h2
  have hx₃_eq_int : x₃ = z_int / w_int := by
    dsimp [x₃, z_int]
    rw [hw₃_neg]
    field_simp [hw_int_ne]
  have hy₃_line : y₃ = -(m_sl * x₃ + c_sl) := by
    rw [hx₃_eq_int]
    dsimp [y₃, m_sl, c_sl]
    rw [hw₃_neg]
    have h3 : lam * z_int + nu = w_int := rfl
    field_simp [hw_int_ne, hnu0]
    linear_combination -h3
  have hsum_zw : D * (z₁ * w₂ * w_int + w₁ * z₂ * w_int + w₁ * w₂ * z_int) = lam ^ 2 * nu := by
    have h1 :
        D * (z₁ * (lam * z₂ + nu) * (lam * z_int + nu) +
          (lam * z₁ + nu) * z₂ * (lam * z_int + nu) +
          (lam * z₁ + nu) * (lam * z₂ + nu) * z_int) - lam ^ 2 * nu =
        3 * lam ^ 2 * (D * z₁ * z₂ * z_int + C₀) +
          2 * lam * nu * (D * (z₁ * z₂ + z₁ * z_int + z₂ * z_int) - C₁) +
          nu ^ 2 * (D * (z₁ + z₂ + z_int) + C₂) := by
      dsimp [D, C₂, C₁, C₀]; ring
    have h2 : D * (z₁ * w₂ * w_int + w₁ * z₂ * w_int + w₁ * w₂ * z_int) - lam ^ 2 * nu = 0 := by
      rw [← hw₁_line, ← hw₂_line]
      dsimp [w_int]
      rw [h1, hV₀, hV₁, hV₂]
      ring
    exact sub_eq_zero.mp h2
  have hx₃_vieta : x₃ = m_sl ^ 2 - x₁ - x₂ := by
    rw [hx₃_eq_int]
    dsimp [x₁, x₂, m_sl]
    have hnu3_ne : nu ^ 3 ≠ 0 := pow_ne_zero 3 hnu0
    apply mul_right_cancel₀ (show D * w₁ * w₂ * w_int * nu ^ 2 ≠ 0 from
      mul_ne_zero (by rw [hprod_w]; exact hnu3_ne) (pow_ne_zero 2 hnu0))
    have hlhs :
        (z_int / w_int) * (D * w₁ * w₂ * w_int * nu ^ 2) =
          D * (w₁ * w₂ * z_int) * nu ^ 2 := by
      field_simp [hw_int_ne]
    have hrhs :
        ((lam / nu) ^ 2 - z₁ / w₁ - z₂ / w₂) * (D * w₁ * w₂ * w_int * nu ^ 2) =
          lam ^ 2 * (D * w₁ * w₂ * w_int) -
            D * (z₁ * w₂ * w_int + w₁ * z₂ * w_int) * nu ^ 2 := by
      field_simp [hnu0, hw₁_ne, hw₂_ne]; ring
    rw [hlhs, hrhs, hprod_w]
    linear_combination nu ^ 2 * hsum_zw
  have hy₃_vieta : y₃ = -m_sl * (x₃ - x₁) - y₁ := by
    rw [hy₃_line, hy₁_line]; ring
  have haddX_eq : (shortWeierstrassCurve a b).toAffine.addX x₁ x₂ m_sl = x₃ := by
    unfold WeierstrassCurve.Affine.addX
    simp only [shortWeierstrassCurve, zero_mul]
    linear_combination -hx₃_vieta
  have haddY_eq : (shortWeierstrassCurve a b).toAffine.addY x₁ x₂ y₁ m_sl = y₃ := by
    unfold WeierstrassCurve.Affine.addY WeierstrassCurve.Affine.negAddY
      WeierstrassCurve.Affine.negY WeierstrassCurve.Affine.addX
    simp only [shortWeierstrassCurve, zero_mul]
    linear_combination -hy₃_vieta + m_sl * hx₃_vieta
  by_cases hx12 : x₁ ≠ x₂
  · have hslope : (shortWeierstrassCurve a b).toAffine.slope x₁ x₂ y₁ y₂ = m_sl := by
      rw [WeierstrassCurve.Affine.slope_of_X_ne hx12, hy₁_line, hy₂_line]
      have hsub : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx12
      field_simp [hsub]; ring
    rw [Point.add_of_X_ne hx12, Point.some.injEq, hslope]
    exact ⟨haddX_eq, haddY_eq⟩
  · have hx12_eq : x₁ = x₂ := Classical.not_not.mp hx12
    have hy12 : y₁ = y₂ := by rw [hy₁_line, hy₂_line, hx12_eq]
    have hw12 : w₁ = w₂ := by
      dsimp [y₁, y₂] at hy12
      have h2 : (-1 / w₁) * (w₂ * w₁) = (-1 / w₂) * (w₂ * w₁) :=
        congrArg (fun t ↦ t * (w₂ * w₁)) hy12
      field_simp [hw₁_ne, hw₂_ne] at h2
      exact (neg_inj.mp h2).symm
    have hz12 : z₁ = z₂ := by
      have h1 : x₁ * w₁ = x₂ * w₂ := by rw [hx12_eq, hw12]
      dsimp [x₁, x₂] at h1
      field_simp [hw₁_ne, hw₂_ne] at h1
      exact h1
    have hy₁_ne : y₁ ≠ 0 := div_ne_zero (neg_ne_zero.mpr one_ne_zero) hw₁_ne
    have hy₁_ne_negY : y₁ ≠ (shortWeierstrassCurve a b).toAffine.negY x₁ y₁ := by
      unfold WeierstrassCurve.Affine.negY
      simp only [shortWeierstrassCurve, zero_mul]
      intro h
      have h2y : (2 : K) * y₁ = 0 := by linear_combination h
      exact (mul_eq_zero.mp h2y).elim two_ne_zero hy₁_ne
    have htan_rel : nu * (3 * z₁ ^ 2 + a * w₁ ^ 2) + 2 * w₁ * lam = 0 := by
      have hE₂_diag : 3 * D * z₁ ^ 2 + 2 * C₂ * z₁ + C₁ = 0 := by
        rw [← hz12] at hE₂
        linear_combination hE₂
      have h1 : nu * (3 * z₁ ^ 2 + a * (lam * z₁ + nu) ^ 2) + 2 * (lam * z₁ + nu) * lam =
          -3 * lam * (D * z₁ ^ 3 + C₂ * z₁ ^ 2 + C₁ * z₁ + C₀) +
            (lam * z₁ + nu) * (3 * D * z₁ ^ 2 + 2 * C₂ * z₁ + C₁) := by
        dsimp [D, C₂, C₁, C₀]; ring
      rw [← hw₁_line, h1, hE₁, hE₂_diag]; ring
    have hslope : (shortWeierstrassCurve a b).toAffine.slope x₁ x₁ y₁ y₁ = m_sl := by
      rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hy₁_ne_negY]
      unfold WeierstrassCurve.Affine.negY
      simp only [shortWeierstrassCurve, zero_mul]
      dsimp [x₁, y₁, m_sl]
      field_simp [hw₁_ne, hnu0, two_ne_zero]
      linear_combination (-1 / 2 : K) * htan_rel
    have hpt2_eq1 : Point.some x₂ y₂ hns₂ = Point.some x₁ y₁ hns₁ := by
      rw [Point.some.injEq]
      exact ⟨hx12_eq.symm, hy12.symm⟩
    rw [hpt2_eq1, Point.add_of_Y_ne (hy := hy₁_ne_negY), Point.some.injEq, hslope]
    have haddX1 : (shortWeierstrassCurve a b).toAffine.addX x₁ x₁ m_sl = x₃ := by
      rw [hx12_eq] at haddX_eq ⊢
      simpa [hx12_eq] using haddX_eq
    have haddY1 : (shortWeierstrassCurve a b).toAffine.addY x₁ x₁ y₁ m_sl = y₃ := by
      simpa [hx12_eq] using haddY_eq
    exact ⟨haddX1, haddY1⟩

/-- Product difference bound `‖x₁ y₁ - x₂ y₂‖ ≤ ‖x₁ - x₂‖ ‖y₁‖ + ‖x₂‖ ‖y₁ - y₂‖`. -/
theorem norm_mul_sub_mul_le {K : Type*} [NormedField K] (x₁ x₂ y₁ y₂ : K) :
    ‖x₁ * y₁ - x₂ * y₂‖ ≤ ‖x₁ - x₂‖ * ‖y₁‖ + ‖x₂‖ * ‖y₁ - y₂‖ := by
  have h : x₁ * y₁ - x₂ * y₂ = (x₁ - x₂) * y₁ + x₂ * (y₁ - y₂) := by ring
  calc ‖x₁ * y₁ - x₂ * y₂‖ = ‖(x₁ - x₂) * y₁ + x₂ * (y₁ - y₂)‖ := congrArg norm h
    _ ≤ ‖(x₁ - x₂) * y₁‖ + ‖x₂ * (y₁ - y₂)‖ := norm_add_le _ _
    _ = ‖x₁ - x₂‖ * ‖y₁‖ + ‖x₂‖ * ‖y₁ - y₂‖ := by rw [norm_mul, norm_mul]

/-- Quotient difference bound when both denominators satisfy `1 / 2 ≤ ‖v_i‖`:
`‖u₁ / v₁ - u₂ / v₂‖ ≤ 2 L_u + 4 M_u L_v`. -/
theorem norm_div_sub_div_le {K : Type*} [NormedField K] {u₁ u₂ v₁ v₂ : K}
    {M_u L_u L_v : ℝ} (hMu_nn : 0 ≤ M_u)
    (hv₁ : (1 / 2 : ℝ) ≤ ‖v₁‖) (hv₂ : (1 / 2 : ℝ) ≤ ‖v₂‖)
    (hu₁ : ‖u₁‖ ≤ M_u) (hdu : ‖u₁ - u₂‖ ≤ L_u) (hdv : ‖v₁ - v₂‖ ≤ L_v) :
    ‖u₁ / v₁ - u₂ / v₂‖ ≤ 2 * L_u + 4 * M_u * L_v := by
  have hv₁_pos : 0 < ‖v₁‖ := lt_of_lt_of_le (by norm_num) hv₁
  have hv₂_pos : 0 < ‖v₂‖ := lt_of_lt_of_le (by norm_num) hv₂
  have hv₁_ne : v₁ ≠ 0 := norm_ne_zero_iff.mp hv₁_pos.ne'
  have hv₂_ne : v₂ ≠ 0 := norm_ne_zero_iff.mp hv₂_pos.ne'
  have hEq : u₁ / v₁ - u₂ / v₂ = (u₁ - u₂) / v₂ + (u₁ * (v₂ - v₁)) / (v₁ * v₂) := by
    field_simp [hv₁_ne, hv₂_ne]; ring
  have h1 : ‖(u₁ - u₂) / v₂‖ ≤ 2 * L_u := by
    rw [norm_div, div_le_iff₀ hv₂_pos]
    have hLu_nn : 0 ≤ L_u := le_trans (norm_nonneg _) hdu
    have hm : 2 * L_u * (1 / 2 : ℝ) ≤ 2 * L_u * ‖v₂‖ :=
      mul_le_mul_of_nonneg_left hv₂ (by positivity)
    linarith
  have h2 : ‖(u₁ * (v₂ - v₁)) / (v₁ * v₂)‖ ≤ 4 * M_u * L_v := by
    rw [norm_div, norm_mul, norm_mul, norm_sub_rev,
      div_le_iff₀ (mul_pos hv₁_pos hv₂_pos)]
    have hLv_nn : 0 ≤ L_v := le_trans (norm_nonneg _) hdv
    have hv12 : (1 / 4 : ℝ) ≤ ‖v₁‖ * ‖v₂‖ := by
      calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
        _ ≤ ‖v₁‖ * ‖v₂‖ := mul_le_mul hv₁ hv₂ (by norm_num) hv₁_pos.le
    have hnum : ‖u₁‖ * ‖v₁ - v₂‖ ≤ M_u * L_v :=
      mul_le_mul hu₁ hdv (norm_nonneg _) hMu_nn
    have hden : (4 * M_u * L_v) * (1 / 4 : ℝ) ≤ (4 * M_u * L_v) * (‖v₁‖ * ‖v₂‖) :=
      mul_le_mul_of_nonneg_left hv12 (by positivity)
    linarith
  calc ‖u₁ / v₁ - u₂ / v₂‖
      = ‖(u₁ - u₂) / v₂ + (u₁ * (v₂ - v₁)) / (v₁ * v₂)‖ := congrArg norm hEq
    _ ≤ ‖(u₁ - u₂) / v₂‖ + ‖(u₁ * (v₂ - v₁)) / (v₁ * v₂)‖ := norm_add_le _ _
    _ ≤ 2 * L_u + 4 * M_u * L_v := by linarith

private theorem num_lam_sub_id {K : Type*} [CommRing K] (a z₁ z₂ z₁' z₂' w₁ w₁' : K) :
    (z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 + a * w₁ ^ 2) -
      (z₂' ^ 2 + z₁' * z₂' + z₁' ^ 2 + a * w₁' ^ 2) =
    (z₂ - z₂') * (z₂ + z₂' + z₁') + (z₁ - z₁') * (z₂ + z₁ + z₁') +
      a * (w₁ + w₁') * (w₁ - w₁') := by ring

private theorem den_lam_sub_id {K : Type*} [CommRing K] (a b z₂ z₂' w₁ w₂ w₁' w₂' : K) :
    (1 - a * z₂ * (w₂ + w₁) - b * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)) -
      (1 - a * z₂' * (w₂' + w₁') - b * (w₂' ^ 2 + w₂' * w₁' + w₁' ^ 2)) =
    -(a * ((z₂ - z₂') * (w₂ + w₁) + z₂' * ((w₂ - w₂') + (w₁ - w₁')))) -
      b * ((w₂ - w₂') * (w₂ + w₂' + w₁) + (w₁ - w₁') * (w₂' + w₁ + w₁')) := by ring

private theorem nu_sub_id {K : Type*} [CommRing K] (w₁ w₁' lam lam' z₁ z₁' : K) :
    (w₁ - lam * z₁) - (w₁' - lam' * z₁') = (w₁ - w₁') - (lam * z₁ - lam' * z₁') := by ring

private theorem q_sub_id {K : Type*} [CommRing K] (a b lam lam' : K) :
    (2 * a * lam + 3 * b * lam ^ 2) - (2 * a * lam' + 3 * b * lam' ^ 2) =
      (lam - lam') * (2 * a + 3 * b * (lam + lam')) := by ring

private theorem c2_mul_id {K : Type*} [CommRing K] (a b lam nu : K) :
    2 * a * lam * nu + 3 * b * lam ^ 2 * nu = nu * (2 * a * lam + 3 * b * lam ^ 2) := by ring

private theorem c2_sub_id {K : Type*} [CommRing K] (nu nu' q q' : K) :
    nu * q - nu' * q' = (nu - nu') * q' + nu * (q - q') := by ring

private theorem d_sub_id {K : Type*} [CommRing K] (a b lam lam' : K) :
    (1 + a * lam ^ 2 + b * lam ^ 3) - (1 + a * lam' ^ 2 + b * lam' ^ 3) =
      (lam - lam') * (a * (lam + lam') + b * (lam ^ 2 + lam * lam' + lam' ^ 2)) := by ring

private theorem norm_natCast_le_real (K : Type*) [NormedField K] :
    ∀ n : ℕ, ‖(n : K)‖ ≤ (n : ℝ)
  | 0 => by simp
  | n + 1 => by
      push_cast
      calc ‖(n : K) + 1‖ ≤ ‖(n : K)‖ + ‖(1 : K)‖ := norm_add_le _ _
        _ ≤ (n : ℝ) + 1 := by rw [norm_one]; linarith [norm_natCast_le_real K n]

/-- **Uniform Linear-in-`δ` Lipschitz Bound on the Formal-Group Nonlinear Error `formalAddErr`**:
For all `0 ≤ δ ≤ formalAddRadius a b` and `z₁, z₂, z₁', z₂' ∈ closedBall 0 δ`,
`‖formalAddErr a b z₁ z₂ - formalAddErr a b z₁' z₂'‖ ≤ 24 * formalScale a b * δ * (‖z₁ - z₁'‖ + ‖z₂ - z₂'‖)`. -/
theorem norm_formalAddErr_sub_le {K : Type*} [NormedField K] [CompleteSpace K] (a b : K)
    {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ : δ ≤ formalAddRadius a b)
    {z₁ z₂ z₁' z₂' : K}
    (hz₁ : ‖z₁‖ ≤ δ) (hz₂ : ‖z₂‖ ≤ δ) (hz₁' : ‖z₁'‖ ≤ δ) (hz₂' : ‖z₂'‖ ≤ δ) :
    ‖formalAddErr a b z₁ z₂ - formalAddErr a b z₁' z₂'‖ ≤
      24 * formalScale a b * δ * (‖z₁ - z₁'‖ + ‖z₂ - z₂'‖) := by
  have hM_pos := formalScale_pos a b
  have hM_nn := hM_pos.le
  have h1_le_M := one_le_formalScale a b
  have hδ_rw : δ ≤ formalWRadius a b := le_trans hδ (formalAddRadius_le_formalWRadius a b)
  have hδ_128 : δ ≤ 1 / 128 := le_trans hδ (formalAddRadius_le_inv_128 a b)
  have hMδ : formalScale a b * δ ≤ 1 / 128 := by
    calc formalScale a b * δ ≤ formalScale a b * formalAddRadius a b :=
          mul_le_mul_of_nonneg_left hδ hM_nn
      _ = 1 / 128 := formalScale_mul_formalAddRadius a b
  have hδ2_128 : δ ^ 2 ≤ (1 / 128) ^ 2 := by gcongr
  have hMδ2 : (formalScale a b * δ) * δ ≤ (1 / 128) * (1 / 128) :=
    mul_le_mul hMδ hδ_128 hδ_nn (by norm_num)
  have hd1_nn : 0 ≤ δ * ‖z₁ - z₁'‖ := mul_nonneg hδ_nn (norm_nonneg _)
  have hd2_nn : 0 ≤ δ * ‖z₂ - z₂'‖ := mul_nonneg hδ_nn (norm_nonneg _)
  have hd1_sq_nn : 0 ≤ δ ^ 2 * ‖z₁ - z₁'‖ := mul_nonneg (sq_nonneg δ) (norm_nonneg _)
  have hd2_sq_nn : 0 ≤ δ ^ 2 * ‖z₂ - z₂'‖ := mul_nonneg (sq_nonneg δ) (norm_nonneg _)
  have hden_ge := (formalAdd_bounds a b hδ_nn hδ hz₁ hz₂).1
  have hlam_le := (formalAdd_bounds a b hδ_nn hδ hz₁ hz₂).2.2.1
  have hnu_le := (formalAdd_bounds a b hδ_nn hδ hz₁ hz₂).2.2.2.1
  have hD_ge := (formalAdd_bounds a b hδ_nn hδ hz₁ hz₂).2.2.2.2.1
  have hden'_ge := (formalAdd_bounds a b hδ_nn hδ hz₁' hz₂').1
  have hlam'_le := (formalAdd_bounds a b hδ_nn hδ hz₁' hz₂').2.2.1
  have hnu'_le := (formalAdd_bounds a b hδ_nn hδ hz₁' hz₂').2.2.2.1
  have hD'_ge := (formalAdd_bounds a b hδ_nn hδ hz₁' hz₂').2.2.2.2.1
  set S := ‖z₁ - z₁'‖ + ‖z₂ - z₂'‖
  have hS_nn : 0 ≤ S := add_nonneg (norm_nonneg _) (norm_nonneg _)
  set w₁ := formalW a b z₁
  set w₂ := formalW a b z₂
  set w₁' := formalW a b z₁'
  set w₂' := formalW a b z₂'
  set lam := formalLam a b z₁ z₂
  set lam' := formalLam a b z₁' z₂'
  set nu := formalNu a b z₁ z₂
  set nu' := formalNu a b z₁' z₂'
  set err := formalAddErr a b z₁ z₂
  set err' := formalAddErr a b z₁' z₂'
  have hlam_def : lam = (z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 + a * w₁ ^ 2) /
      (1 - a * z₂ * (w₂ + w₁) - b * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)) := rfl
  have hlam'_def : lam' = (z₂' ^ 2 + z₁' * z₂' + z₁' ^ 2 + a * w₁' ^ 2) /
      (1 - a * z₂' * (w₂' + w₁') - b * (w₂' ^ 2 + w₂' * w₁' + w₁' ^ 2)) := rfl
  have hnu_def : nu = w₁ - lam * z₁ := rfl
  have hnu'_def : nu' = w₁' - lam' * z₁' := rfl
  have herr_def : err = (2 * a * lam * nu + 3 * b * lam ^ 2 * nu) /
      (1 + a * lam ^ 2 + b * lam ^ 3) := rfl
  have herr'_def : err' = (2 * a * lam' * nu' + 3 * b * lam' ^ 2 * nu') /
      (1 + a * lam' ^ 2 + b * lam' ^ 3) := rfl
  have hw₁_sq : ‖w₁‖ ≤ δ ^ 2 := by
    have h1 : ‖w₁‖ ≤ 2 * δ ^ 3 :=
      le_trans (norm_formalW_le_two_cube a b z₁ (le_trans hz₁ hδ_rw)) (by gcongr)
    calc ‖w₁‖ ≤ (2 * δ) * δ ^ 2 := by linarith [show 2 * δ ^ 3 = (2 * δ) * δ ^ 2 by ring]
      _ ≤ 1 * δ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)
      _ = δ ^ 2 := one_mul _
  have hw₂_sq : ‖w₂‖ ≤ δ ^ 2 := by
    have h1 : ‖w₂‖ ≤ 2 * δ ^ 3 :=
      le_trans (norm_formalW_le_two_cube a b z₂ (le_trans hz₂ hδ_rw)) (by gcongr)
    calc ‖w₂‖ ≤ (2 * δ) * δ ^ 2 := by linarith [show 2 * δ ^ 3 = (2 * δ) * δ ^ 2 by ring]
      _ ≤ 1 * δ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)
      _ = δ ^ 2 := one_mul _
  have hw₁'_sq : ‖w₁'‖ ≤ δ ^ 2 := by
    have h1 : ‖w₁'‖ ≤ 2 * δ ^ 3 :=
      le_trans (norm_formalW_le_two_cube a b z₁' (le_trans hz₁' hδ_rw)) (by gcongr)
    calc ‖w₁'‖ ≤ (2 * δ) * δ ^ 2 := by linarith [show 2 * δ ^ 3 = (2 * δ) * δ ^ 2 by ring]
      _ ≤ 1 * δ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)
      _ = δ ^ 2 := one_mul _
  have hw₂'_sq : ‖w₂'‖ ≤ δ ^ 2 := by
    have h1 : ‖w₂'‖ ≤ 2 * δ ^ 3 :=
      le_trans (norm_formalW_le_two_cube a b z₂' (le_trans hz₂' hδ_rw)) (by gcongr)
    calc ‖w₂'‖ ≤ (2 * δ) * δ ^ 2 := by linarith [show 2 * δ ^ 3 = (2 * δ) * δ ^ 2 by ring]
      _ ≤ 1 * δ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)
      _ = δ ^ 2 := one_mul _
  have hdw₁ : ‖w₁ - w₁'‖ ≤ δ * ‖z₁ - z₁'‖ := by
    have h1 := norm_formalW_sub_le a b hδ_nn hδ_rw hz₁ hz₁'
    have h2 : 8 * δ ^ 2 ≤ δ := by calc 8 * δ ^ 2 = (8 * δ) * δ := by ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_nn
      _ = δ := one_mul δ
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  have hdw₂ : ‖w₂ - w₂'‖ ≤ δ * ‖z₂ - z₂'‖ := by
    have h1 := norm_formalW_sub_le a b hδ_nn hδ_rw hz₂ hz₂'
    have h2 : 8 * δ ^ 2 ≤ δ := by calc 8 * δ ^ 2 = (8 * δ) * δ := by ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right (by linarith) hδ_nn
      _ = δ := one_mul δ
    exact le_trans h1 (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
  clear_value w₁ w₂ w₁' w₂' lam lam' nu nu' err err'
  -- Step 1: Difference of lam = num_lam / den_lam
  let num_lam := z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2 + a * w₁ ^ 2
  let num_lam' := z₂' ^ 2 + z₁' * z₂' + z₁' ^ 2 + a * w₁' ^ 2
  let den_lam := 1 - a * z₂ * (w₂ + w₁) - b * (w₂ ^ 2 + w₂ * w₁ + w₁ ^ 2)
  let den_lam' := 1 - a * z₂' * (w₂' + w₁') - b * (w₂' ^ 2 + w₂' * w₁' + w₁' ^ 2)
  have hnum_lam_le : ‖num_lam‖ ≤ 4 * δ ^ 2 := by
    have haw₁ : ‖a * w₁ ^ 2‖ ≤ δ ^ 2 := by
      have hw1_4 : ‖w₁‖ ^ 2 ≤ (δ ^ 2) ^ 2 := by gcongr
      have hδ2 : δ ^ 2 ≤ (1 / 128) ^ 2 := by gcongr
      have hprod : (formalScale a b * δ) * δ ≤ (1 / 128) * (1 / 128) :=
        mul_le_mul hMδ hδ_128 hδ_nn (by norm_num)
      calc ‖a * w₁ ^ 2‖ = ‖a‖ * ‖w₁‖ ^ 2 := by rw [norm_mul, norm_pow]
        _ ≤ formalScale a b * (δ ^ 2) ^ 2 :=
            mul_le_mul (norm_a_le_formalScale a b) hw1_4 (by positivity) hM_nn
        _ = ((formalScale a b * δ) * δ) * δ ^ 2 := by ring
        _ ≤ 1 * δ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)
        _ = δ ^ 2 := one_mul _
    calc ‖num_lam‖ ≤ ‖z₂ ^ 2 + z₁ * z₂ + z₁ ^ 2‖ + ‖a * w₁ ^ 2‖ := norm_add_le _ _
      _ ≤ (‖z₂ ^ 2 + z₁ * z₂‖ + ‖z₁ ^ 2‖) + δ ^ 2 := by gcongr; exact norm_add_le _ _
      _ ≤ (‖z₂ ^ 2‖ + ‖z₁ * z₂‖ + ‖z₁ ^ 2‖) + δ ^ 2 := by gcongr; exact norm_add_le _ _
      _ = ‖z₂‖ ^ 2 + ‖z₁‖ * ‖z₂‖ + ‖z₁‖ ^ 2 + δ ^ 2 := by rw [norm_pow, norm_mul, norm_pow]
      _ ≤ δ ^ 2 + δ * δ + δ ^ 2 + δ ^ 2 := by gcongr
      _ = 4 * δ ^ 2 := by ring
  have hd_num_lam : ‖num_lam - num_lam'‖ ≤ 4 * δ * S := by
    have hEq : num_lam - num_lam' =
        (z₂ - z₂') * (z₂ + z₂' + z₁') + (z₁ - z₁') * (z₂ + z₁ + z₁') +
          a * (w₁ + w₁') * (w₁ - w₁') :=
      num_lam_sub_id a z₁ z₂ z₁' z₂' w₁ w₁'
    have ht1 : ‖(z₂ - z₂') * (z₂ + z₂' + z₁')‖ ≤ 3 * δ * ‖z₂ - z₂'‖ := by
      rw [norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖z₂ + z₂' + z₁'‖ ≤ ‖z₂ + z₂'‖ + ‖z₁'‖ := norm_add_le _ _
        _ ≤ ‖z₂‖ + ‖z₂'‖ + ‖z₁'‖ := by gcongr; exact norm_add_le _ _
        _ ≤ 3 * δ := by linarith
    have ht2 : ‖(z₁ - z₁') * (z₂ + z₁ + z₁')‖ ≤ 3 * δ * ‖z₁ - z₁'‖ := by
      rw [norm_mul, mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      calc ‖z₂ + z₁ + z₁'‖ ≤ ‖z₂ + z₁‖ + ‖z₁'‖ := norm_add_le _ _
        _ ≤ ‖z₂‖ + ‖z₁‖ + ‖z₁'‖ := by gcongr; exact norm_add_le _ _
        _ ≤ 3 * δ := by linarith
    have ht3 : ‖a * (w₁ + w₁') * (w₁ - w₁')‖ ≤ δ * ‖z₁ - z₁'‖ := by
      have hww : ‖w₁ + w₁'‖ ≤ 2 * δ ^ 2 := by linarith [norm_add_le w₁ w₁']
      have hm1 : ‖a‖ * ‖w₁ + w₁'‖ ≤ formalScale a b * (2 * δ ^ 2) :=
        mul_le_mul (norm_a_le_formalScale a b) hww (norm_nonneg _) hM_nn
      calc ‖a * (w₁ + w₁') * (w₁ - w₁')‖
          = (‖a‖ * ‖w₁ + w₁'‖) * ‖w₁ - w₁'‖ := by rw [norm_mul, norm_mul]
        _ ≤ (formalScale a b * (2 * δ ^ 2)) * (δ * ‖z₁ - z₁'‖) :=
            mul_le_mul hm1 hdw₁ (norm_nonneg _) (by positivity)
        _ = (2 * (formalScale a b * δ) * δ) * (δ * ‖z₁ - z₁'‖) := by ring
        _ ≤ 1 * (δ * ‖z₁ - z₁'‖) :=
            mul_le_mul_of_nonneg_right (by linarith [hMδ2]) (by positivity)
        _ = δ * ‖z₁ - z₁'‖ := one_mul _
    rw [hEq]
    calc ‖(z₂ - z₂') * (z₂ + z₂' + z₁') + (z₁ - z₁') * (z₂ + z₁ + z₁') +
            a * (w₁ + w₁') * (w₁ - w₁')‖
        ≤ ‖(z₂ - z₂') * (z₂ + z₂' + z₁') + (z₁ - z₁') * (z₂ + z₁ + z₁')‖ +
            ‖a * (w₁ + w₁') * (w₁ - w₁')‖ := norm_add_le _ _
      _ ≤ ‖(z₂ - z₂') * (z₂ + z₂' + z₁')‖ + ‖(z₁ - z₁') * (z₂ + z₁ + z₁')‖ +
            ‖a * (w₁ + w₁') * (w₁ - w₁')‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 4 * δ * S := by dsimp [S]; linarith [ht1, ht2, ht3, hd1_nn, hd2_nn]
  have hd_den_lam : ‖den_lam - den_lam'‖ ≤ δ * S := by
    have hEq : den_lam - den_lam' =
        -(a * ((z₂ - z₂') * (w₂ + w₁) + z₂' * ((w₂ - w₂') + (w₁ - w₁')))) -
          b * ((w₂ - w₂') * (w₂ + w₂' + w₁) + (w₁ - w₁') * (w₂' + w₁ + w₁')) :=
      den_lam_sub_id a b z₂ z₂' w₁ w₂ w₁' w₂'
    have hpartA : ‖a * ((z₂ - z₂') * (w₂ + w₁) + z₂' * ((w₂ - w₂') + (w₁ - w₁')))‖ ≤
        (1 / 2) * δ * S := by
      have hinner :
          ‖(z₂ - z₂') * (w₂ + w₁) + z₂' * ((w₂ - w₂') + (w₁ - w₁'))‖ ≤ 3 * δ ^ 2 * S := by
        have hi1 : ‖(z₂ - z₂') * (w₂ + w₁)‖ ≤ 2 * δ ^ 2 * ‖z₂ - z₂'‖ := by
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (by linarith [norm_add_le w₂ w₁]) (norm_nonneg _)
        have hi2 : ‖z₂' * ((w₂ - w₂') + (w₁ - w₁'))‖ ≤ δ * (δ * S) := by
          rw [norm_mul]
          refine mul_le_mul hz₂' ?_ (norm_nonneg _) hδ_nn
          calc ‖(w₂ - w₂') + (w₁ - w₁')‖ ≤ ‖w₂ - w₂'‖ + ‖w₁ - w₁'‖ := norm_add_le _ _
            _ ≤ δ * S := by dsimp [S]; linarith
        calc ‖(z₂ - z₂') * (w₂ + w₁) + z₂' * ((w₂ - w₂') + (w₁ - w₁'))‖
            ≤ ‖(z₂ - z₂') * (w₂ + w₁)‖ + ‖z₂' * ((w₂ - w₂') + (w₁ - w₁'))‖ := norm_add_le _ _
          _ ≤ 2 * δ ^ 2 * ‖z₂ - z₂'‖ + δ * (δ * S) := by linarith
          _ ≤ 3 * δ ^ 2 * S := by
              dsimp [S]
              linarith [hd1_sq_nn, hd2_sq_nn]
      calc ‖a * ((z₂ - z₂') * (w₂ + w₁) + z₂' * ((w₂ - w₂') + (w₁ - w₁')))‖
          = ‖a‖ * ‖(z₂ - z₂') * (w₂ + w₁) + z₂' * ((w₂ - w₂') + (w₁ - w₁'))‖ := norm_mul _ _
        _ ≤ formalScale a b * (3 * δ ^ 2 * S) :=
            mul_le_mul (norm_a_le_formalScale a b) hinner (norm_nonneg _) hM_nn
        _ = (3 * (formalScale a b * δ)) * (δ * S) := by ring
        _ ≤ (1 / 2) * (δ * S) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (1 / 2) * δ * S := by ring
    have hpartB :
        ‖b * ((w₂ - w₂') * (w₂ + w₂' + w₁) + (w₁ - w₁') * (w₂' + w₁ + w₁'))‖ ≤
          (1 / 2) * δ * S := by
      have h3w1 : ‖w₂ + w₂' + w₁‖ ≤ 3 * δ ^ 2 := by
        calc ‖w₂ + w₂' + w₁‖ ≤ ‖w₂ + w₂'‖ + ‖w₁‖ := norm_add_le _ _
          _ ≤ ‖w₂‖ + ‖w₂'‖ + ‖w₁‖ := by gcongr; exact norm_add_le _ _
          _ ≤ 3 * δ ^ 2 := by linarith
      have h3w2 : ‖w₂' + w₁ + w₁'‖ ≤ 3 * δ ^ 2 := by
        calc ‖w₂' + w₁ + w₁'‖ ≤ ‖w₂' + w₁‖ + ‖w₁'‖ := norm_add_le _ _
          _ ≤ ‖w₂'‖ + ‖w₁‖ + ‖w₁'‖ := by gcongr; exact norm_add_le _ _
          _ ≤ 3 * δ ^ 2 := by linarith
      have hinner :
          ‖(w₂ - w₂') * (w₂ + w₂' + w₁) + (w₁ - w₁') * (w₂' + w₁ + w₁')‖ ≤ 3 * δ ^ 3 * S := by
        have hb1 : ‖(w₂ - w₂') * (w₂ + w₂' + w₁)‖ ≤ (δ * ‖z₂ - z₂'‖) * (3 * δ ^ 2) := by
          rw [norm_mul]
          exact mul_le_mul hdw₂ h3w1 (norm_nonneg _) (by positivity)
        have hb2 : ‖(w₁ - w₁') * (w₂' + w₁ + w₁')‖ ≤ (δ * ‖z₁ - z₁'‖) * (3 * δ ^ 2) := by
          rw [norm_mul]
          exact mul_le_mul hdw₁ h3w2 (norm_nonneg _) (by positivity)
        calc ‖(w₂ - w₂') * (w₂ + w₂' + w₁) + (w₁ - w₁') * (w₂' + w₁ + w₁')‖
            ≤ ‖(w₂ - w₂') * (w₂ + w₂' + w₁)‖ + ‖(w₁ - w₁') * (w₂' + w₁ + w₁')‖ :=
              norm_add_le _ _
          _ ≤ 3 * δ ^ 3 * S := by dsimp [S]; linarith
      calc ‖b * ((w₂ - w₂') * (w₂ + w₂' + w₁) + (w₁ - w₁') * (w₂' + w₁ + w₁'))‖
          = ‖b‖ * ‖(w₂ - w₂') * (w₂ + w₂' + w₁) + (w₁ - w₁') * (w₂' + w₁ + w₁')‖ :=
            norm_mul _ _
        _ ≤ formalScale a b * (3 * δ ^ 3 * S) :=
            mul_le_mul (norm_b_le_formalScale a b) hinner (norm_nonneg _) hM_nn
        _ = (3 * (formalScale a b * δ) * δ) * (δ * S) := by ring
        _ ≤ (1 / 2) * (δ * S) :=
            mul_le_mul_of_nonneg_right (by linarith [hMδ2]) (by positivity)
        _ = (1 / 2) * δ * S := by ring
    rw [hEq]
    calc ‖-(a * ((z₂ - z₂') * (w₂ + w₁) + z₂' * ((w₂ - w₂') + (w₁ - w₁')))) -
            b * ((w₂ - w₂') * (w₂ + w₂' + w₁) + (w₁ - w₁') * (w₂' + w₁ + w₁'))‖
        ≤ ‖-(a * ((z₂ - z₂') * (w₂ + w₁) + z₂' * ((w₂ - w₂') + (w₁ - w₁'))))‖ +
            ‖b * ((w₂ - w₂') * (w₂ + w₂' + w₁) + (w₁ - w₁') * (w₂' + w₁ + w₁'))‖ :=
          norm_sub_le _ _
      _ = ‖a * ((z₂ - z₂') * (w₂ + w₁) + z₂' * ((w₂ - w₂') + (w₁ - w₁')))‖ +
            ‖b * ((w₂ - w₂') * (w₂ + w₂' + w₁) + (w₁ - w₁') * (w₂' + w₁ + w₁'))‖ := by
          rw [norm_neg]
      _ ≤ δ * S := by linarith
  have hd_lam : ‖lam - lam'‖ ≤ 10 * δ * S := by
    have hdiv := norm_div_sub_div_le (by positivity) hden_ge hden'_ge hnum_lam_le
      hd_num_lam hd_den_lam
    rw [← hlam_def, ← hlam'_def] at hdiv
    have hδ2 : δ ^ 2 ≤ (1 / 128) ^ 2 := by gcongr
    calc ‖lam - lam'‖ ≤ 2 * (4 * δ * S) + 4 * (4 * δ ^ 2) * (δ * S) := hdiv
      _ = (8 + 16 * δ ^ 2) * (δ * S) := by ring
      _ ≤ 10 * (δ * S) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 10 * δ * S := by ring
  -- Step 2: Difference of nu = w₁ - lam * z₁
  have hd_nu : ‖nu - nu'‖ ≤ 12 * δ * S := by
    have hEq : nu - nu' = (w₁ - w₁') - (lam * z₁ - lam' * z₁') := by
      rw [hnu_def, hnu'_def]; exact nu_sub_id w₁ w₁' lam lam' z₁ z₁'
    have hprod := norm_mul_sub_mul_le lam lam' z₁ z₁'
    have hm1 : ‖lam - lam'‖ * ‖z₁‖ ≤ (10 * δ * S) * δ :=
      mul_le_mul hd_lam hz₁ (norm_nonneg _) (by positivity)
    have hm2 : ‖lam'‖ * ‖z₁ - z₁'‖ ≤ (8 * δ ^ 2) * S :=
      mul_le_mul hlam'_le (by dsimp [S]; linarith [norm_nonneg (z₂ - z₂')])
        (norm_nonneg _) (by positivity)
    have hw_S : ‖w₁ - w₁'‖ ≤ δ * S :=
      le_trans hdw₁ (mul_le_mul_of_nonneg_left
        (by dsimp [S]; linarith [norm_nonneg (z₂ - z₂')]) hδ_nn)
    calc ‖nu - nu'‖ ≤ ‖w₁ - w₁'‖ + ‖lam * z₁ - lam' * z₁'‖ := by
          rw [hEq]; exact norm_sub_le _ _
      _ ≤ δ * S + ((10 * δ * S) * δ + (8 * δ ^ 2) * S) := by linarith
      _ = (1 + 18 * δ) * (δ * S) := by ring
      _ ≤ 12 * (δ * S) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 12 * δ * S := by ring
  -- Step 3: Difference of C₂ = nu * Q and D
  let Q := 2 * a * lam + 3 * b * lam ^ 2
  let Q' := 2 * a * lam' + 3 * b * lam' ^ 2
  have h2norm : ‖(2 : K)‖ ≤ 2 := by
    simpa [one_add_one_eq_two] using norm_add_le (1 : K) 1
  have h3norm : ‖(3 : K)‖ ≤ 3 := by
    have h3eq : (3 : K) = (2 : K) + 1 := by norm_num
    calc ‖(3 : K)‖ = ‖(2 : K) + 1‖ := congrArg norm h3eq
      _ ≤ ‖(2 : K)‖ + ‖(1 : K)‖ := norm_add_le _ _
      _ ≤ 3 := by rw [norm_one]; linarith
  have hQ'_le : ‖Q'‖ ≤ 20 * formalScale a b * δ ^ 2 := by
    have hq1 : ‖2 * a * lam'‖ ≤ 16 * formalScale a b * δ ^ 2 := by
      have hm : ‖(2 : K)‖ * ‖a‖ ≤ 2 * formalScale a b :=
        mul_le_mul h2norm (norm_a_le_formalScale a b) (norm_nonneg _) (by norm_num)
      calc ‖2 * a * lam'‖ = (‖(2 : K)‖ * ‖a‖) * ‖lam'‖ := by rw [norm_mul, norm_mul]
        _ ≤ (2 * formalScale a b) * (8 * δ ^ 2) :=
            mul_le_mul hm hlam'_le (norm_nonneg _) (by positivity)
        _ = 16 * formalScale a b * δ ^ 2 := by ring
    have hq2 : ‖3 * b * lam' ^ 2‖ ≤ 4 * formalScale a b * δ ^ 2 := by
      have hm : ‖(3 : K)‖ * ‖b‖ ≤ 3 * formalScale a b :=
        mul_le_mul h3norm (norm_b_le_formalScale a b) (norm_nonneg _) (by norm_num)
      have hlam'2 : ‖lam'‖ ^ 2 ≤ (8 * δ ^ 2) ^ 2 := by gcongr
      have hδ2 : δ ^ 2 ≤ (1 / 128) ^ 2 := by gcongr
      calc ‖3 * b * lam' ^ 2‖ = (‖(3 : K)‖ * ‖b‖) * ‖lam'‖ ^ 2 := by
            rw [norm_mul, norm_mul, norm_pow]
        _ ≤ (3 * formalScale a b) * (8 * δ ^ 2) ^ 2 :=
            mul_le_mul hm hlam'2 (by positivity) (by positivity)
        _ = (192 * δ ^ 2) * (formalScale a b * δ ^ 2) := by ring
        _ ≤ 4 * (formalScale a b * δ ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = 4 * formalScale a b * δ ^ 2 := by ring
    calc ‖Q'‖ ≤ ‖2 * a * lam'‖ + ‖3 * b * lam' ^ 2‖ := norm_add_le _ _
      _ ≤ 20 * formalScale a b * δ ^ 2 := by linarith
  have hd_Q : ‖Q - Q'‖ ≤ 30 * formalScale a b * δ * S := by
    have hEq : Q - Q' = (lam - lam') * (2 * a + 3 * b * (lam + lam')) :=
      q_sub_id a b lam lam'
    have hfac : ‖2 * a + 3 * b * (lam + lam')‖ ≤ 3 * formalScale a b := by
      have hf1 : ‖2 * a‖ ≤ 2 * formalScale a b := by
        rw [norm_mul]
        exact mul_le_mul h2norm (norm_a_le_formalScale a b) (norm_nonneg _) (by norm_num)
      have hf2 : ‖3 * b * (lam + lam')‖ ≤ formalScale a b := by
        have hm : ‖(3 : K)‖ * ‖b‖ ≤ 3 * formalScale a b :=
          mul_le_mul h3norm (norm_b_le_formalScale a b) (norm_nonneg _) (by norm_num)
        have hsum_lam : ‖lam + lam'‖ ≤ 16 * δ ^ 2 := by linarith [norm_add_le lam lam']
        have hδ2 : δ ^ 2 ≤ (1 / 128) ^ 2 := by gcongr
        calc ‖3 * b * (lam + lam')‖ = (‖(3 : K)‖ * ‖b‖) * ‖lam + lam'‖ := by
              rw [norm_mul, norm_mul]
          _ ≤ (3 * formalScale a b) * (16 * δ ^ 2) :=
              mul_le_mul hm hsum_lam (norm_nonneg _) (by positivity)
          _ = (48 * δ ^ 2) * formalScale a b := by ring
          _ ≤ 1 * formalScale a b := mul_le_mul_of_nonneg_right (by linarith) hM_nn
          _ = formalScale a b := one_mul _
      calc ‖2 * a + 3 * b * (lam + lam')‖ ≤ ‖2 * a‖ + ‖3 * b * (lam + lam')‖ := norm_add_le _ _
        _ ≤ 3 * formalScale a b := by linarith
    rw [hEq, norm_mul]
    calc ‖lam - lam'‖ * ‖2 * a + 3 * b * (lam + lam')‖
        ≤ (10 * δ * S) * (3 * formalScale a b) :=
          mul_le_mul hd_lam hfac (norm_nonneg _) (by positivity)
      _ = 30 * formalScale a b * δ * S := by ring
  let C₂ := 2 * a * lam * nu + 3 * b * lam ^ 2 * nu
  let C₂' := 2 * a * lam' * nu' + 3 * b * lam' ^ 2 * nu'
  have hd_C₂ : ‖C₂ - C₂'‖ ≤ 8 * formalScale a b * δ * S := by
    have hEq : C₂ - C₂' = nu * Q - nu' * Q' := by
      dsimp [C₂, C₂', Q]
      rw [c2_mul_id a b lam nu, c2_mul_id a b lam' nu']
    have hC_eq : nu * Q - nu' * Q' = (nu - nu') * Q' + nu * (Q - Q') :=
      c2_sub_id nu nu' Q Q'
    have hm1 : ‖nu - nu'‖ * ‖Q'‖ ≤ (12 * δ * S) * (20 * formalScale a b * δ ^ 2) :=
      mul_le_mul hd_nu hQ'_le (norm_nonneg _) (by positivity)
    have hm2 : ‖nu‖ * ‖Q - Q'‖ ≤ (10 * δ ^ 3) * (30 * formalScale a b * δ * S) :=
      mul_le_mul hnu_le hd_Q (norm_nonneg _) (by positivity)
    have hδ2 : δ ^ 2 ≤ (1 / 128) ^ 2 := by gcongr
    have hδ3 : δ ^ 3 ≤ (1 / 128) ^ 3 := by gcongr
    rw [hEq, hC_eq]
    calc ‖(nu - nu') * Q' + nu * (Q - Q')‖
        ≤ ‖(nu - nu') * Q'‖ + ‖nu * (Q - Q')‖ := norm_add_le _ _
      _ = ‖nu - nu'‖ * ‖Q'‖ + ‖nu‖ * ‖Q - Q'‖ := by rw [norm_mul, norm_mul]
      _ ≤ (12 * δ * S) * (20 * formalScale a b * δ ^ 2) +
            (10 * δ ^ 3) * (30 * formalScale a b * δ * S) := by linarith
      _ = (240 * δ ^ 2 + 300 * δ ^ 3) * (formalScale a b * δ * S) := by ring
      _ ≤ 8 * (formalScale a b * δ * S) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 8 * formalScale a b * δ * S := by ring
  have hC₂_le : ‖C₂‖ ≤ δ ^ 2 := by
    have hQ_le : ‖Q‖ ≤ 20 * formalScale a b * δ ^ 2 := by
      have hq1 : ‖2 * a * lam‖ ≤ 16 * formalScale a b * δ ^ 2 := by
        have hm : ‖(2 : K)‖ * ‖a‖ ≤ 2 * formalScale a b :=
          mul_le_mul h2norm (norm_a_le_formalScale a b) (norm_nonneg _) (by norm_num)
        calc ‖2 * a * lam‖ = (‖(2 : K)‖ * ‖a‖) * ‖lam‖ := by rw [norm_mul, norm_mul]
          _ ≤ (2 * formalScale a b) * (8 * δ ^ 2) :=
              mul_le_mul hm hlam_le (norm_nonneg _) (by positivity)
          _ = 16 * formalScale a b * δ ^ 2 := by ring
      have hq2 : ‖3 * b * lam ^ 2‖ ≤ 4 * formalScale a b * δ ^ 2 := by
        have hm : ‖(3 : K)‖ * ‖b‖ ≤ 3 * formalScale a b :=
          mul_le_mul h3norm (norm_b_le_formalScale a b) (norm_nonneg _) (by norm_num)
        have hlam2 : ‖lam‖ ^ 2 ≤ (8 * δ ^ 2) ^ 2 := by gcongr
        have hδ2 : δ ^ 2 ≤ (1 / 128) ^ 2 := by gcongr
        calc ‖3 * b * lam ^ 2‖ = (‖(3 : K)‖ * ‖b‖) * ‖lam‖ ^ 2 := by
              rw [norm_mul, norm_mul, norm_pow]
          _ ≤ (3 * formalScale a b) * (8 * δ ^ 2) ^ 2 :=
              mul_le_mul hm hlam2 (by positivity) (by positivity)
          _ = (192 * δ ^ 2) * (formalScale a b * δ ^ 2) := by ring
          _ ≤ 4 * (formalScale a b * δ ^ 2) :=
              mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = 4 * formalScale a b * δ ^ 2 := by ring
      calc ‖Q‖ ≤ ‖2 * a * lam‖ + ‖3 * b * lam ^ 2‖ := norm_add_le _ _
        _ ≤ 20 * formalScale a b * δ ^ 2 := by linarith
    have hEq : C₂ = nu * Q := c2_mul_id a b lam nu
    have hδ2 : δ ^ 2 ≤ (1 / 128) ^ 2 := by gcongr
    have hprod : (formalScale a b * δ) * δ ^ 2 ≤ (1 / 128) * (1 / 128) ^ 2 :=
      mul_le_mul hMδ hδ2 (sq_nonneg δ) (by norm_num)
    rw [hEq, norm_mul]
    calc ‖nu‖ * ‖Q‖ ≤ (10 * δ ^ 3) * (20 * formalScale a b * δ ^ 2) :=
          mul_le_mul hnu_le hQ_le (norm_nonneg _) (by positivity)
      _ = (200 * ((formalScale a b * δ) * δ ^ 2)) * δ ^ 2 := by ring
      _ ≤ 1 * δ ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg δ)
      _ = δ ^ 2 := one_mul _
  let D := 1 + a * lam ^ 2 + b * lam ^ 3
  let D' := 1 + a * lam' ^ 2 + b * lam' ^ 3
  have hd_D : ‖D - D'‖ ≤ 2 * formalScale a b * δ * S := by
    have hEq : D - D' =
        (lam - lam') * (a * (lam + lam') + b * (lam ^ 2 + lam * lam' + lam' ^ 2)) :=
      d_sub_id a b lam lam'
    have hfac : ‖a * (lam + lam') + b * (lam ^ 2 + lam * lam' + lam' ^ 2)‖ ≤
        (1 / 5) * formalScale a b := by
      have hδ2 : δ ^ 2 ≤ (1 / 128) ^ 2 := by gcongr
      have hδ4 : δ ^ 4 ≤ (1 / 128) ^ 4 := by gcongr
      have hf1 : ‖a * (lam + lam')‖ ≤ (1 / 10) * formalScale a b := by
        have hsum : ‖lam + lam'‖ ≤ 16 * δ ^ 2 := by linarith [norm_add_le lam lam']
        calc ‖a * (lam + lam')‖ = ‖a‖ * ‖lam + lam'‖ := norm_mul _ _
          _ ≤ formalScale a b * (16 * δ ^ 2) :=
              mul_le_mul (norm_a_le_formalScale a b) hsum (norm_nonneg _) hM_nn
          _ = (16 * δ ^ 2) * formalScale a b := by ring
          _ ≤ (1 / 10) * formalScale a b := mul_le_mul_of_nonneg_right (by linarith) hM_nn
      have hf2 : ‖b * (lam ^ 2 + lam * lam' + lam' ^ 2)‖ ≤ (1 / 10) * formalScale a b := by
        have hsq : ‖lam ^ 2 + lam * lam' + lam' ^ 2‖ ≤ 192 * δ ^ 4 := by
          calc ‖lam ^ 2 + lam * lam' + lam' ^ 2‖
              ≤ ‖lam ^ 2 + lam * lam'‖ + ‖lam' ^ 2‖ := norm_add_le _ _
            _ ≤ ‖lam ^ 2‖ + ‖lam * lam'‖ + ‖lam' ^ 2‖ := by gcongr; exact norm_add_le _ _
            _ = ‖lam‖ ^ 2 + ‖lam‖ * ‖lam'‖ + ‖lam'‖ ^ 2 := by
                rw [norm_pow, norm_mul, norm_pow]
            _ ≤ (8 * δ ^ 2) ^ 2 + (8 * δ ^ 2) * (8 * δ ^ 2) + (8 * δ ^ 2) ^ 2 := by gcongr
            _ = 192 * δ ^ 4 := by ring
        calc ‖b * (lam ^ 2 + lam * lam' + lam' ^ 2)‖
            = ‖b‖ * ‖lam ^ 2 + lam * lam' + lam' ^ 2‖ := norm_mul _ _
          _ ≤ formalScale a b * (192 * δ ^ 4) :=
              mul_le_mul (norm_b_le_formalScale a b) hsq (norm_nonneg _) hM_nn
          _ = (192 * δ ^ 4) * formalScale a b := by ring
          _ ≤ (1 / 10) * formalScale a b := mul_le_mul_of_nonneg_right (by linarith) hM_nn
      calc ‖a * (lam + lam') + b * (lam ^ 2 + lam * lam' + lam' ^ 2)‖
          ≤ ‖a * (lam + lam')‖ + ‖b * (lam ^ 2 + lam * lam' + lam' ^ 2)‖ := norm_add_le _ _
        _ ≤ (1 / 5) * formalScale a b := by linarith
    rw [hEq, norm_mul]
    calc ‖lam - lam'‖ * ‖a * (lam + lam') + b * (lam ^ 2 + lam * lam' + lam' ^ 2)‖
        ≤ (10 * δ * S) * ((1 / 5) * formalScale a b) :=
          mul_le_mul hd_lam hfac (norm_nonneg _) (by positivity)
      _ = 2 * formalScale a b * δ * S := by ring
  have hdiv := norm_div_sub_div_le (sq_nonneg δ) hD_ge hD'_ge hC₂_le hd_C₂ hd_D
  rw [← herr_def, ← herr'_def] at hdiv
  have hδ2 : δ ^ 2 ≤ (1 / 128) ^ 2 := by gcongr
  calc ‖err - err'‖
      ≤ 2 * (8 * formalScale a b * δ * S) +
          4 * δ ^ 2 * (2 * formalScale a b * δ * S) := hdiv
    _ = (16 + 8 * δ ^ 2) * (formalScale a b * δ * S) := by ring
    _ ≤ 24 * (formalScale a b * δ * S) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 24 * formalScale a b * δ * S := by ring

/-- Formal-group `[k]`-multiplication series `formalNsmul a b k z` near `0`. -/
def formalNsmul {K : Type*} [NormedField K] [CompleteSpace K] (a b : K) : ℕ → K → K
  | 0, _ => 0
  | k + 1, z => formalAdd a b z (formalNsmul a b k z)

/-- Nonlinear remainder `formalNsmulRem a b k z = formalNsmul a b k z - (k : K) * z`. -/
def formalNsmulRem {K : Type*} [NormedField K] [CompleteSpace K] (a b : K) (k : ℕ) (z : K) : K :=
  formalNsmul a b k z - (k : K) * z

theorem formalNsmul_zero_right {K : Type*} [NormedField K] [CompleteSpace K] (a b : K) :
    ∀ k : ℕ, formalNsmul a b k 0 = 0
  | 0 => rfl
  | k + 1 => by
      simp only [formalNsmul]
      rw [formalNsmul_zero_right a b k]
      unfold formalAdd formalAddErr formalNu
      rw [formalW_zero, mul_zero, sub_self]
      simp

theorem formalNsmulRem_zero_right {K : Type*} [NormedField K] [CompleteSpace K]
    (a b : K) (k : ℕ) :
    formalNsmulRem a b k 0 = 0 := by
  unfold formalNsmulRem
  rw [formalNsmul_zero_right, mul_zero, sub_self]

/-- Growth and group-homomorphism law for `formalNsmul`: whenever `3^k * δ ≤ formalAddRadius a b`
and `‖z‖ ≤ δ`, `‖formalNsmul a b k z‖ ≤ 3^k * δ` and
`formalPt a b (formalNsmul a b k z) = k • formalPt a b z`. -/
theorem formalNsmul_norm_and_pt {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K]
    (a b : K) {δ : ℝ} (hδ_nn : 0 ≤ δ) :
    ∀ (k : ℕ), (3 : ℝ) ^ k * δ ≤ formalAddRadius a b →
      ∀ z : K, ‖z‖ ≤ δ →
        ‖formalNsmul a b k z‖ ≤ (3 : ℝ) ^ k * δ ∧
          formalPt a b (formalNsmul a b k z) = k • formalPt a b z
  | 0, _, z, _ => by
      simp only [formalNsmul, norm_zero, pow_zero, one_mul, zero_nsmul]
      exact ⟨hδ_nn, formalPt_zero a b⟩
  | k + 1, hk_rad, z, hz => by
      have hk_le : (3 : ℝ) ^ k * δ ≤ (3 : ℝ) ^ (k + 1) * δ := by
        have h3 : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ (k + 1) := by
          rw [pow_succ]; linarith [ (by positivity : (0 : ℝ) < (3 : ℝ) ^ k) ]
        exact mul_le_mul_of_nonneg_right h3 hδ_nn
      have hk_rad' : (3 : ℝ) ^ k * δ ≤ formalAddRadius a b := le_trans hk_le hk_rad
      obtain ⟨hfk_norm, hfk_pt⟩ := formalNsmul_norm_and_pt a b hδ_nn k hk_rad' z hz
      have h1_le_3k : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      have hz_3k : ‖z‖ ≤ (3 : ℝ) ^ k * δ :=
        le_trans hz (by simpa using mul_le_mul_of_nonneg_right h1_le_3k hδ_nn)
      have h3kδ_nn : 0 ≤ (3 : ℝ) ^ k * δ := by positivity
      obtain ⟨_, _, _, _, _, _, _, herr_le, _, _, _⟩ :=
        formalAdd_bounds a b h3kδ_nn hk_rad' hz_3k hfk_norm
      have h3kδ_le_1 : (3 : ℝ) ^ k * δ ≤ 1 :=
        le_trans hk_rad' (le_trans (formalAddRadius_le_inv_128 a b) (by norm_num))
      have hnorm_succ : ‖formalNsmul a b (k + 1) z‖ ≤ (3 : ℝ) ^ (k + 1) * δ := by
        change ‖z + formalNsmul a b k z + formalAddErr a b z (formalNsmul a b k z)‖ ≤ _
        calc ‖z + formalNsmul a b k z + formalAddErr a b z (formalNsmul a b k z)‖
            ≤ ‖z + formalNsmul a b k z‖ + ‖formalAddErr a b z (formalNsmul a b k z)‖ :=
              norm_add_le _ _
          _ ≤ (‖z‖ + ‖formalNsmul a b k z‖) + ((3 : ℝ) ^ k * δ) ^ 2 := by
              gcongr; exact norm_add_le _ _
          _ ≤ (3 : ℝ) ^ k * δ + (3 : ℝ) ^ k * δ + 1 * ((3 : ℝ) ^ k * δ) := by
              have hsq : ((3 : ℝ) ^ k * δ) ^ 2 ≤ 1 * ((3 : ℝ) ^ k * δ) := by
                rw [sq]; exact mul_le_mul_of_nonneg_right h3kδ_le_1 h3kδ_nn
              linarith
          _ = (3 : ℝ) ^ (k + 1) * δ := by rw [pow_succ]; ring
      have hz_rad : ‖z‖ ≤ formalAddRadius a b := le_trans hz_3k hk_rad'
      have hfk_rad : ‖formalNsmul a b k z‖ ≤ formalAddRadius a b := le_trans hfk_norm hk_rad'
      have hpt_succ :
          formalPt a b (formalNsmul a b (k + 1) z) = (k + 1) • formalPt a b z := by
        change formalPt a b (formalAdd a b z (formalNsmul a b k z)) = _
        rw [← formalPt_add a b z (formalNsmul a b k z) hz_rad hfk_rad, hfk_pt, succ_nsmul']
      exact ⟨hnorm_succ, hpt_succ⟩

/-- Lipschitz estimate on the nonlinear `[m]`-multiplication remainder `formalNsmulRem a b k`:
when `R = 3^m * δ ≤ formalAddRadius a b` and `η = 24 * formalScale a b * R ≤ 1`, for every `k ≤ m`
and `z₁, z₂ ∈ closedBall 0 δ`,
`‖formalNsmulRem a b k z₁ - formalNsmulRem a b k z₂‖ ≤ ((2 : ℝ) ^ k - 1) * (m : ℝ) * η * ‖z₁ - z₂‖`. -/
theorem norm_formalNsmulRem_sub_le {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K]
    (a b : K) (m : ℕ) {δ : ℝ} (hδ_nn : 0 ≤ δ)
    (hR : (3 : ℝ) ^ m * δ ≤ formalAddRadius a b)
    (hη_le : 24 * formalScale a b * ((3 : ℝ) ^ m * δ) ≤ 1) :
    ∀ (k : ℕ), k ≤ m →
      ∀ z₁ z₂ : K, ‖z₁‖ ≤ δ → ‖z₂‖ ≤ δ →
        ‖formalNsmulRem a b k z₁ - formalNsmulRem a b k z₂‖ ≤
          ((2 : ℝ) ^ k - 1) * (m : ℝ) *
            (24 * formalScale a b * ((3 : ℝ) ^ m * δ)) * ‖z₁ - z₂‖
  | 0, _, z₁, z₂, _, _ => by
      have h0 : ∀ z : K, formalNsmulRem a b 0 z = 0 := fun z ↦ by
        unfold formalNsmulRem formalNsmul; simp
      rw [h0 z₁, h0 z₂, sub_self, norm_zero, pow_zero, sub_self, zero_mul, zero_mul, zero_mul]
  | k + 1, hk_succ_le, z₁, z₂, hz₁, hz₂ => by
      let R := (3 : ℝ) ^ m * δ
      let η := 24 * formalScale a b * R
      have hR_nn : 0 ≤ R := by positivity
      have hη_nn : 0 ≤ η := by
        dsimp [η]; have := formalScale_pos a b; positivity
      have hk_le : k ≤ m := Nat.le_of_succ_le hk_succ_le
      have h3k_le_3m : (3 : ℝ) ^ k ≤ (3 : ℝ) ^ m :=
        pow_le_pow_right₀ (by norm_num) hk_le
      have hk_rad : (3 : ℝ) ^ k * δ ≤ formalAddRadius a b :=
        le_trans (mul_le_mul_of_nonneg_right h3k_le_3m hδ_nn) hR
      have hIH := norm_formalNsmulRem_sub_le a b m hδ_nn hR hη_le k hk_le z₁ z₂ hz₁ hz₂
      have hf₁_R : ‖formalNsmul a b k z₁‖ ≤ R :=
        le_trans (formalNsmul_norm_and_pt a b hδ_nn k hk_rad z₁ hz₁).1
          (mul_le_mul_of_nonneg_right h3k_le_3m hδ_nn)
      have hf₂_R : ‖formalNsmul a b k z₂‖ ≤ R :=
        le_trans (formalNsmul_norm_and_pt a b hδ_nn k hk_rad z₂ hz₂).1
          (mul_le_mul_of_nonneg_right h3k_le_3m hδ_nn)
      have h1_le_3m : (1 : ℝ) ≤ (3 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have hz₁_R : ‖z₁‖ ≤ R :=
        le_trans hz₁ (by simpa [R] using mul_le_mul_of_nonneg_right h1_le_3m hδ_nn)
      have hz₂_R : ‖z₂‖ ≤ R :=
        le_trans hz₂ (by simpa [R] using mul_le_mul_of_nonneg_right h1_le_3m hδ_nn)
      have herr := norm_formalAddErr_sub_le a b hR_nn hR hz₁_R hf₁_R hz₂_R hf₂_R
      let L_k := ((2 : ℝ) ^ k - 1) * (m : ℝ) * η
      have hLk_nn : 0 ≤ L_k := by
        dsimp [L_k]
        have h2k : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr h2k) (Nat.cast_nonneg m)) hη_nn
      have hdf_k : ‖formalNsmul a b k z₁ - formalNsmul a b k z₂‖ ≤
          ((k : ℝ) + L_k) * ‖z₁ - z₂‖ := by
        have hEq : formalNsmul a b k z₁ - formalNsmul a b k z₂ =
            (k : K) * (z₁ - z₂) + (formalNsmulRem a b k z₁ - formalNsmulRem a b k z₂) := by
          unfold formalNsmulRem; ring
        have hknorm : ‖(k : K)‖ ≤ (k : ℝ) := norm_natCast_le_real K k
        calc ‖formalNsmul a b k z₁ - formalNsmul a b k z₂‖
            ≤ ‖(k : K) * (z₁ - z₂)‖ +
                ‖formalNsmulRem a b k z₁ - formalNsmulRem a b k z₂‖ := by
              rw [hEq]; exact norm_add_le _ _
          _ = ‖(k : K)‖ * ‖z₁ - z₂‖ +
                ‖formalNsmulRem a b k z₁ - formalNsmulRem a b k z₂‖ := by rw [norm_mul]
          _ ≤ (k : ℝ) * ‖z₁ - z₂‖ + L_k * ‖z₁ - z₂‖ := by
              have hm : ‖(k : K)‖ * ‖z₁ - z₂‖ ≤ (k : ℝ) * ‖z₁ - z₂‖ :=
                mul_le_mul_of_nonneg_right hknorm (norm_nonneg _)
              dsimp [L_k, η, R] at hIH ⊢
              linarith
          _ = ((k : ℝ) + L_k) * ‖z₁ - z₂‖ := by ring
      have hRem_eq :
          formalNsmulRem a b (k + 1) z₁ - formalNsmulRem a b (k + 1) z₂ =
            (formalNsmulRem a b k z₁ - formalNsmulRem a b k z₂) +
              (formalAddErr a b z₁ (formalNsmul a b k z₁) -
                formalAddErr a b z₂ (formalNsmul a b k z₂)) := by
        simp only [formalNsmulRem, formalNsmul, formalAdd, Nat.cast_add, Nat.cast_one]
        set e₁ := formalAddErr a b z₁ (formalNsmul a b k z₁)
        set e₂ := formalAddErr a b z₂ (formalNsmul a b k z₂)
        set f₁ := formalNsmul a b k z₁
        set f₂ := formalNsmul a b k z₂
        clear_value e₁ e₂ f₁ f₂
        ring
      have hk1_le_m : (1 : ℝ) + (k : ℝ) ≤ (m : ℝ) := by
        have hk_cast : (k : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hk_succ_le
        linarith
      calc ‖formalNsmulRem a b (k + 1) z₁ - formalNsmulRem a b (k + 1) z₂‖
          ≤ ‖formalNsmulRem a b k z₁ - formalNsmulRem a b k z₂‖ +
              ‖formalAddErr a b z₁ (formalNsmul a b k z₁) -
                formalAddErr a b z₂ (formalNsmul a b k z₂)‖ := by
            rw [hRem_eq]; exact norm_add_le _ _
        _ ≤ L_k * ‖z₁ - z₂‖ + η * (‖z₁ - z₂‖ + ((k : ℝ) + L_k) * ‖z₁ - z₂‖) := by
            have herr' :
                ‖formalAddErr a b z₁ (formalNsmul a b k z₁) -
                  formalAddErr a b z₂ (formalNsmul a b k z₂)‖ ≤
                  η * (‖z₁ - z₂‖ + ((k : ℝ) + L_k) * ‖z₁ - z₂‖) := by
              refine le_trans herr ?_
              exact mul_le_mul_of_nonneg_left (by linarith) hη_nn
            dsimp [L_k, η, R] at hIH ⊢
            linarith
        _ = (L_k * (1 + η) + ((1 : ℝ) + (k : ℝ)) * η) * ‖z₁ - z₂‖ := by ring
        _ ≤ (L_k * 2 + (m : ℝ) * η) * ‖z₁ - z₂‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have h1 : L_k * (1 + η) ≤ L_k * 2 :=
              mul_le_mul_of_nonneg_left (by dsimp [η, R]; linarith) hLk_nn
            have h2 : ((1 : ℝ) + (k : ℝ)) * η ≤ (m : ℝ) * η :=
              mul_le_mul_of_nonneg_right hk1_le_m hη_nn
            linarith
        _ = ((2 : ℝ) ^ (k + 1) - 1) * (m : ℝ) * η * ‖z₁ - z₂‖ := by
            dsimp [L_k]; rw [pow_succ]; ring

/-- **Uniform Banach-Contraction Formal-Group `[m]`-Divisibility Near `0`**:
Over ANY complete normed field `K` of characteristic `0` (`ℝ`, `ℚ_[p]`, etc.), for every short
Weierstrass curve `shortWeierstrassCurve a b` and every `m > 0`, there exists `η_m > 0`
(`η_m ≤ formalWRadius a b`) such that every affine point `Point.some x y hns` with `y ≠ 0`,
`‖1 / y‖ ≤ η_m`, and `‖x / y‖ ≤ η_m` lies in `m • (shortWeierstrassCurve a b).toAffine.Point`. -/
theorem exists_formalNsmul_neighborhood {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K]
    (a b : K) {m : ℕ} (hm : 0 < m) :
    ∃ η : ℝ, 0 < η ∧ η ≤ formalWRadius a b ∧
      ∀ (x y : K) (hns : (shortWeierstrassCurve a b).toAffine.Nonsingular x y),
        y ≠ 0 → ‖1 / y‖ ≤ η → ‖x / y‖ ≤ η →
          ∃ S : (shortWeierstrassCurve a b).toAffine.Point,
            m • S = Point.some x y hns := by
  have hm_ne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hμ_pos : 0 < ‖(m : K)‖ := norm_pos_iff.mpr hm_ne
  have hmR_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hM_pos := formalScale_pos a b
  have hrad_pos := formalAddRadius_pos a b
  let δ₁ := formalAddRadius a b / (3 : ℝ) ^ m
  let δ₂ := ‖(m : K)‖ / (48 * (6 : ℝ) ^ m * (m : ℝ) * formalScale a b)
  let δ₃ := 1 / (48 * (3 : ℝ) ^ m * formalScale a b)
  let δ := min δ₁ (min δ₂ δ₃)
  have hδ₁_pos : 0 < δ₁ := by dsimp [δ₁]; positivity
  have hδ₂_pos : 0 < δ₂ := by dsimp [δ₂]; positivity
  have hδ₃_pos : 0 < δ₃ := by dsimp [δ₃]; positivity
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)
  have hδ_le_1 : δ ≤ δ₁ := min_le_left _ _
  have hδ_le_2 : δ ≤ δ₂ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le_3 : δ ≤ δ₃ := le_trans (min_le_right _ _) (min_le_right _ _)
  have hR_le : (3 : ℝ) ^ m * δ ≤ formalAddRadius a b := by
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ m := by positivity
    calc (3 : ℝ) ^ m * δ ≤ (3 : ℝ) ^ m * δ₁ := mul_le_mul_of_nonneg_left hδ_le_1 h3pos.le
      _ = formalAddRadius a b := mul_div_cancel₀ _ h3pos.ne'
  have hη_bound : 24 * formalScale a b * ((3 : ℝ) ^ m * δ) ≤ 1 := by
    have hden_pos : (0 : ℝ) < 48 * (3 : ℝ) ^ m * formalScale a b := by positivity
    calc 24 * formalScale a b * ((3 : ℝ) ^ m * δ)
        = (24 * (3 : ℝ) ^ m * formalScale a b) * δ := by ring
      _ ≤ (24 * (3 : ℝ) ^ m * formalScale a b) * δ₃ :=
          mul_le_mul_of_nonneg_left hδ_le_3 (by positivity)
      _ = (24 * (3 : ℝ) ^ m * formalScale a b) /
            (48 * (3 : ℝ) ^ m * formalScale a b) := by dsimp [δ₃]; ring
      _ ≤ 1 := by rw [div_le_one hden_pos]; linarith
  have hLip_m :
      ((2 : ℝ) ^ m - 1) * (m : ℝ) * (24 * formalScale a b * ((3 : ℝ) ^ m * δ)) ≤
        ‖(m : K)‖ / 2 := by
    have h6eq : (2 : ℝ) ^ m * (3 : ℝ) ^ m = (6 : ℝ) ^ m := by
      rw [← mul_pow]; norm_num
    have h2m_sub : (2 : ℝ) ^ m - 1 ≤ (2 : ℝ) ^ m := by linarith
    have hden_pos : (0 : ℝ) < 48 * (6 : ℝ) ^ m * (m : ℝ) * formalScale a b := by positivity
    calc ((2 : ℝ) ^ m - 1) * (m : ℝ) * (24 * formalScale a b * ((3 : ℝ) ^ m * δ))
        ≤ (2 : ℝ) ^ m * (m : ℝ) * (24 * formalScale a b * ((3 : ℝ) ^ m * δ)) := by
          gcongr
      _ = (24 * ((2 : ℝ) ^ m * (3 : ℝ) ^ m) * (m : ℝ) * formalScale a b) * δ := by ring
      _ = (24 * (6 : ℝ) ^ m * (m : ℝ) * formalScale a b) * δ := by rw [h6eq]
      _ ≤ (24 * (6 : ℝ) ^ m * (m : ℝ) * formalScale a b) * δ₂ :=
          mul_le_mul_of_nonneg_left hδ_le_2 (by positivity)
      _ = ‖(m : K)‖ * ((24 * (6 : ℝ) ^ m * (m : ℝ) * formalScale a b) /
            (48 * (6 : ℝ) ^ m * (m : ℝ) * formalScale a b)) := by dsimp [δ₂]; ring
      _ ≤ ‖(m : K)‖ * (1 / 2) := by
          refine mul_le_mul_of_nonneg_left ?_ hμ_pos.le
          rw [div_le_iff₀ hden_pos]
          linarith
      _ = ‖(m : K)‖ / 2 := by ring
  let η := min (formalWRadius a b) ((‖(m : K)‖ / 2) * δ)
  have hη_pos : 0 < η := lt_min (formalWRadius_pos a b) (by positivity)
  have hη_rw : η ≤ formalWRadius a b := min_le_left _ _
  have hη_target : η ≤ (‖(m : K)‖ / 2) * δ := min_le_right _ _
  refine ⟨η, hη_pos, hη_rw, ?_⟩
  intro x y hns hy hw_η hz_η
  have hw_rw : ‖1 / y‖ ≤ formalWRadius a b := le_trans hw_η hη_rw
  have hz_rw : ‖x / y‖ ≤ formalWRadius a b := le_trans hz_η hη_rw
  have hpt_target : formalPt a b (-x / y) = Point.some x y hns :=
    formalPt_neg_div_of_some a b x y hns hy hw_rw hz_rw
  let z_t := -x / y
  have hzt_norm : ‖z_t‖ ≤ (‖(m : K)‖ / 2) * δ := by
    have h1 : z_t = -(x / y) := neg_div y x
    rw [h1, norm_neg]
    exact le_trans hz_η hη_target
  let g : K → K := fun z ↦ (z_t - formalNsmulRem a b m z) / (m : K)
  have hrem_lip : ∀ z₁ z₂ : K, ‖z₁‖ ≤ δ → ‖z₂‖ ≤ δ →
      ‖formalNsmulRem a b m z₁ - formalNsmulRem a b m z₂‖ ≤
        (‖(m : K)‖ / 2) * ‖z₁ - z₂‖ := by
    intro z₁ z₂ hz₁ hz₂
    exact le_trans
      (norm_formalNsmulRem_sub_le a b m hδ_pos.le hR_le hη_bound m le_rfl z₁ z₂ hz₁ hz₂)
      (mul_le_mul_of_nonneg_right hLip_m (norm_nonneg _))
  have hlip_g : ∀ z₁ z₂ : K, ‖z₁ - 0‖ ≤ δ → ‖z₂ - 0‖ ≤ δ →
      ‖g z₁ - g z₂‖ ≤ (1 / 2 : ℝ) * ‖z₁ - z₂‖ := by
    intro z₁ z₂ hz₁ hz₂
    rw [sub_zero] at hz₁ hz₂
    have hEq : g z₁ - g z₂ = (formalNsmulRem a b m z₂ - formalNsmulRem a b m z₁) / (m : K) := by
      dsimp [g]; field_simp [hm_ne]; ring
    rw [hEq, norm_div, norm_sub_rev, div_le_iff₀ hμ_pos]
    have hl := hrem_lip z₁ z₂ hz₁ hz₂
    linarith
  have hmap_g : ∀ z : K, ‖z - 0‖ ≤ δ → ‖g z - 0‖ ≤ δ := by
    intro z hz
    rw [sub_zero] at hz ⊢
    have hrem0 : ‖formalNsmulRem a b m z‖ ≤ (‖(m : K)‖ / 2) * δ := by
      have hl0 := hrem_lip z 0 hz (by simpa using hδ_pos.le)
      rw [formalNsmulRem_zero_right, sub_zero, sub_zero] at hl0
      exact le_trans hl0 (mul_le_mul_of_nonneg_left hz (by positivity))
    dsimp [g]
    rw [norm_div, div_le_iff₀ hμ_pos]
    have htri : ‖z_t - formalNsmulRem a b m z‖ ≤ ‖z_t‖ + ‖formalNsmulRem a b m z‖ :=
      norm_sub_le _ _
    linarith
  obtain ⟨z_star, ⟨hz_star_ball, hz_star_fp⟩, _⟩ :=
    existsUnique_fixedPoint_on_closedBall (0 : K) hδ_pos.le (by norm_num) (by norm_num)
      g hmap_g hlip_g
  rw [sub_zero] at hz_star_ball
  have hfm_eq : formalNsmul a b m z_star = z_t := by
    have hmul : (z_t - formalNsmulRem a b m z_star) = z_star * (m : K) :=
      (div_eq_iff hm_ne).mp hz_star_fp
    unfold formalNsmulRem at hmul
    linear_combination -hmul
  have hpt_nsmul := (formalNsmul_norm_and_pt a b hδ_pos.le m hR_le z_star hz_star_ball).2
  refine ⟨formalPt a b z_star, ?_⟩
  rw [← hpt_nsmul, hfm_eq, hpt_target]


/-- Uniform Banach square-root lifting near any nonzero `y₀` in a complete normed field `K` of
characteristic `0`: for every `ε > 0`, there exists `δ > 0` such that every `u ∈ K` with
`‖u - y₀ ^ 2‖ ≤ δ` admits `y ∈ K` satisfying `y ^ 2 = u` and `‖y - y₀‖ < ε`. -/
theorem exists_banach_sqrt_near {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K]
    {y₀ : K} (hy₀ : y₀ ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ u : K, ‖u - y₀ ^ 2‖ ≤ δ → ∃ y : K, y ^ 2 = u ∧ ‖y - y₀‖ < ε := by
  have h2y₀_ne : (2 : K) * y₀ ≠ 0 := mul_ne_zero two_ne_zero hy₀
  let μ := ‖(2 : K) * y₀‖
  have hμ_pos : 0 < μ := norm_pos_iff.mpr h2y₀_ne
  let r := min (ε / 2) (μ / 4)
  have hr_pos : 0 < r := lt_min (half_pos hε) (by positivity)
  have hr_lt_ε : r < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hr_μ : 2 * r ≤ μ / 2 := by
    have h1 : r ≤ μ / 4 := min_le_right _ _
    linarith
  let δ := (μ * r) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ_pos, ?_⟩
  intro u hu
  let g : K → K := fun y ↦ y - (y ^ 2 - u) / ((2 : K) * y₀)
  have hlip : ∀ y₁ y₂ : K, ‖y₁ - y₀‖ ≤ r → ‖y₂ - y₀‖ ≤ r →
      ‖g y₁ - g y₂‖ ≤ (1 / 2 : ℝ) * ‖y₁ - y₂‖ := by
    intro y₁ y₂ hy₁ hy₂
    have hEq : g y₁ - g y₂ = -((y₁ - y₂) * ((y₁ - y₀) + (y₂ - y₀))) / ((2 : K) * y₀) := by
      dsimp [g]; field_simp [h2y₀_ne]; ring
    rw [hEq, norm_div, norm_neg, norm_mul]
    change (‖y₁ - y₂‖ * ‖(y₁ - y₀) + (y₂ - y₀)‖) / μ ≤ (1 / 2) * ‖y₁ - y₂‖
    rw [div_le_iff₀ hμ_pos]
    have hsum : ‖(y₁ - y₀) + (y₂ - y₀)‖ ≤ μ / 2 := by
      calc ‖(y₁ - y₀) + (y₂ - y₀)‖ ≤ ‖y₁ - y₀‖ + ‖y₂ - y₀‖ := norm_add_le _ _
        _ ≤ 2 * r := by linarith
        _ ≤ μ / 2 := hr_μ
    calc ‖y₁ - y₂‖ * ‖(y₁ - y₀) + (y₂ - y₀)‖
        ≤ ‖y₁ - y₂‖ * (μ / 2) := mul_le_mul_of_nonneg_left hsum (norm_nonneg _)
      _ = (1 / 2) * ‖y₁ - y₂‖ * μ := by ring
  have hg₀ : ‖g y₀ - y₀‖ ≤ r / 2 := by
    have hEq : g y₀ - y₀ = (u - y₀ ^ 2) / ((2 : K) * y₀) := by
      dsimp [g]; field_simp [h2y₀_ne]; ring
    rw [hEq, norm_div]
    change ‖u - y₀ ^ 2‖ / μ ≤ r / 2
    rw [div_le_iff₀ hμ_pos]
    dsimp [δ] at hu
    linarith
  have hmap : ∀ y : K, ‖y - y₀‖ ≤ r → ‖g y - y₀‖ ≤ r := by
    intro y hy
    have hl0 := hlip y y₀ hy (by simpa using hr_pos.le)
    have hEq : g y - y₀ = (g y - g y₀) + (g y₀ - y₀) := by ring
    calc ‖g y - y₀‖ ≤ ‖g y - g y₀‖ + ‖g y₀ - y₀‖ := by rw [hEq]; exact norm_add_le _ _
      _ ≤ (1 / 2) * ‖y - y₀‖ + r / 2 := by linarith
      _ ≤ r := by linarith
  obtain ⟨y, ⟨hy_ball, hy_fp⟩, _⟩ :=
    existsUnique_fixedPoint_on_closedBall y₀ hr_pos.le (by norm_num) (by norm_num)
      g hmap hlip
  refine ⟨y, ?_, lt_of_le_of_lt hy_ball hr_lt_ε⟩
  have hdiv0 : (y ^ 2 - u) / ((2 : K) * y₀) = 0 := by
    dsimp [g] at hy_fp
    linear_combination -hy_fp
  have hnum0 : y ^ 2 - u = 0 := (div_eq_zero_iff.mp hdiv0).resolve_right h2y₀_ne
  exact sub_eq_zero.mp hnum0


end FormalGroupBanachDivisibility

end TruthMines.Core.NumberTheory.EllipticArithmetic.LocalReduction

end
