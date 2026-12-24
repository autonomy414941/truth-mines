module

public import TruthMines.Results.MorreySymmetricStrainQuartic.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-Form Bernstein / SOS Certificates for Periodic Vector Heat Flow and `t ≥ 1/2` Polyconvexity

This module records and kernel-verifies the two exact polynomial positivity identities underlying
the extreme `SQC` boundary family
`E_t(S) = (3 t² / 8) (Tr S)⁴ - t (Tr S)² det S + (1 - t) (det S)²` (`t ∈ [1 / 3, 2 / 3]`,
non-convex for `1 / 3 < t < 2 / 3` and convex at the endpoints `t ∈ {1 / 3, 2 / 3}`):

1. **Calibrated periodic vector heat-flow certificate (`t ∈ [1 / 3, 2 / 3]`)**:
   With the four `O(2)`-invariant Jacobian null Lagrangians
   - `N₁ = J((Tr E)³, ω)` with polynomial weight `k₁(t) = -(3 / 4) t² (3 t - 2) (3 t - 1)`,
   - `N₂ = J((Tr E) det E, ω)` with polynomial weight `k₂(t) = -(3 t - 2) (3 t - 1)`,
   - `N₃ = J((Tr E) q₁, (Tr E) q₂)` with polynomial weight `k₃(t) = (3 t - 1) / 2`,
   - `N₄ = J(q₁² - q₂², 2 q₁ q₂)` with polynomial weight `k₄(t) = -(3 t - 2) / 8`,
   `Diss(E_t ∘ symPart) + ∑_{j=1}^4 k_j(t) N_j` is independent of `ω = (X₁₀ - X₀₁) / 2`,
   `O(2)`-conjugation-invariant, and at diagonal `E = diag(x, y)` decouples into
   `heatFlowDiagBlock t x y a₀ a₂ b₁ + heatFlowDiagBlock t y x b₂ b₀ a₁`, where
   `heatFlowDiagBlock t x y v₀ v₁ v₂ ≥ 0` via an exact Schur-complement square plus two homogeneous
   Bernstein polynomials in `(s₁, s₂) = (3 t - 1, 2 - 3 t) ∈ ℝ_{≥ 0}²` (`s₁ + s₂ = 1`) with
   strictly nonnegative integer coefficients (`heatFlowDiagBlock_nonneg`).

2. **Exact supporting-hyperplane SOS certificate for `Polyconvex (E_t ∘ symPart)` on
   `t ∈ [1 / 2, 2 / 3]` (`polyconvex_extremeLift_subgradient_nonneg`)**:
   With multiplier `μ_t*(X₀) = ((3 t - 1)(3 t - 2) / 2) (Tr X₀)² + ((3 t - 2) / 2) |ζ(X₀)|² ≤ 0`,
   `16 (E_t(π_S(X)) - E_t(π_S(X₀)) - ⟨DE_t(π_S(X₀)), π_S(X - X₀)⟩ - μ_t*(X₀) det(X - X₀))`
   equals an explicit sum of six nonnegative polynomial squares across all `X, X₀ ∈ ℝ^{2×2}`.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Results.MorreySymmetricStrainQuartic

private lemma binQuad_nonneg {a b c x y : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hdisc : 0 ≤ 4 * a * c - b ^ 2) : 0 ≤ a * x ^ 2 + b * x * y + c * y ^ 2 := by
  by_cases haz : a = 0
  · have hbz : b = 0 := by subst haz; nlinarith [sq_nonneg b]
    subst haz; subst hbz
    simpa using mul_nonneg hc (sq_nonneg y)
  · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm haz)
    have hid : 4 * a * (a * x ^ 2 + b * x * y + c * y ^ 2) =
        (2 * a * x + b * y) ^ 2 + (4 * a * c - b ^ 2) * y ^ 2 := by ring
    have hrhs : 0 ≤ (2 * a * x + b * y) ^ 2 + (4 * a * c - b ^ 2) * y ^ 2 :=
      add_nonneg (sq_nonneg _) (mul_nonneg hdisc (sq_nonneg y))
    nlinarith

private lemma binQuad_sym_nonneg_of_pos {a b c x y : ℝ} (ha : 0 < a)
    (hdet : 0 ≤ a * c - b ^ 2) : 0 ≤ a * x ^ 2 + 2 * b * x * y + c * y ^ 2 := by
  have hid : a * (a * x ^ 2 + 2 * b * x * y + c * y ^ 2) =
      (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 := by ring
  have hrhs : 0 ≤ (a * x + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg hdet (sq_nonneg y))
  nlinarith

/-- The `3 × 3` diagonal-frame calibrated heat-flow quadratic block `vᵀ M(x, y, t) v` on
`(v₀, v₁, v₂) = (a₀, a₂, b₁)` for `E_t ∘ symPart`. -/
def heatFlowDiagBlock (t x y v₀ v₁ v₂ : ℝ) : ℝ :=
  let m00 := (3 * t * x + 3 * t * y - 2 * y) ^ 2 / 2
  let m01 := (3 * t * x + 3 * t * y - 2 * y) *
    (27 * t ^ 3 * x + 27 * t ^ 3 * y - 27 * t ^ 2 * x - 9 * t ^ 2 * y +
      6 * t * x + 12 * t * y + 4 * x - 8 * y) / 16
  let m02 := -3 * (3 * t * x + 3 * t * y - 2 * y) *
    (9 * t ^ 3 * x + 9 * t ^ 3 * y - 9 * t ^ 2 * x - 3 * t ^ 2 * y -
      6 * t * x - 4 * t * y + 4 * x) / 16
  let m11 := (t * x ^ 2 + 4 * t * x * y + t * y ^ 2 - 2 * x * y) / 2
  let m12 := (81 * t ^ 4 * x ^ 2 + 162 * t ^ 4 * x * y + 81 * t ^ 4 * y ^ 2 -
    81 * t ^ 3 * x ^ 2 - 162 * t ^ 3 * x * y - 81 * t ^ 3 * y ^ 2 +
    54 * t ^ 2 * x ^ 2 + 108 * t ^ 2 * x * y + 18 * t ^ 2 * y ^ 2 -
    16 * t * x ^ 2 - 88 * t * x * y - 4 * t * y ^ 2 + 24 * x * y) / 16
  let m22 := -t * (81 * t ^ 3 * x ^ 2 + 162 * t ^ 3 * x * y + 81 * t ^ 3 * y ^ 2 -
    81 * t ^ 2 * x ^ 2 - 162 * t ^ 2 * x * y - 81 * t ^ 2 * y ^ 2 +
    18 * t * x ^ 2 + 36 * t * x * y - 18 * t * y ^ 2 -
    4 * x ^ 2 + 8 * x * y + 8 * y ^ 2) / 8
  m00 * v₀ ^ 2 + 2 * m01 * v₀ * v₁ + 2 * m02 * v₀ * v₂ +
    m11 * v₁ ^ 2 + 2 * m12 * v₁ * v₂ + m22 * v₂ ^ 2

private def hfQ01 (t x y : ℝ) : ℝ :=
  (27 * t ^ 3 * x + 27 * t ^ 3 * y - 27 * t ^ 2 * x - 9 * t ^ 2 * y +
    6 * t * x + 12 * t * y + 4 * x - 8 * y) / 16

private def hfQ02 (t x y : ℝ) : ℝ :=
  -3 * (9 * t ^ 3 * x + 9 * t ^ 3 * y - 9 * t ^ 2 * x - 3 * t ^ 2 * y -
    6 * t * x - 4 * t * y + 4 * x) / 16

private def hfS11 (t x y : ℝ) : ℝ :=
  (t * x ^ 2 + 4 * t * x * y + t * y ^ 2 - 2 * x * y) / 2 - 2 * (hfQ01 t x y) ^ 2

private def hfS12 (t x y : ℝ) : ℝ :=
  (81 * t ^ 4 * x ^ 2 + 162 * t ^ 4 * x * y + 81 * t ^ 4 * y ^ 2 -
    81 * t ^ 3 * x ^ 2 - 162 * t ^ 3 * x * y - 81 * t ^ 3 * y ^ 2 +
    54 * t ^ 2 * x ^ 2 + 108 * t ^ 2 * x * y + 18 * t ^ 2 * y ^ 2 -
    16 * t * x ^ 2 - 88 * t * x * y - 4 * t * y ^ 2 + 24 * x * y) / 16 -
    2 * hfQ01 t x y * hfQ02 t x y

private def hfS22 (t x y : ℝ) : ℝ :=
  -t * (81 * t ^ 3 * x ^ 2 + 162 * t ^ 3 * x * y + 81 * t ^ 3 * y ^ 2 -
    81 * t ^ 2 * x ^ 2 - 162 * t ^ 2 * x * y - 81 * t ^ 2 * y ^ 2 +
    18 * t * x ^ 2 + 36 * t * x * y - 18 * t * y ^ 2 -
    4 * x ^ 2 + 8 * x * y + 8 * y ^ 2) / 8 - 2 * (hfQ02 t x y) ^ 2

private def hfA0 (t : ℝ) : ℝ :=
  -729 * t ^ 6 + 1458 * t ^ 5 - 1053 * t ^ 4 + 108 * t ^ 3 + 180 * t ^ 2 + 16 * t - 16

private def hfB0 (t : ℝ) : ℝ :=
  -1458 * t ^ 6 + 1944 * t ^ 5 - 1458 * t ^ 4 + 972 * t ^ 3 - 504 * t ^ 2 + 256 * t - 64

private def hfC0 (t : ℝ) : ℝ :=
  -729 * t ^ 6 + 486 * t ^ 5 - 729 * t ^ 4 + 648 * t ^ 3 - 288 * t ^ 2 + 256 * t - 64

private def hfA2 (t : ℝ) : ℝ :=
  -243 * t ^ 5 + 405 * t ^ 4 - 378 * t ^ 3 + 54 * t ^ 2 + 72 * t - 8

private def hfB2 (t : ℝ) : ℝ :=
  -486 * t ^ 5 + 486 * t ^ 4 - 648 * t ^ 3 + 432 * t ^ 2 - 36 * t - 8

private def hfC2 (t : ℝ) : ℝ :=
  -243 * t ^ 5 + 81 * t ^ 4 - 378 * t ^ 3 + 270 * t ^ 2 + 84 * t - 32

/-- Kernel-checked nonnegativity of the `3 × 3` calibrated heat-flow block across all
`t ∈ [1 / 3, 2 / 3]` and all `(x, y, v₀, v₁, v₂) ∈ ℝ⁵`, proved purely via Bernstein-basis
nonnegativity and Schur-complement completion of squares. -/
theorem heatFlowDiagBlock_nonneg {t : ℝ} (ht₁ : 1 / 3 ≤ t) (ht₂ : t ≤ 2 / 3)
    (x y v₀ v₁ v₂ : ℝ) : 0 ≤ heatFlowDiagBlock t x y v₀ v₁ v₂ := by
  have hs₁ : 0 ≤ 3 * t - 1 := by linarith
  have hs₂ : 0 ≤ 2 - 3 * t := by linarith
  have ht_pos : 0 < t := by linarith
  have hdecomp : heatFlowDiagBlock t x y v₀ v₁ v₂ =
      ((3 * t * x + 3 * t * y - 2 * y) * v₀ + 2 * hfQ01 t x y * v₁ + 2 * hfQ02 t x y * v₂) ^ 2 / 2 +
      (hfS11 t x y * v₁ ^ 2 + 2 * hfS12 t x y * v₁ * v₂ + hfS22 t x y * v₂ ^ 2) := by
    dsimp [heatFlowDiagBlock, hfQ01, hfQ02, hfS11, hfS12, hfS22]
    ring
  rw [hdecomp]
  refine add_nonneg (by positivity) ?_
  have hA2 : 0 ≤ hfA2 t := by
    have hid : hfA2 t =
        40 * (3 * t - 1) ^ 4 * (2 - 3 * t) + 122 * (3 * t - 1) ^ 3 * (2 - 3 * t) ^ 2 +
        140 * (3 * t - 1) ^ 2 * (2 - 3 * t) ^ 3 + 69 * (3 * t - 1) * (2 - 3 * t) ^ 4 +
        12 * (2 - 3 * t) ^ 5 := by dsimp [hfA2]; ring
    rw [hid]; positivity
  have hC2 : 0 ≤ hfC2 t := by
    have hid : hfC2 t =
        16 * (3 * t - 1) ^ 5 + 148 * (3 * t - 1) ^ 4 * (2 - 3 * t) +
        322 * (3 * t - 1) ^ 3 * (2 - 3 * t) ^ 2 + 284 * (3 * t - 1) ^ 2 * (2 - 3 * t) ^ 3 +
        105 * (3 * t - 1) * (2 - 3 * t) ^ 4 + 12 * (2 - 3 * t) ^ 5 := by dsimp [hfC2]; ring
    rw [hid]; positivity
  have hdisc2 : 0 ≤ 4 * hfA2 t * hfC2 t - (hfB2 t) ^ 2 := by
    have hid : 4 * hfA2 t * hfC2 t - (hfB2 t) ^ 2 =
        2560 * (3 * t - 1) ^ 9 * (2 - 3 * t) + 25712 * (3 * t - 1) ^ 8 * (2 - 3 * t) ^ 2 +
        103520 * (3 * t - 1) ^ 7 * (2 - 3 * t) ^ 3 + 226256 * (3 * t - 1) ^ 6 * (2 - 3 * t) ^ 4 +
        299712 * (3 * t - 1) ^ 5 * (2 - 3 * t) ^ 5 + 250640 * (3 * t - 1) ^ 4 * (2 - 3 * t) ^ 6 +
        132192 * (3 * t - 1) ^ 3 * (2 - 3 * t) ^ 7 + 42160 * (3 * t - 1) ^ 2 * (2 - 3 * t) ^ 8 +
        7296 * (3 * t - 1) * (2 - 3 * t) ^ 9 + 512 * (2 - 3 * t) ^ 10 := by
      dsimp [hfA2, hfB2, hfC2]; ring
    rw [hid]; positivity
  have hQ2 : 0 ≤ hfA2 t * x ^ 2 + hfB2 t * x * y + hfC2 t * y ^ 2 :=
    binQuad_nonneg hA2 hC2 hdisc2
  have hdetS : 0 ≤ hfS11 t x y * hfS22 t x y - (hfS12 t x y) ^ 2 := by
    have hid : 64 * (hfS11 t x y * hfS22 t x y - (hfS12 t x y) ^ 2) =
        t * (3 * t - 1) * (x - y) ^ 2 * (hfA2 t * x ^ 2 + hfB2 t * x * y + hfC2 t * y ^ 2) := by
      dsimp [hfS11, hfS12, hfS22, hfQ01, hfQ02, hfA2, hfB2, hfC2]; ring
    have hrhs : 0 ≤ t * (3 * t - 1) * (x - y) ^ 2 *
        (hfA2 t * x ^ 2 + hfB2 t * x * y + hfC2 t * y ^ 2) :=
      mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt ht_pos) hs₁) (sq_nonneg (x - y))) hQ2
    linarith
  have hA0 : 0 < hfA0 t := by
    have hid : 3 * hfA0 t =
        80 * (3 * t - 1) ^ 6 + 464 * (3 * t - 1) ^ 5 * (2 - 3 * t) +
        1036 * (3 * t - 1) ^ 4 * (2 - 3 * t) ^ 2 + 1164 * (3 * t - 1) ^ 3 * (2 - 3 * t) ^ 3 +
        677 * (3 * t - 1) ^ 2 * (2 - 3 * t) ^ 4 + 184 * (3 * t - 1) * (2 - 3 * t) ^ 5 +
        16 * (2 - 3 * t) ^ 6 := by dsimp [hfA0]; ring
    by_cases hs1p : 0 < 3 * t - 1
    · have h1 : 0 < 80 * (3 * t - 1) ^ 6 := by positivity
      have h2 : 0 ≤ 464 * (3 * t - 1) ^ 5 * (2 - 3 * t) +
          1036 * (3 * t - 1) ^ 4 * (2 - 3 * t) ^ 2 + 1164 * (3 * t - 1) ^ 3 * (2 - 3 * t) ^ 3 +
          677 * (3 * t - 1) ^ 2 * (2 - 3 * t) ^ 4 + 184 * (3 * t - 1) * (2 - 3 * t) ^ 5 +
          16 * (2 - 3 * t) ^ 6 := by positivity
      linarith
    · have ht13 : t = 1 / 3 := by linarith
      rw [ht13] at hid ⊢
      norm_num at hid
      linarith
  have hC0 : 0 ≤ hfC0 t := by
    have hid : 3 * hfC0 t =
        80 * (3 * t - 1) ^ 6 + 704 * (3 * t - 1) ^ 5 * (2 - 3 * t) +
        1768 * (3 * t - 1) ^ 4 * (2 - 3 * t) ^ 2 + 2016 * (3 * t - 1) ^ 3 * (2 - 3 * t) ^ 3 +
        1133 * (3 * t - 1) ^ 2 * (2 - 3 * t) ^ 4 + 280 * (3 * t - 1) * (2 - 3 * t) ^ 5 +
        16 * (2 - 3 * t) ^ 6 := by dsimp [hfC0]; ring
    have hrhs : 0 ≤ 80 * (3 * t - 1) ^ 6 + 704 * (3 * t - 1) ^ 5 * (2 - 3 * t) +
        1768 * (3 * t - 1) ^ 4 * (2 - 3 * t) ^ 2 + 2016 * (3 * t - 1) ^ 3 * (2 - 3 * t) ^ 3 +
        1133 * (3 * t - 1) ^ 2 * (2 - 3 * t) ^ 4 + 280 * (3 * t - 1) * (2 - 3 * t) ^ 5 +
        16 * (2 - 3 * t) ^ 6 := by positivity
    linarith
  have hdisc0 : 0 ≤ 4 * hfA0 t * hfC0 t - (hfB0 t) ^ 2 := by
    have hid : 4 * hfA0 t * hfC0 t - (hfB0 t) ^ 2 =
        t * (3 * t - 1) * (4096 * (3 * t - 1) ^ 5 + 36864 * (3 * t - 1) ^ 4 * (2 - 3 * t) +
          95232 * (3 * t - 1) ^ 3 * (2 - 3 * t) ^ 2 + 102912 * (3 * t - 1) ^ 2 * (2 - 3 * t) ^ 3 +
          49152 * (3 * t - 1) * (2 - 3 * t) ^ 4 + 8192 * (2 - 3 * t) ^ 5) := by
      dsimp [hfA0, hfB0, hfC0]; ring
    rw [hid]; positivity
  have hS11_id : 128 * hfS11 t x y = hfA0 t * x ^ 2 + hfB0 t * x * y + hfC0 t * y ^ 2 := by
    dsimp [hfS11, hfQ01, hfA0, hfB0, hfC0]; ring
  have hS11 : 0 ≤ hfS11 t x y := by
    have := binQuad_nonneg (le_of_lt hA0) hC0 hdisc0 (x := x) (y := y)
    linarith
  by_cases hS11z : hfS11 t x y = 0
  · have hS12z : hfS12 t x y = 0 := by
      rw [hS11z, zero_mul, zero_sub] at hdetS
      nlinarith [sq_nonneg (hfS12 t x y)]
    rw [hS11z, hS12z]
    simp only [zero_mul, mul_zero, zero_add]
    by_cases ht13 : t = 1 / 3
    · have hS22_13 : hfS22 (1 / 3) x y = (x - y) ^ 2 / 24 := by
        dsimp [hfS22, hfQ02]; ring
      rw [ht13, hS22_13]; positivity
    · have hs1p : 0 < 3 * t - 1 := lt_of_le_of_ne hs₁ (fun h => ht13 (by linarith))
      have hdisc0p : 0 < 4 * hfA0 t * hfC0 t - (hfB0 t) ^ 2 := by
        have hid : 4 * hfA0 t * hfC0 t - (hfB0 t) ^ 2 =
            t * (3 * t - 1) * (4096 * (3 * t - 1) ^ 5 + 36864 * (3 * t - 1) ^ 4 * (2 - 3 * t) +
              95232 * (3 * t - 1) ^ 3 * (2 - 3 * t) ^ 2 +
              102912 * (3 * t - 1) ^ 2 * (2 - 3 * t) ^ 3 +
              49152 * (3 * t - 1) * (2 - 3 * t) ^ 4 + 8192 * (2 - 3 * t) ^ 5) := by
          dsimp [hfA0, hfB0, hfC0]; ring
        rw [hid]
        have hp1 : 0 < 4096 * (3 * t - 1) ^ 5 := by positivity
        have hp2 : 0 ≤ 36864 * (3 * t - 1) ^ 4 * (2 - 3 * t) +
            95232 * (3 * t - 1) ^ 3 * (2 - 3 * t) ^ 2 +
            102912 * (3 * t - 1) ^ 2 * (2 - 3 * t) ^ 3 +
            49152 * (3 * t - 1) * (2 - 3 * t) ^ 4 + 8192 * (2 - 3 * t) ^ 5 := by positivity
        exact mul_pos (mul_pos ht_pos hs1p) (by linarith)
      have hy0 : y = 0 := by
        have hid4 : 4 * hfA0 t * (128 * hfS11 t x y) =
            (2 * hfA0 t * x + hfB0 t * y) ^ 2 + (4 * hfA0 t * hfC0 t - (hfB0 t) ^ 2) * y ^ 2 := by
          rw [hS11_id]; ring
        rw [hS11z, mul_zero] at hid4
        by_contra hy_ne
        have hy2p : 0 < y ^ 2 := sq_pos_of_ne_zero hy_ne
        have : 0 < (4 * hfA0 t * hfC0 t - (hfB0 t) ^ 2) * y ^ 2 := mul_pos hdisc0p hy2p
        nlinarith [sq_nonneg (2 * hfA0 t * x + hfB0 t * y)]
      have hx0 : x = 0 := by
        rw [hS11z, hy0] at hS11_id
        simp only [mul_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hS11_id
        by_contra hx_ne
        have hx2p : 0 < x ^ 2 := sq_pos_of_ne_zero hx_ne
        nlinarith [mul_pos hA0 hx2p]
      have hS22z : hfS22 t 0 0 = 0 := by dsimp [hfS22, hfQ02]; ring
      rw [hx0, hy0, hS22z, zero_mul]
  · exact binQuad_sym_nonneg_of_pos (lt_of_le_of_ne hS11 (Ne.symm hS11z)) hdetS

/-- Kernel-checked six-square polynomial identity proving the Dacorogna supporting-hyperplane
inequality for `Polyconvex (E_t ∘ symPart)` across all `t ∈ [1 / 2, 2 / 3]` and all
`X, X₀ ∈ ℝ^{2×2}` (in trace/shear/curl coordinates `tr₀, z₀₁, z₀₂` and increments
`ht, hz₁, hz₂, hom`). -/
theorem polyconvex_extremeLift_subgradient_nonneg {t : ℝ} (ht₁ : 1 / 2 ≤ t) (ht₂ : t ≤ 2 / 3)
    (tr₀ ht z₀₁ z₀₂ hz₁ hz₂ hom : ℝ) :
    let trX := tr₀ + ht
    let z₀_sq := z₀₁ ^ 2 + z₀₂ ^ 2
    let zX_sq := (z₀₁ + hz₁) ^ 2 + (z₀₂ + hz₂) ^ 2
    let hz_sq := hz₁ ^ 2 + hz₂ ^ 2
    let dot := z₀₁ * hz₁ + z₀₂ * hz₂
    let e16 := fun (tr z2 : ℝ) =>
      (3 * t - 1) * (2 * t - 1) * tr ^ 4 + 2 * (3 * t - 1) * tr ^ 2 * z2 + (1 - t) * z2 ^ 2
    let de16 := (4 * (3 * t - 1) * (2 * t - 1) * tr₀ ^ 3 + 4 * (3 * t - 1) * tr₀ * z₀_sq) * ht +
      (4 * (3 * t - 1) * tr₀ ^ 2 + 4 * (1 - t) * z₀_sq) * dot
    let mu16 := 8 * (3 * t - 1) * (3 * t - 2) * tr₀ ^ 2 + 8 * (3 * t - 2) * z₀_sq
    let det_diff4 := ht ^ 2 - hz_sq + 4 * hom ^ 2
    0 ≤ e16 trX zX_sq - e16 tr₀ z₀_sq - de16 - (mu16 / 4) * det_diff4 := by
  intro trX z₀_sq zX_sq hz_sq dot e16 de16 mu16 det_diff4
  have hid : e16 trX zX_sq - e16 tr₀ z₀_sq - de16 - (mu16 / 4) * det_diff4 =
      2 * ((2 * t - 1) * ht ^ 2 + (1 - t) * hz_sq + (3 * t - 1) * tr₀ * ht + dot) ^ 2 +
      2 * ((ht * z₀₁ + (3 * t - 1) * tr₀ * hz₁ + t * ht * hz₁) ^ 2 +
           (ht * z₀₂ + (3 * t - 1) * tr₀ * hz₂ + t * ht * hz₂) ^ 2) +
      2 * (2 * t - 1) * (z₀₁ * hz₂ - z₀₂ * hz₁) ^ 2 +
      (2 * t - 1) * (1 - t) * (ht ^ 4 + hz_sq ^ 2) +
      (2 * t * (1 - t) + 2 * (2 * t - 1) ^ 2) * ht ^ 2 * hz_sq +
      (8 * (3 * t - 1) * (2 - 3 * t) * tr₀ ^ 2 + 8 * (2 - 3 * t) * z₀_sq) * hom ^ 2 := by
    dsimp [trX, z₀_sq, zX_sq, hz_sq, dot, e16, de16, mu16, det_diff4]
    ring
  rw [hid]
  have h2t1 : 0 ≤ 2 * t - 1 := by linarith
  have h1t : 0 ≤ 1 - t := by linarith
  have h3t1 : 0 ≤ 3 * t - 1 := by linarith
  have h23t : 0 ≤ 2 - 3 * t := by linarith
  have hz₀_nn : 0 ≤ z₀_sq := by dsimp [z₀_sq]; positivity
  have hhz_nn : 0 ≤ hz_sq := by dsimp [hz_sq]; positivity
  positivity

end TruthMines.Results.MorreySymmetricStrainQuartic
