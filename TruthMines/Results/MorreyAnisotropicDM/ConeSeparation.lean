module

public import TruthMines.Results.MorreyAnisotropicDM.AlgebraicFoundations

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separation from Linear Matrix Pullbacks of Bi-Isotropic Quartics Plus Polyconvex Functions

This module proves `not_in_biGL2_isotropic_plus_polyconvex_cone_proof`: for every non-zero anisotropy
`α ∈ (-1, 1) \ {0}`, at the upper boundary `γ = sharpGammaPlus α`, `anisoDM α γ` cannot be written
as `∑ k, isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * X * R k) + g X` for any finite family of
rank-one convex `SO(2) × SO(2)`-invariant homogeneous quartics, arbitrary matrices
`L k, R k ∈ ℝ^{2×2}` (singular or nonsingular), and polyconvex `g : ℝ^{2×2} → ℝ`.

## Proof Structure

1. **Sign Reduction to Positive Anisotropy `0 < α < 1`:**
   For `-1 < α < 0`, `sharpGammaPlus (-α) = sharpGammaPlus α` and the quarter-turn left-rotation
   identity `anisoDM (-α) γ X = anisoDM α γ (rot90 * X)` transforms any putative decomposition of
   `anisoDM α (sharpGammaPlus α)` into one for `anisoDM (-α) (sharpGammaPlus (-α))` via
   `L_k ↦ L_k * rot90` and `g(X) ↦ g(rot90 * X)` (preserving polyconvexity by
   `polyconvex_comp_rot90`). This reduces the proof to the positive range `0 < α < 1`, where
   `γ = sharpGammaPlus α` satisfies the signed boundary equation `3 γ² + 2 α γ + 4 α - 4 = 0`.
2. **Open `P_iso` Decomposition (`anisoDM_eq_anisoBoundaryIso_add_rem`):**
   For every `(α, γ)` we define the `SO(2) × SO(2)`-invariant quartic
   `anisoBoundaryIso α γ := isotropicQuartic ((2 - α)² / 4) (-(2 - α) (α + γ)) (α (α + 2 γ))`,
   which coincides with `anisoDM α γ` on all trace-free matrices (`divTrace X = 0`) and satisfies
   `anisoDM α γ X = anisoBoundaryIso α γ X + (α / 2) d² ((2 - γ) d² + (2 - 2 α - γ) ω² + (2 + γ) |ζ|²)`.
3. **Trace-Free Critical-Orbit Rigidity for `0 < α < 1`:**
   For `0 < α < 1` and `γ = sharpGammaPlus α` (so `3 γ² + 2 α γ + 4 α - 4 = 0`), along the
   rational trace-free critical orbit `(critAu γ u, rankOne (critVecA u) (critVecB u))` (`u ∈ ℝ`)
   the quadratic second-difference term of `anisoDM α γ` vanishes identically
   (`anisoDM_crit_even_diff`). Midpoint convexity of `g` along rank-one lines then forces every
   summand `f_k(X) = q_k(L_k X R_k)` to have vanishing rank-one second derivative along that orbit
   for all `u ∈ ℝ`. Orthogonally splitting the rank-one Hessian of an isotropic quartic into
   `B₁ + B₂` forces singular `(L_k, R_k)` summands to vanish identically and nonzero summands with
   nonsingular `(L_k, R_k)` to satisfy `L_kᵀ L_k = a_k I₂`, `R_k R_kᵀ = b_k I₂`, and
   `f_k(X) = λ_k · anisoBoundaryIso α γ X` with `λ_k ≥ 0` (identically zero summands satisfy the
   latter trivially with `λ_k = 0`).
4. **Three-Case Contradiction on `Λ = ∑_k λ_k ≥ 0` for `0 < α < 1`:**
   * `Λ < 1`: on `{divTrace X = 0}`, `g = (1 - Λ) · anisoDM α γ`, violating polyconvexity via
     `rot90` and `diagRefl`.
   * `Λ = 1`: `g` equals the trace-vanishing remainder `(α / 2) d² [...]` (with `α > 0`), whose
     rank-one second derivative at `A_* = !![-4, -6; 6, 9]`, `a_* = ![3, -2]`, `b_* = ![3, 2]` is
     strictly negative, violating `Polyconvex.rankOneConvex`.
   * `Λ > 1`: along the trace-free rank-one line `t ↦ t • rankOne ![-1, 1] ![1, 1]`,
     `g(±H₀) < 0 = g(0)`, again violating `Polyconvex.rankOneConvex`.
-/

@[expose] public section
noncomputable section

open Matrix Set

namespace TruthMines.Results.MorreyAnisotropicDM

/-- The `SO(2) × SO(2)`-invariant homogeneous quartic `P_iso(α, γ)` matching `anisoDM α γ` on all
trace-free matrices `{divTrace X = 0}`. -/
def anisoBoundaryIso (α γ : ℝ) (X : Mat2) : ℝ :=
  isotropicQuartic ((2 - α) ^ 2 / 4) (-(2 - α) * (α + γ)) (α * (α + 2 * γ)) X

/-- Exact algebraic decomposition of `anisoDM α γ` into the `SO(2) × SO(2)`-invariant quartic
`anisoBoundaryIso α γ` plus a remainder divisible by `divTrace X ^ 2`. -/
theorem anisoDM_eq_anisoBoundaryIso_add_rem (α γ : ℝ) (X : Mat2) :
    anisoDM α γ X = anisoBoundaryIso α γ X +
      (α / 2) * divTrace X ^ 2 *
        ((2 - γ) * divTrace X ^ 2 + (2 - 2 * α - γ) * curlSkew X ^ 2 +
          (2 + γ) * shearNormSq X) := by
  simp only [anisoDM, anisoBoundaryIso, isotropicQuartic, anisoQuad, divTrace, curlSkew,
    shearNormSq, frobNormSq, Matrix.det_fin_two]
  ring

private lemma quartic_coeffs_zero_of_forall {c₄ c₃ c₂ c₁ c₀ : ℝ}
    (h : ∀ u : ℝ, c₄ * u ^ 4 + c₃ * u ^ 3 + c₂ * u ^ 2 + c₁ * u + c₀ = 0) :
    c₄ = 0 ∧ c₃ = 0 ∧ c₂ = 0 ∧ c₁ = 0 ∧ c₀ = 0 := by
  have h0 := h 0
  have h1 := h 1
  have hm1 := h (-1)
  have h2 := h 2
  have hm2 := h (-2)
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

private def critAu (γ u : ℝ) : Mat2 :=
  !![γ ^ 2 * (1 - u ^ 2),
     γ ^ 2 * (2 * u) - (γ + 2) ^ 2 * (1 + u ^ 2) / 2;
     γ ^ 2 * (2 * u) + (γ + 2) ^ 2 * (1 + u ^ 2) / 2,
     -γ ^ 2 * (1 - u ^ 2)]

private def critQ4 (a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ : ℝ) : ℝ :=
  -(2 * a₀₀ * b₀₀ * γ ^ 2 - a₀₀ * b₀₁ * γ ^ 2 + 4 * a₀₀ * b₀₁ * γ +
    4 * a₀₀ * b₀₁ - a₀₀ * b₁₁ * γ ^ 2 - 4 * a₀₀ * b₁₁ * γ - 4 * a₀₀ * b₁₁ +
    a₀₁ * b₀₀ * γ ^ 2 - 4 * a₀₁ * b₀₀ * γ - 4 * a₀₁ * b₀₀ - 2 * a₀₁ * b₀₁ * γ ^ 2 +
    8 * a₀₁ * b₀₁ * γ + 8 * a₀₁ * b₀₁ + a₀₁ * b₁₁ * γ ^ 2 - 4 * a₀₁ * b₁₁ * γ -
    4 * a₀₁ * b₁₁ - a₁₁ * b₀₀ * γ ^ 2 - 4 * a₁₁ * b₀₀ * γ - 4 * a₁₁ * b₀₀ -
    a₁₁ * b₀₁ * γ ^ 2 + 4 * a₁₁ * b₀₁ * γ + 4 * a₁₁ * b₀₁ + 2 * a₁₁ * b₁₁ * γ ^ 2) / 2

private def critQ3 (a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ : ℝ) : ℝ :=
  4 * a₀₀ * b₀₁ * γ ^ 2 - a₀₀ * b₁₁ * γ ^ 2 + 4 * a₀₀ * b₁₁ * γ +
    4 * a₀₀ * b₁₁ + 4 * a₀₁ * b₀₀ * γ ^ 2 - 4 * a₀₁ * b₁₁ * γ ^ 2 +
    a₁₁ * b₀₀ * γ ^ 2 - 4 * a₁₁ * b₀₀ * γ - 4 * a₁₁ * b₀₀ - 4 * a₁₁ * b₀₁ * γ ^ 2

private def critQ2 (a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ : ℝ) : ℝ :=
  2 * a₀₀ * b₀₀ * γ ^ 2 - 3 * a₀₀ * b₁₁ * γ ^ 2 + 4 * a₀₀ * b₁₁ * γ +
    4 * a₀₀ * b₁₁ - 14 * a₀₁ * b₀₁ * γ ^ 2 - 8 * a₀₁ * b₀₁ * γ - 8 * a₀₁ * b₀₁ -
    3 * a₁₁ * b₀₀ * γ ^ 2 + 4 * a₁₁ * b₀₀ * γ + 4 * a₁₁ * b₀₀ + 2 * a₁₁ * b₁₁ * γ ^ 2

private def critQ1 (a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ : ℝ) : ℝ :=
  -4 * a₀₀ * b₀₁ * γ ^ 2 - a₀₀ * b₁₁ * γ ^ 2 + 4 * a₀₀ * b₁₁ * γ +
    4 * a₀₀ * b₁₁ - 4 * a₀₁ * b₀₀ * γ ^ 2 + 4 * a₀₁ * b₁₁ * γ ^ 2 +
    a₁₁ * b₀₀ * γ ^ 2 - 4 * a₁₁ * b₀₀ * γ - 4 * a₁₁ * b₀₀ + 4 * a₁₁ * b₀₁ * γ ^ 2

private def critQ0 (a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ : ℝ) : ℝ :=
  -(2 * a₀₀ * b₀₀ * γ ^ 2 + a₀₀ * b₀₁ * γ ^ 2 - 4 * a₀₀ * b₀₁ * γ -
    4 * a₀₀ * b₀₁ - a₀₀ * b₁₁ * γ ^ 2 - 4 * a₀₀ * b₁₁ * γ - 4 * a₀₀ * b₁₁ -
    a₀₁ * b₀₀ * γ ^ 2 + 4 * a₀₁ * b₀₀ * γ + 4 * a₀₁ * b₀₀ - 2 * a₀₁ * b₀₁ * γ ^ 2 +
    8 * a₀₁ * b₀₁ * γ + 8 * a₀₁ * b₀₁ - a₀₁ * b₁₁ * γ ^ 2 + 4 * a₀₁ * b₁₁ * γ +
    4 * a₀₁ * b₁₁ - a₁₁ * b₀₀ * γ ^ 2 - 4 * a₁₁ * b₀₀ * γ - 4 * a₁₁ * b₀₀ +
    a₁₁ * b₀₁ * γ ^ 2 - 4 * a₁₁ * b₀₁ * γ - 4 * a₁₁ * b₀₁ + 2 * a₁₁ * b₁₁ * γ ^ 2) / 2

private lemma critQ3_add_Q1 (a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ : ℝ) :
    critQ3 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ + critQ1 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ =
      2 * (4 + 4 * γ - γ ^ 2) * (a₀₀ * b₁₁ - a₁₁ * b₀₀) := by
  simp only [critQ3, critQ1]; ring

private lemma critQ3_sub_Q1 (a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ : ℝ) :
    critQ3 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ - critQ1 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ =
      8 * γ ^ 2 * (a₀₀ * b₀₁ - a₁₁ * b₀₁ + a₀₁ * b₀₀ - a₀₁ * b₁₁) := by
  simp only [critQ3, critQ1]; ring

private lemma critQ0_sub_Q4 (a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ : ℝ) :
    critQ0 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ - critQ4 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ =
      (4 + 4 * γ - γ ^ 2) * (a₀₀ * b₀₁ + a₁₁ * b₀₁ - a₀₁ * b₀₀ - a₀₁ * b₁₁) := by
  simp only [critQ0, critQ4]; ring

private lemma critQ04_mu (a₀₀ a₀₁ a₁₁ μ γ : ℝ) :
    -(critQ0 a₀₀ a₀₁ a₁₁ (μ * a₀₀) (μ * a₀₁) (μ * a₁₁) γ +
      critQ4 a₀₀ a₀₁ a₁₁ (μ * a₀₀) (μ * a₀₁) (μ * a₁₁) γ) =
      2 * μ * γ ^ 2 * (a₀₀ - a₁₁) ^ 2 +
        2 * μ * (4 + 4 * γ - γ ^ 2) * (a₀₁ ^ 2 - a₀₀ * a₁₁) := by
  simp only [critQ0, critQ4]; ring

private lemma critQ2_mu_diag (a₁₁ a₀₁ μ γ : ℝ) :
    critQ2 a₁₁ a₀₁ a₁₁ (μ * a₁₁) (μ * a₀₁) (μ * a₁₁) γ =
      -16 * μ * γ ^ 2 * a₁₁ ^ 2 -
        2 * μ * (7 * γ ^ 2 + 4 * γ + 4) * (a₀₁ ^ 2 - a₁₁ ^ 2) := by
  simp only [critQ2]; ring

private lemma critQ04_half_sub_mu (a₀₀ a₀₁ a₁₁ μ γ : ℝ) :
    (critQ0 a₀₀ a₀₁ a₁₁ (μ * a₀₀) (μ * a₀₁) (μ * a₁₁) γ +
      critQ4 a₀₀ a₀₁ a₁₁ (μ * a₀₀) (μ * a₀₁) (μ * a₁₁) γ) / 2 -
      μ * (a₀₀ * a₁₁ - a₀₁ ^ 2) * (3 * γ ^ 2 + 4 * γ + 4) =
      -γ ^ 2 * μ * ((a₀₀ - a₁₁) ^ 2 + 4 * (a₀₀ * a₁₁ - a₀₁ ^ 2)) := by
  simp only [critQ0, critQ4]; ring

private lemma critQ0_iso (a₀₀ b₀₀ γ : ℝ) :
    critQ0 a₀₀ 0 a₀₀ b₀₀ 0 b₀₀ γ = a₀₀ * b₀₀ * (-γ ^ 2 + 4 * γ + 4) := by
  simp only [critQ0]; ring

private def critVecA (u : ℝ) : Fin 2 → ℝ := ![-1 - u, 1 - u]

private def critVecB (u : ℝ) : Fin 2 → ℝ := ![1 - u, 1 + u]

private def matBilin (Y : Mat2) (v w : Fin 2 → ℝ) : ℝ :=
  v 0 * (Y 0 0 * w 0 + Y 0 1 * w 1) + v 1 * (Y 1 0 * w 0 + Y 1 1 * w 1)

private def vecPerp (v : Fin 2 → ℝ) : Fin 2 → ℝ := ![-v 1, v 0]

private def mulVecL (L : Mat2) (a : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![L 0 0 * a 0 + L 0 1 * a 1, L 1 0 * a 0 + L 1 1 * a 1]

private def mulVecRT (R : Mat2) (b : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![R 0 0 * b 0 + R 1 0 * b 1, R 0 1 * b 0 + R 1 1 * b 1]

private lemma rankOne_comp_mul (L R : Mat2) (a b : Fin 2 → ℝ) :
    L * rankOne a b * R = rankOne (mulVecL L a) (mulVecRT R b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, rankOne, mulVecL, mulVecRT, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] <;>
    ring

private lemma polyconvex_comp_rot90 {g : Mat2 → ℝ} (hg : Polyconvex g) :
    Polyconvex (fun X => g (rot90 * X)) := by
  rcases hg with ⟨G, hG, hgG⟩
  refine ⟨fun p => G (rot90 * p.1, p.2), ?_, ?_⟩
  · refine ⟨convex_univ, ?_⟩
    intro p₁ _ p₂ _ w₁ w₂ hw₁ hw₂ hw
    have hstep := hG.2 (Set.mem_univ (rot90 * p₁.1, p₁.2))
      (Set.mem_univ (rot90 * p₂.1, p₂.2)) hw₁ hw₂ hw
    have hlin : (rot90 * (w₁ • p₁.1 + w₂ • p₂.1), w₁ * p₁.2 + w₂ * p₂.2) =
        (w₁ • (rot90 * p₁.1, p₁.2) + w₂ • (rot90 * p₂.1, p₂.2)) := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, Matrix.mul_add, Matrix.mul_smul]
      · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    simpa only [Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd, smul_eq_mul, hlin]
      using hstep
  · intro X
    dsimp
    have hdet : (rot90 * X).det = X.det := by
      rw [Matrix.det_mul]
      have hr : rot90.det = 1 := by simp [rot90, Matrix.det_fin_two]
      rw [hr, one_mul]
    rw [hgG (rot90 * X), hdet]

private lemma isotropicQuartic_blocks_nonneg {c₁ c₂ c₃ : ℝ}
    (hq : RankOneConvex (isotropicQuartic c₁ c₂ c₃)) :
    (0 ≤ c₁) ∧
    (∀ p₀₁ p₁₀ : ℝ, 0 ≤ 2 * c₁ * (p₀₁ ^ 2 + p₁₀ ^ 2) - c₂ * p₀₁ * p₁₀) ∧
    (∀ p₀₀ p₁₁ : ℝ, 0 ≤ 6 * c₁ * p₀₀ ^ 2 + 3 * c₂ * p₀₀ * p₁₁ + (2 * c₁ + c₃) * p₁₁ ^ 2) := by
  have hgen : ∀ y₀₀ y₀₁ y₁₀ y₁₁ : ℝ,
      0 ≤ (2 * c₁ * (y₀₁ ^ 2 + y₁₀ ^ 2) - c₂ * y₀₁ * y₁₀) +
        (6 * c₁ * y₀₀ ^ 2 + 3 * c₂ * y₀₀ * y₁₁ + (2 * c₁ + c₃) * y₁₁ ^ 2) := by
    intro y₀₀ y₀₁ y₁₀ y₁₁
    let Y : Mat2 := !![y₀₀, y₀₁; y₁₀, y₁₁]
    let e₀ : Fin 2 → ℝ := ![1, 0]
    have hcvx := hq Y e₀ e₀
    set d₄ : ℝ := c₁
    set d₃ : ℝ := 4 * c₁ * y₀₀ + c₂ * y₁₁
    set d₂ : ℝ := (2 * c₁ * (y₀₁ ^ 2 + y₁₀ ^ 2) - c₂ * y₀₁ * y₁₀) +
      (6 * c₁ * y₀₀ ^ 2 + 3 * c₂ * y₀₀ * y₁₁ + (2 * c₁ + c₃) * y₁₁ ^ 2)
    set d₁ : ℝ := 4 * c₁ * y₀₀ * (y₀₀ ^ 2 + y₀₁ ^ 2 + y₁₀ ^ 2 + y₁₁ ^ 2) +
      2 * c₂ * y₀₀ * (y₀₀ * y₁₁ - y₀₁ * y₁₀) +
      c₂ * y₁₁ * (y₀₀ ^ 2 + y₀₁ ^ 2 + y₁₀ ^ 2 + y₁₁ ^ 2) +
      2 * c₃ * y₁₁ * (y₀₀ * y₁₁ - y₀₁ * y₁₀)
    set d₀ : ℝ := isotropicQuartic c₁ c₂ c₃ Y
    have hexp : (fun t : ℝ => isotropicQuartic c₁ c₂ c₃ (Y + t • rankOne e₀ e₀)) =
        (fun t : ℝ => d₄ * t ^ 4 + d₃ * t ^ 3 + d₂ * t ^ 2 + d₁ * t + d₀) := by
      ext t
      simp only [isotropicQuartic, frobNormSq, Y, e₀, rankOne, d₄, d₃, d₂, d₁, d₀,
        Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hexp, quartic_convexOn_univ_iff] at hcvx
    have h0 := hcvx 0
    dsimp [d₂] at h0
    linarith
  have hB1 : ∀ p₀₁ p₁₀ : ℝ, 0 ≤ 2 * c₁ * (p₀₁ ^ 2 + p₁₀ ^ 2) - c₂ * p₀₁ * p₁₀ := by
    intro p₀₁ p₁₀; linarith [hgen 0 p₀₁ p₁₀ 0]
  have hB2 : ∀ p₀₀ p₁₁ : ℝ,
      0 ≤ 6 * c₁ * p₀₀ ^ 2 + 3 * c₂ * p₀₀ * p₁₁ + (2 * c₁ + c₃) * p₁₁ ^ 2 := by
    intro p₀₀ p₁₁; linarith [hgen p₀₀ 0 0 p₁₁]
  exact ⟨by linarith [hB1 1 0], hB1, hB2⟩

private def isoC2Orth (c₁ c₂ c₃ : ℝ) (Y : Mat2) (v w : Fin 2 → ℝ) : ℝ :=
  let p₀₀ := matBilin Y v w
  let p₁₁ := matBilin Y (vecPerp v) (vecPerp w)
  let p₀₁ := matBilin Y v (vecPerp w)
  let p₁₀ := matBilin Y (vecPerp v) w
  (2 * c₁ * (p₀₁ ^ 2 + p₁₀ ^ 2) - c₂ * p₀₁ * p₁₀) +
    (6 * c₁ * p₀₀ ^ 2 + 3 * c₂ * p₀₀ * p₁₁ + (2 * c₁ + c₃) * p₁₁ ^ 2)

private lemma isotropicQuartic_even_diff (c₁ c₂ c₃ : ℝ) (Y : Mat2) (v w : Fin 2 → ℝ) (ε : ℝ) :
    (1 / 2 : ℝ) * (isotropicQuartic c₁ c₂ c₃ (Y + ε • rankOne v w) +
        isotropicQuartic c₁ c₂ c₃ (Y + (-ε) • rankOne v w)) -
      isotropicQuartic c₁ c₂ c₃ Y =
      isoC2Orth c₁ c₂ c₃ Y v w * ε ^ 2 + c₁ * frobNormSq (rankOne v w) ^ 2 * ε ^ 4 := by
  simp only [isotropicQuartic, frobNormSq, isoC2Orth, matBilin, vecPerp, rankOne,
    Matrix.det_fin_two, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma anisoDM_crit_even_diff {α γ : ℝ}
    (hbd : 3 * γ ^ 2 + 2 * α * γ + 4 * α - 4 = 0) (u ε : ℝ) :
    (1 / 2 : ℝ) * (anisoDM α γ (critAu γ u + ε • rankOne (critVecA u) (critVecB u)) +
        anisoDM α γ (critAu γ u + (-ε) • rankOne (critVecA u) (critVecB u))) -
      anisoDM α γ (critAu γ u) =
      4 * (α - 2) ^ 2 * (u ^ 2 + 1) ^ 4 * ε ^ 4 := by
  simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, critAu,
    critVecA, critVecB, rankOne, Matrix.det_fin_two,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  linear_combination
    (u ^ 2 + 1) ^ 4 *
      (3 * α * γ ^ 3 + 18 * α * γ ^ 2 + 36 * α * γ + 24 * α +
        6 * γ ^ 3 - 8 * γ ^ 2 - 40 * γ - 32) * ε ^ 2 * hbd

private lemma matBilin_mul_LR (L A R : Mat2) (a b : Fin 2 → ℝ) :
    matBilin (L * A * R) (mulVecL L a) (mulVecRT R b) =
      ((L 0 0 ^ 2 + L 1 0 ^ 2) * a 0 + (L 0 0 * L 0 1 + L 1 0 * L 1 1) * a 1) *
        (A 0 0 * ((R 0 0 ^ 2 + R 0 1 ^ 2) * b 0 + (R 0 0 * R 1 0 + R 0 1 * R 1 1) * b 1) +
         A 0 1 * ((R 0 0 * R 1 0 + R 0 1 * R 1 1) * b 0 + (R 1 0 ^ 2 + R 1 1 ^ 2) * b 1)) +
      ((L 0 0 * L 0 1 + L 1 0 * L 1 1) * a 0 + (L 0 1 ^ 2 + L 1 1 ^ 2) * a 1) *
        (A 1 0 * ((R 0 0 ^ 2 + R 0 1 ^ 2) * b 0 + (R 0 0 * R 1 0 + R 0 1 * R 1 1) * b 1) +
         A 1 1 * ((R 0 0 * R 1 0 + R 0 1 * R 1 1) * b 0 + (R 1 0 ^ 2 + R 1 1 ^ 2) * b 1)) := by
  simp only [matBilin, mulVecL, mulVecRT, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma matBilin_perp_perp_LR (L A R : Mat2) (a b : Fin 2 → ℝ) :
    matBilin (L * A * R) (vecPerp (mulVecL L a)) (vecPerp (mulVecRT R b)) =
      L.det * R.det * matBilin A (vecPerp a) (vecPerp b) := by
  simp only [matBilin, vecPerp, mulVecL, mulVecRT, Matrix.det_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma matBilin_right_perp_LR (L A R : Mat2) (a b : Fin 2 → ℝ) :
    matBilin (L * A * R) (mulVecL L a) (vecPerp (mulVecRT R b)) =
      R.det *
        (((L 0 0 ^ 2 + L 1 0 ^ 2) * a 0 + (L 0 0 * L 0 1 + L 1 0 * L 1 1) * a 1) *
          (A 0 0 * (-b 1) + A 0 1 * b 0) +
         ((L 0 0 * L 0 1 + L 1 0 * L 1 1) * a 0 + (L 0 1 ^ 2 + L 1 1 ^ 2) * a 1) *
          (A 1 0 * (-b 1) + A 1 1 * b 0)) := by
  simp only [matBilin, vecPerp, mulVecL, mulVecRT, Matrix.det_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma matBilin_left_perp_LR (L A R : Mat2) (a b : Fin 2 → ℝ) :
    matBilin (L * A * R) (vecPerp (mulVecL L a)) (mulVecRT R b) =
      L.det *
        ((-a 1) *
          (A 0 0 * ((R 0 0 ^ 2 + R 0 1 ^ 2) * b 0 + (R 0 0 * R 1 0 + R 0 1 * R 1 1) * b 1) +
           A 0 1 * ((R 0 0 * R 1 0 + R 0 1 * R 1 1) * b 0 + (R 1 0 ^ 2 + R 1 1 ^ 2) * b 1)) +
         a 0 *
          (A 1 0 * ((R 0 0 ^ 2 + R 0 1 ^ 2) * b 0 + (R 0 0 * R 1 0 + R 0 1 * R 1 1) * b 1) +
           A 1 1 * ((R 0 0 * R 1 0 + R 0 1 * R 1 1) * b 0 + (R 1 0 ^ 2 + R 1 1 ^ 2) * b 1))) := by
  simp only [matBilin, vecPerp, mulVecL, mulVecRT, Matrix.det_fin_two, Matrix.mul_apply,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

private lemma isotropicQuartic_comp_eq_smul_boundaryIso {α γ c₁ c₂ c₃ : ℝ} (L R : Mat2)
    (hα0 : 0 < α) (hα1 : α < 1) (hγ0 : 0 < γ)
    (hbd : 3 * γ ^ 2 + 2 * α * γ + 4 * α - 4 = 0)
    (hq : RankOneConvex (isotropicQuartic c₁ c₂ c₃))
    (hvan : ∀ u : ℝ,
      isoC2Orth c₁ c₂ c₃ (L * critAu γ u * R)
        (mulVecL L (critVecA u)) (mulVecRT R (critVecB u)) = 0) :
    ∃ lam : ℝ, 0 ≤ lam ∧
      ∀ X : Mat2, isotropicQuartic c₁ c₂ c₃ (L * X * R) = lam * anisoBoundaryIso α γ X := by
  obtain ⟨hc1_nn, hB1_nn, hB2_nn⟩ := isotropicQuartic_blocks_nonneg hq
  have h3g : 0 < 3 * γ ^ 2 + 4 * γ + 4 := by nlinarith
  have h4mg : 0 < 4 + 4 * γ - γ ^ 2 := by nlinarith
  obtain ⟨a₀₀, ha₀₀_def⟩ : ∃ x : ℝ, L 0 0 ^ 2 + L 1 0 ^ 2 = x := ⟨_, rfl⟩
  obtain ⟨a₀₁, ha₀₁_def⟩ : ∃ x : ℝ, L 0 0 * L 0 1 + L 1 0 * L 1 1 = x := ⟨_, rfl⟩
  obtain ⟨a₁₁, ha₁₁_def⟩ : ∃ x : ℝ, L 0 1 ^ 2 + L 1 1 ^ 2 = x := ⟨_, rfl⟩
  obtain ⟨b₀₀, hb₀₀_def⟩ : ∃ x : ℝ, R 0 0 ^ 2 + R 0 1 ^ 2 = x := ⟨_, rfl⟩
  obtain ⟨b₀₁, hb₀₁_def⟩ : ∃ x : ℝ, R 0 0 * R 1 0 + R 0 1 * R 1 1 = x := ⟨_, rfl⟩
  obtain ⟨b₁₁, hb₁₁_def⟩ : ∃ x : ℝ, R 1 0 ^ 2 + R 1 1 ^ 2 = x := ⟨_, rfl⟩
  have ha₀₀_nn : 0 ≤ a₀₀ := by rw [← ha₀₀_def]; positivity
  have ha₁₁_nn : 0 ≤ a₁₁ := by rw [← ha₁₁_def]; positivity
  have hb₀₀_nn : 0 ≤ b₀₀ := by rw [← hb₀₀_def]; positivity
  have hb₁₁_nn : 0 ≤ b₁₁ := by rw [← hb₁₁_def]; positivity
  have hdetL_sq : L.det ^ 2 = a₀₀ * a₁₁ - a₀₁ ^ 2 := by
    rw [← ha₀₀_def, ← ha₀₁_def, ← ha₁₁_def]; simp [Matrix.det_fin_two]; ring
  have hdetR_sq : R.det ^ 2 = b₀₀ * b₁₁ - b₀₁ ^ 2 := by
    rw [← hb₀₀_def, ← hb₀₁_def, ← hb₁₁_def]; simp [Matrix.det_fin_two]; ring
  let p₀₀_fn (u : ℝ) : ℝ :=
    matBilin (L * critAu γ u * R) (mulVecL L (critVecA u)) (mulVecRT R (critVecB u))
  let p₁₁_fn (u : ℝ) : ℝ :=
    matBilin (L * critAu γ u * R) (vecPerp (mulVecL L (critVecA u)))
      (vecPerp (mulVecRT R (critVecB u)))
  let p₀₁_fn (u : ℝ) : ℝ :=
    matBilin (L * critAu γ u * R) (mulVecL L (critVecA u)) (vecPerp (mulVecRT R (critVecB u)))
  let p₁₀_fn (u : ℝ) : ℝ :=
    matBilin (L * critAu γ u * R) (vecPerp (mulVecL L (critVecA u))) (mulVecRT R (critVecB u))
  have hB1_zero : ∀ u : ℝ, 2 * c₁ * (p₀₁_fn u ^ 2 + p₁₀_fn u ^ 2) - c₂ * p₀₁_fn u * p₁₀_fn u = 0 := by
    intro u
    have hv : (2 * c₁ * (p₀₁_fn u ^ 2 + p₁₀_fn u ^ 2) - c₂ * p₀₁_fn u * p₁₀_fn u) +
        (6 * c₁ * p₀₀_fn u ^ 2 + 3 * c₂ * p₀₀_fn u * p₁₁_fn u + (2 * c₁ + c₃) * p₁₁_fn u ^ 2) = 0 :=
      hvan u
    linarith [hB1_nn (p₀₁_fn u) (p₁₀_fn u), hB2_nn (p₀₀_fn u) (p₁₁_fn u)]
  have hB2_zero : ∀ u : ℝ,
      6 * c₁ * p₀₀_fn u ^ 2 + 3 * c₂ * p₀₀_fn u * p₁₁_fn u + (2 * c₁ + c₃) * p₁₁_fn u ^ 2 = 0 := by
    intro u
    have hv : (2 * c₁ * (p₀₁_fn u ^ 2 + p₁₀_fn u ^ 2) - c₂ * p₀₁_fn u * p₁₀_fn u) +
        (6 * c₁ * p₀₀_fn u ^ 2 + 3 * c₂ * p₀₀_fn u * p₁₁_fn u + (2 * c₁ + c₃) * p₁₁_fn u ^ 2) = 0 :=
      hvan u
    linarith [hB1_nn (p₀₁_fn u) (p₁₀_fn u), hB2_nn (p₀₀_fn u) (p₁₁_fn u)]
  have hp11_eq : ∀ u : ℝ,
      p₁₁_fn u = (u ^ 2 + 1) ^ 2 * L.det * R.det * (3 * γ ^ 2 + 4 * γ + 4) := by
    intro u
    dsimp [p₁₁_fn]
    rw [matBilin_perp_perp_LR]
    simp only [matBilin, vecPerp, critAu, critVecA, critVecB, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hp01_eq : ∀ u : ℝ,
      p₀₁_fn u = -(1 / 2 : ℝ) * (u ^ 2 + 1) * (3 * γ ^ 2 + 4 * γ + 4) * R.det *
        ((a₀₀ - a₁₁) * (u ^ 2 - 1) - 4 * a₀₁ * u) := by
    intro u
    dsimp [p₀₁_fn]
    rw [matBilin_right_perp_LR, ha₀₀_def, ha₀₁_def, ha₁₁_def]
    simp only [critAu, critVecA, critVecB, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  have hp10_eq : ∀ u : ℝ,
      p₁₀_fn u = (1 / 2 : ℝ) * (u ^ 2 + 1) * (3 * γ ^ 2 + 4 * γ + 4) * L.det *
        ((b₀₀ - b₁₁) * (u ^ 2 - 1) - 4 * b₀₁ * u) := by
    intro u
    dsimp [p₁₀_fn]
    rw [matBilin_left_perp_LR, hb₀₀_def, hb₀₁_def, hb₁₁_def]
    simp only [critAu, critVecA, critVecB, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  obtain ⟨q₄, hq₄_def⟩ : ∃ x : ℝ, critQ4 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ = x := ⟨_, rfl⟩
  obtain ⟨q₃, hq₃_def⟩ : ∃ x : ℝ, critQ3 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ = x := ⟨_, rfl⟩
  obtain ⟨q₂, hq₂_def⟩ : ∃ x : ℝ, critQ2 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ = x := ⟨_, rfl⟩
  obtain ⟨q₁, hq₁_def⟩ : ∃ x : ℝ, critQ1 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ = x := ⟨_, rfl⟩
  obtain ⟨q₀, hq₀_def⟩ : ∃ x : ℝ, critQ0 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ = x := ⟨_, rfl⟩
  have hp00_eq : ∀ u : ℝ, p₀₀_fn u = q₄ * u ^ 4 + q₃ * u ^ 3 + q₂ * u ^ 2 + q₁ * u + q₀ := by
    intro u
    dsimp [p₀₀_fn]
    rw [matBilin_mul_LR, ha₀₀_def, ha₀₁_def, ha₁₁_def, hb₀₀_def, hb₀₁_def, hb₁₁_def]
    rw [← hq₄_def, ← hq₃_def, ← hq₂_def, ← hq₁_def, ← hq₀_def]
    simp only [critQ4, critQ3, critQ2, critQ1, critQ0, critAu, critVecA, critVecB,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  by_cases hc1_eq : c₁ = 0
  · refine ⟨0, le_rfl, ?_⟩
    intro X
    have hc2_eq : c₂ = 0 := by
      have h1 := hB1_nn 1 1
      have h2 := hB1_nn 1 (-1)
      rw [hc1_eq] at h1 h2
      linarith
    have hb20 := hB2_zero 0
    rw [hc1_eq, hc2_eq, hp11_eq 0] at hb20
    have hc3_dLR : c₃ * (L.det * R.det) ^ 2 = 0 := by
      have hsq_pos : 0 < (3 * γ ^ 2 + 4 * γ + 4) ^ 2 := sq_pos_of_pos h3g
      have hprod : (c₃ * (L.det * R.det) ^ 2) * (3 * γ ^ 2 + 4 * γ + 4) ^ 2 = 0 := by
        linear_combination hb20
      exact (mul_eq_zero.mp hprod).resolve_right (ne_of_gt hsq_pos)
    have hdet3 : (L * X * R).det = L.det * R.det * X.det := by
      rw [Matrix.det_mul, Matrix.det_mul]; ring
    simp only [isotropicQuartic, hc1_eq, hc2_eq, hdet3]
    linear_combination X.det ^ 2 * hc3_dLR
  have hc1_pos : 0 < c₁ := lt_of_le_of_ne hc1_nn (Ne.symm hc1_eq)
  have hB2_disc : 0 ≤ 2 * c₁ + c₃ - 3 * c₂ ^ 2 / (8 * c₁) := by
    have htest := hB2_nn (-c₂) (4 * c₁)
    have hid : 6 * c₁ * (-c₂) ^ 2 + 3 * c₂ * (-c₂) * (4 * c₁) + (2 * c₁ + c₃) * (4 * c₁) ^ 2 =
        (16 * c₁ ^ 2) * (2 * c₁ + c₃ - 3 * c₂ ^ 2 / (8 * c₁)) := by
      have hne : c₁ ≠ 0 := ne_of_gt hc1_pos
      field_simp; ring
    rw [hid] at htest
    exact nonneg_of_mul_nonneg_right htest (by positivity : (0 : ℝ) < 16 * c₁ ^ 2)
  have hp00_prop : ∀ u : ℝ, p₀₀_fn u = -(c₂ / (4 * c₁)) * p₁₁_fn u := by
    intro u
    have hz := hB2_zero u
    have hid : 6 * c₁ * p₀₀_fn u ^ 2 + 3 * c₂ * p₀₀_fn u * p₁₁_fn u +
        (2 * c₁ + c₃) * p₁₁_fn u ^ 2 =
        (6 * c₁) * (p₀₀_fn u + c₂ / (4 * c₁) * p₁₁_fn u) ^ 2 +
          (2 * c₁ + c₃ - 3 * c₂ ^ 2 / (8 * c₁)) * p₁₁_fn u ^ 2 := by
      have hne : c₁ ≠ 0 := ne_of_gt hc1_pos
      field_simp; ring
    rw [hid] at hz
    have hsq0 : (p₀₀_fn u + c₂ / (4 * c₁) * p₁₁_fn u) ^ 2 = 0 := by
      have hnn1 := mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * c₁)
        (sq_nonneg (p₀₀_fn u + c₂ / (4 * c₁) * p₁₁_fn u))
      have hnn2 := mul_nonneg hB2_disc (sq_nonneg (p₁₁_fn u))
      have hprod0 : (6 * c₁) * (p₀₀_fn u + c₂ / (4 * c₁) * p₁₁_fn u) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp hprod0).resolve_left (ne_of_gt (by positivity : (0 : ℝ) < 6 * c₁))
    linarith [sq_eq_zero_iff.mp hsq0]
  obtain ⟨κ, hκ_def⟩ : ∃ x : ℝ,
      x = -(c₂ / (4 * c₁)) * L.det * R.det * (3 * γ ^ 2 + 4 * γ + 4) := ⟨_, rfl⟩
  have hpoly_zero : ∀ u : ℝ,
      (q₄ - κ) * u ^ 4 + q₃ * u ^ 3 + (q₂ - 2 * κ) * u ^ 2 + q₁ * u + (q₀ - κ) = 0 := by
    intro u
    have hp := hp00_prop u
    rw [hp00_eq u, hp11_eq u] at hp
    have hκ : -(c₂ / (4 * c₁)) * ((u ^ 2 + 1) ^ 2 * L.det * R.det * (3 * γ ^ 2 + 4 * γ + 4)) =
        κ * u ^ 4 + 2 * κ * u ^ 2 + κ := by
      rw [hκ_def]; ring
    linarith
  obtain ⟨hq4, hq3, hq2, hq1, hq0⟩ := quartic_coeffs_zero_of_forall hpoly_zero
  by_cases hL0 : a₀₀ + a₁₁ = 0
  · refine ⟨0, le_rfl, ?_⟩
    intro X
    have hL_entries : L 0 0 = 0 ∧ L 1 0 = 0 ∧ L 0 1 = 0 ∧ L 1 1 = 0 := by
      have hsum_sq : L 0 0 ^ 2 + L 1 0 ^ 2 + (L 0 1 ^ 2 + L 1 1 ^ 2) = 0 := by rw [ha₀₀_def, ha₁₁_def]; exact hL0
      have s1 := sq_nonneg (L 0 0)
      have s2 := sq_nonneg (L 1 0)
      have s3 := sq_nonneg (L 0 1)
      have s4 := sq_nonneg (L 1 1)
      exact ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
        sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith)⟩
    have hLXR : L * X * R = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hL_entries.1, hL_entries.2.1,
          hL_entries.2.2.1, hL_entries.2.2.2]
    rw [hLXR]
    simp [isotropicQuartic, frobNormSq]
  by_cases hR0 : b₀₀ + b₁₁ = 0
  · refine ⟨0, le_rfl, ?_⟩
    intro X
    have hR_entries : R 0 0 = 0 ∧ R 0 1 = 0 ∧ R 1 0 = 0 ∧ R 1 1 = 0 := by
      have hsum_sq : R 0 0 ^ 2 + R 0 1 ^ 2 + (R 1 0 ^ 2 + R 1 1 ^ 2) = 0 := by rw [hb₀₀_def, hb₁₁_def]; exact hR0
      have s1 := sq_nonneg (R 0 0)
      have s2 := sq_nonneg (R 0 1)
      have s3 := sq_nonneg (R 1 0)
      have s4 := sq_nonneg (R 1 1)
      exact ⟨sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith),
        sq_eq_zero_iff.mp (by linarith), sq_eq_zero_iff.mp (by linarith)⟩
    have hLXR : L * X * R = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, hR_entries.1, hR_entries.2.1,
          hR_entries.2.2.1, hR_entries.2.2.2]
    rw [hLXR]
    simp [isotropicQuartic, frobNormSq]
  have ha_tr_pos : 0 < a₀₀ + a₁₁ :=
    lt_of_le_of_ne (add_nonneg ha₀₀_nn ha₁₁_nn) (Ne.symm hL0)
  have hb_tr_pos : 0 < b₀₀ + b₁₁ :=
    lt_of_le_of_ne (add_nonneg hb₀₀_nn hb₁₁_nn) (Ne.symm hR0)
  have he_diag : a₀₀ * b₁₁ = a₁₁ * b₀₀ := by
    have hsum : q₃ + q₁ = 2 * (4 + 4 * γ - γ ^ 2) * (a₀₀ * b₁₁ - a₁₁ * b₀₀) :=
      by rw [← hq₃_def, ← hq₁_def]; exact critQ3_add_Q1 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ
    rw [hq3, hq1, add_zero] at hsum
    have hne : 2 * (4 + 4 * γ - γ ^ 2) ≠ 0 := ne_of_gt (by linarith)
    linarith [(mul_eq_zero.mp hsum.symm).resolve_left hne]
  have he_off1 : a₀₀ * b₀₁ - a₁₁ * b₀₁ + a₀₁ * b₀₀ - a₀₁ * b₁₁ = 0 := by
    have hdiff : q₃ - q₁ = 8 * γ ^ 2 * (a₀₀ * b₀₁ - a₁₁ * b₀₁ + a₀₁ * b₀₀ - a₀₁ * b₁₁) :=
      by rw [← hq₃_def, ← hq₁_def]; exact critQ3_sub_Q1 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ
    rw [hq3, hq1, sub_zero] at hdiff
    have hne : 8 * γ ^ 2 ≠ 0 := ne_of_gt (mul_pos (by norm_num) (sq_pos_of_pos hγ0))
    exact (mul_eq_zero.mp hdiff.symm).resolve_left hne
  have he_off2 : a₀₀ * b₀₁ + a₁₁ * b₀₁ - a₀₁ * b₀₀ - a₀₁ * b₁₁ = 0 := by
    have hdiff : q₀ - q₄ =
        (4 + 4 * γ - γ ^ 2) * (a₀₀ * b₀₁ + a₁₁ * b₀₁ - a₀₁ * b₀₀ - a₀₁ * b₁₁) :=
      by rw [← hq₀_def, ← hq₄_def]; exact critQ0_sub_Q4 a₀₀ a₀₁ a₁₁ b₀₀ b₀₁ b₁₁ γ
    have h04 : q₀ - q₄ = 0 := by linarith
    rw [h04] at hdiff
    exact (mul_eq_zero.mp hdiff.symm).resolve_left (ne_of_gt h4mg)
  obtain ⟨μ, hμ_def⟩ : ∃ x : ℝ, x = (b₀₀ + b₁₁) / (a₀₀ + a₁₁) := ⟨_, rfl⟩
  have hμ_pos : 0 < μ := by rw [hμ_def]; exact div_pos hb_tr_pos ha_tr_pos
  have hb00_μ : b₀₀ = μ * a₀₀ := by
    rw [hμ_def]; have : a₀₀ + a₁₁ ≠ 0 := ne_of_gt ha_tr_pos; field_simp; linarith
  have hb11_μ : b₁₁ = μ * a₁₁ := by
    rw [hμ_def]; have : a₀₀ + a₁₁ ≠ 0 := ne_of_gt ha_tr_pos; field_simp; linarith
  have hb01_μ : b₀₁ = μ * a₀₁ := by
    rw [hμ_def]; have : a₀₀ + a₁₁ ≠ 0 := ne_of_gt ha_tr_pos; field_simp; linarith
  have hdLR_ne : L.det * R.det ≠ 0 := by
    intro hd0
    have hκ0 : κ = 0 := by
      rw [hκ_def]
      have : -(c₂ / (4 * c₁)) * L.det * R.det * (3 * γ ^ 2 + 4 * γ + 4) =
          -(c₂ / (4 * c₁)) * (L.det * R.det) * (3 * γ ^ 2 + 4 * γ + 4) := by ring
      rw [this, hd0]; ring
    have hadet0 : a₀₀ * a₁₁ - a₀₁ ^ 2 = 0 := by
      rcases mul_eq_zero.mp hd0 with hLd | hRd
      · linarith [hdetL_sq, sq_eq_zero_iff.mpr hLd]
      · have hbd0 : b₀₀ * b₁₁ - b₀₁ ^ 2 = 0 := by linarith [hdetR_sq, sq_eq_zero_iff.mpr hRd]
        rw [hb00_μ, hb11_μ, hb01_μ] at hbd0
        have hfac : μ ^ 2 * (a₀₀ * a₁₁ - a₀₁ ^ 2) = 0 := by linear_combination hbd0
        exact (mul_eq_zero.mp hfac).resolve_left (ne_of_gt (sq_pos_of_pos hμ_pos))
    have hsum04 : -(q₀ + q₄) = 2 * μ * γ ^ 2 * (a₀₀ - a₁₁) ^ 2 +
        2 * μ * (4 + 4 * γ - γ ^ 2) * (a₀₁ ^ 2 - a₀₀ * a₁₁) := by
      rw [← hq₀_def, ← hq₄_def]
      rw [hb00_μ, hb11_μ, hb01_μ]
      exact critQ04_mu a₀₀ a₀₁ a₁₁ μ γ
    have hq0_z : q₀ = 0 := by linarith
    have hq4_z : q₄ = 0 := by linarith
    have hq2_z : q₂ = 0 := by linarith
    rw [hq0_z, hq4_z] at hsum04
    have h2μγ_ne : 2 * μ * γ ^ 2 ≠ 0 :=
      ne_of_gt (mul_pos (mul_pos (by norm_num) hμ_pos) (sq_pos_of_pos hγ0))
    have ha_eq : a₀₀ = a₁₁ := by
      have hprod : (2 * μ * γ ^ 2) * (a₀₀ - a₁₁) ^ 2 = 0 := by
        linear_combination -hsum04 + 2 * μ * (4 + 4 * γ - γ ^ 2) * hadet0
      linarith [sq_eq_zero_iff.mp ((mul_eq_zero.mp hprod).resolve_left h2μγ_ne)]
    have hc2_id : q₂ = -16 * μ * γ ^ 2 * a₁₁ ^ 2 -
        2 * μ * (7 * γ ^ 2 + 4 * γ + 4) * (a₀₁ ^ 2 - a₁₁ ^ 2) := by
      rw [← hq₂_def, hb00_μ, hb11_μ, hb01_μ, ha_eq]
      exact critQ2_mu_diag a₁₁ a₀₁ μ γ
    rw [hq2_z] at hc2_id
    have ha11_0 : a₁₁ = 0 := by
      have hprod : (8 * (2 * μ * γ ^ 2)) * a₁₁ ^ 2 = 0 := by
        rw [ha_eq] at hadet0
        linear_combination hc2_id + 2 * μ * (7 * γ ^ 2 + 4 * γ + 4) * hadet0
      have hne16 : 8 * (2 * μ * γ ^ 2) ≠ 0 := mul_ne_zero (by norm_num) h2μγ_ne
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hprod).resolve_left hne16)
    linarith [ha_tr_pos, ha_eq, ha11_0]
  have hLd_ne : L.det ≠ 0 := left_ne_zero_of_mul hdLR_ne
  have hRd_ne : R.det ≠ 0 := right_ne_zero_of_mul hdLR_ne
  have hadet_pos : 0 < a₀₀ * a₁₁ - a₀₁ ^ 2 := by
    rw [← hdetL_sq]; exact sq_pos_of_ne_zero hLd_ne
  obtain ⟨σ, hσ_def⟩ : ∃ x : ℝ, x = R.det / (μ * L.det) := ⟨_, rfl⟩
  have hσ_sq : σ ^ 2 = 1 := by
    rw [hσ_def]
    have hR2 : R.det ^ 2 = (μ * L.det) ^ 2 := by
      rw [hdetR_sq, mul_pow, hdetL_sq, hb00_μ, hb11_μ, hb01_μ]; ring
    have hden_ne : (μ * L.det) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero (ne_of_gt hμ_pos) hLd_ne)
    rw [div_pow, hR2, div_self hden_ne]
  have hRd_σ : R.det = σ * μ * L.det := by
    rw [hσ_def]
    have hne : μ * L.det ≠ 0 := mul_ne_zero (ne_of_gt hμ_pos) hLd_ne
    field_simp
  have hp10_σ : ∀ u : ℝ, p₁₀_fn u = -σ * p₀₁_fn u := by
    intro u
    have hid : p₁₀_fn u - (-σ * p₀₁_fn u) =
        (1 - σ ^ 2) * ((1 / 2 : ℝ) * (u ^ 2 + 1) * (3 * γ ^ 2 + 4 * γ + 4) * μ * L.det *
          ((a₀₀ - a₁₁) * (u ^ 2 - 1) - 4 * a₀₁ * u)) := by
      rw [hp10_eq u, hp01_eq u, hb00_μ, hb11_μ, hb01_μ, hRd_σ]; ring
    have h1mσ : 1 - σ ^ 2 = 0 := by linarith [hσ_sq]
    rw [h1mσ, zero_mul] at hid
    linarith
  have h4c1_ne : 4 * c₁ + σ * c₂ ≠ 0 := by
    intro h4eq
    have hc2_σ : c₂ = -4 * σ * c₁ := by
      have : σ * (4 * c₁ + σ * c₂) = 4 * σ * c₁ + σ ^ 2 * c₂ := by ring
      rw [h4eq, hσ_sq] at this; linarith
    have hκ_val : κ = μ * (a₀₀ * a₁₁ - a₀₁ ^ 2) * (3 * γ ^ 2 + 4 * γ + 4) := by
      rw [hκ_def, hc2_σ, hRd_σ]
      have hne : c₁ ≠ 0 := ne_of_gt hc1_pos
      have h1 : -(-4 * σ * c₁ / (4 * c₁)) * L.det * (σ * μ * L.det) * (3 * γ ^ 2 + 4 * γ + 4) =
          σ ^ 2 * μ * L.det ^ 2 * (3 * γ ^ 2 + 4 * γ + 4) := by
        field_simp
      rw [h1, hσ_sq, hdetL_sq]; ring
    have hsum_neg : (q₀ + q₄) / 2 - κ =
        -γ ^ 2 * μ * ((a₀₀ - a₁₁) ^ 2 + 4 * (a₀₀ * a₁₁ - a₀₁ ^ 2)) := by
      rw [hκ_val]
      rw [← hq₀_def, ← hq₄_def]
      rw [hb00_μ, hb11_μ, hb01_μ]
      exact critQ04_half_sub_mu a₀₀ a₀₁ a₁₁ μ γ
    have h0lhs : (q₀ + q₄) / 2 - κ = 0 := by linarith
    rw [h0lhs] at hsum_neg
    have hpos_rhs : 0 < γ ^ 2 * μ * ((a₀₀ - a₁₁) ^ 2 + 4 * (a₀₀ * a₁₁ - a₀₁ ^ 2)) :=
      mul_pos (mul_pos (sq_pos_of_pos hγ0) hμ_pos)
        (by linarith [sq_nonneg (a₀₀ - a₁₁), hadet_pos])
    linarith
  have hp01_all0 : ∀ u : ℝ, p₀₁_fn u = 0 := by
    intro u
    have hb1u := hB1_zero u
    rw [hp10_σ u] at hb1u
    have hfac : 2 * c₁ * (p₀₁_fn u ^ 2 + (-σ * p₀₁_fn u) ^ 2) -
        c₂ * p₀₁_fn u * (-σ * p₀₁_fn u) =
        (2 * c₁ * (1 + σ ^ 2) + σ * c₂) * p₀₁_fn u ^ 2 := by ring
    rw [hfac, hσ_sq] at hb1u
    have hcoef_ne : 2 * c₁ * (1 + 1) + σ * c₂ ≠ 0 := by
      intro hc; apply h4c1_ne; linarith
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hb1u).resolve_left hcoef_ne)
  have ha_eq : a₀₀ = a₁₁ := by
    have h0 := hp01_all0 0
    rw [hp01_eq 0] at h0
    have hfac_ne : -(1 / 2 : ℝ) * (0 ^ 2 + 1) * (3 * γ ^ 2 + 4 * γ + 4) * R.det ≠ 0 :=
      mul_ne_zero (ne_of_lt (by linarith)) hRd_ne
    linarith [(mul_eq_zero.mp h0).resolve_left hfac_ne]
  have ha01_0 : a₀₁ = 0 := by
    have h1 := hp01_all0 1
    rw [hp01_eq 1, ha_eq] at h1
    have hfac_ne : -(1 / 2 : ℝ) * (1 ^ 2 + 1) * (3 * γ ^ 2 + 4 * γ + 4) * R.det ≠ 0 :=
      mul_ne_zero (ne_of_lt (by linarith)) hRd_ne
    linarith [(mul_eq_zero.mp h1).resolve_left hfac_ne]
  have ha00_pos : 0 < a₀₀ := by linarith [ha_tr_pos, ha_eq]
  have hb00_pos : 0 < b₀₀ := by rw [hb00_μ]; exact mul_pos hμ_pos ha00_pos
  have hb_eq : b₀₀ = b₁₁ := by rw [hb00_μ, hb11_μ, ha_eq]
  have hb01_0 : b₀₁ = 0 := by rw [hb01_μ, ha01_0, mul_zero]
  have hdLR_val : L.det * R.det = σ * a₀₀ * b₀₀ := by
    rw [hRd_σ, hb00_μ]
    have hL2 : L.det ^ 2 = a₀₀ ^ 2 := by rw [hdetL_sq, ha_eq, ha01_0]; ring
    linear_combination σ * μ * hL2
  have hp00_0 : p₀₀_fn 0 = a₀₀ * b₀₀ * (-γ ^ 2 + 4 * γ + 4) := by
    have h0q : p₀₀_fn 0 = q₀ := by rw [hp00_eq 0]; ring
    rw [h0q]
    rw [← hq₀_def]
    rw [← ha_eq, ha01_0, ← hb_eq, hb01_0]
    exact critQ0_iso a₀₀ b₀₀ γ
  have hp11_0 : p₁₁_fn 0 = σ * a₀₀ * b₀₀ * (3 * γ ^ 2 + 4 * γ + 4) := by
    rw [hp11_eq 0]
    have : (0 ^ 2 + 1 : ℝ) ^ 2 * L.det * R.det * (3 * γ ^ 2 + 4 * γ + 4) =
        (L.det * R.det) * (3 * γ ^ 2 + 4 * γ + 4) := by ring
    rw [this, hdLR_val]
  have hp11_0_ne : p₁₁_fn 0 ≠ 0 := by
    rw [hp11_0]
    have hσ_ne : σ ≠ 0 := by intro hs; rw [hs] at hσ_sq; norm_num at hσ_sq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hσ_ne (ne_of_gt ha00_pos)) (ne_of_gt hb00_pos))
      (ne_of_gt h3g)
  have hc3_rel : 2 * c₁ + c₃ = 3 * c₂ ^ 2 / (8 * c₁) := by
    have hB2_at0 := hB2_zero 0
    have hid : 6 * c₁ * p₀₀_fn 0 ^ 2 + 3 * c₂ * p₀₀_fn 0 * p₁₁_fn 0 +
        (2 * c₁ + c₃) * p₁₁_fn 0 ^ 2 =
        6 * c₁ * (p₀₀_fn 0 + c₂ / (4 * c₁) * p₁₁_fn 0) ^ 2 +
          (2 * c₁ + c₃ - 3 * c₂ ^ 2 / (8 * c₁)) * p₁₁_fn 0 ^ 2 := by
      have hne : c₁ ≠ 0 := ne_of_gt hc1_pos
      field_simp; ring
    rw [hid] at hB2_at0
    have hrem0 : (2 * c₁ + c₃ - 3 * c₂ ^ 2 / (8 * c₁)) * p₁₁_fn 0 ^ 2 = 0 := by
      have hnn1 := mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * c₁)
        (sq_nonneg (p₀₀_fn 0 + c₂ / (4 * c₁) * p₁₁_fn 0))
      have hnn2 := mul_nonneg hB2_disc (sq_nonneg (p₁₁_fn 0))
      linarith
    linarith [(mul_eq_zero.mp hrem0).resolve_right (pow_ne_zero 2 hp11_0_ne)]
  have hσc2_rel : σ * c₂ * (3 * γ ^ 2 + 4 * γ + 4) = 4 * c₁ * (γ ^ 2 - 4 * γ - 4) := by
    have hp0 := hp00_prop 0
    rw [hp00_0, hp11_0] at hp0
    have hne_ab : a₀₀ * b₀₀ ≠ 0 := mul_ne_zero (ne_of_gt ha00_pos) (ne_of_gt hb00_pos)
    have hne_c1 : c₁ ≠ 0 := ne_of_gt hc1_pos
    have hp0' : 4 * c₁ * (-γ ^ 2 + 4 * γ + 4) + σ * c₂ * (3 * γ ^ 2 + 4 * γ + 4) = 0 := by
      have hdiv : a₀₀ * b₀₀ * (4 * c₁ * (-γ ^ 2 + 4 * γ + 4) +
          σ * c₂ * (3 * γ ^ 2 + 4 * γ + 4)) =
          4 * c₁ * (a₀₀ * b₀₀ * (-γ ^ 2 + 4 * γ + 4) -
            (-(c₂ / (4 * c₁)) * (σ * a₀₀ * b₀₀ * (3 * γ ^ 2 + 4 * γ + 4)))) := by
        field_simp; ring
      have hzero : 4 * c₁ * (a₀₀ * b₀₀ * (-γ ^ 2 + 4 * γ + 4) -
          (-(c₂ / (4 * c₁)) * (σ * a₀₀ * b₀₀ * (3 * γ ^ 2 + 4 * γ + 4)))) = 0 := by
        rw [← hp0]; ring
      rw [hzero] at hdiv
      exact (mul_eq_zero.mp hdiv).resolve_left hne_ab
    linarith
  have h2mα_pos : 0 < 2 - α := by linarith
  obtain ⟨lam, hlam_def⟩ : ∃ x : ℝ, x = 4 * c₁ * (a₀₀ * b₀₀) ^ 2 / (2 - α) ^ 2 := ⟨_, rfl⟩
  refine ⟨lam, by rw [hlam_def]; positivity, ?_⟩
  intro X
  have hfrob_LXR : frobNormSq (L * X * R) = a₀₀ * b₀₀ * frobNormSq X := by
    have hL : ∀ Y : Mat2, frobNormSq (L * Y) = a₀₀ * frobNormSq Y := by
      intro Y
      have h0 : L 0 0 ^ 2 + L 1 0 ^ 2 = a₀₀ := ha₀₀_def
      have h1 : L 0 1 ^ 2 + L 1 1 ^ 2 = a₀₀ := ha₁₁_def.trans ha_eq.symm
      have h2 : L 0 0 * L 0 1 + L 1 0 * L 1 1 = 0 := ha₀₁_def.trans ha01_0
      simp only [frobNormSq, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (Y 0 0 ^ 2 + Y 0 1 ^ 2) * h0 + (Y 1 0 ^ 2 + Y 1 1 ^ 2) * h1 +
        2 * (Y 0 0 * Y 1 0 + Y 0 1 * Y 1 1) * h2
    have hR : ∀ Z : Mat2, frobNormSq (Z * R) = b₀₀ * frobNormSq Z := by
      intro Z
      have h0 : R 0 0 ^ 2 + R 0 1 ^ 2 = b₀₀ := hb₀₀_def
      have h1 : R 1 0 ^ 2 + R 1 1 ^ 2 = b₀₀ := hb₁₁_def.trans hb_eq.symm
      have h2 : R 0 0 * R 1 0 + R 0 1 * R 1 1 = 0 := hb₀₁_def.trans hb01_0
      simp only [frobNormSq, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination (Z 0 0 ^ 2 + Z 1 0 ^ 2) * h0 + (Z 0 1 ^ 2 + Z 1 1 ^ 2) * h1 +
        2 * (Z 0 0 * Z 0 1 + Z 1 0 * Z 1 1) * h2
    rw [hR (L * X), hL X]; ring
  have hdet_LXR : (L * X * R).det = σ * a₀₀ * b₀₀ * X.det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    have : L.det * X.det * R.det = (L.det * R.det) * X.det := by ring
    rw [this, hdLR_val]
  have h2mα_rel : 2 * (2 - α) * (γ + 2) = 3 * γ ^ 2 + 4 * γ + 4 := by
    linear_combination -hbd
  have hc2_match : σ * c₂ * (2 - α) = -4 * c₁ * (α + γ) := by
    have hgp2_ne : γ + 2 ≠ 0 := by linarith
    have hmul : (γ + 2) * (σ * c₂ * (2 - α) + 4 * c₁ * (α + γ)) = 0 := by
      linear_combination (1 / 2 : ℝ) * hσc2_rel +
        (σ * c₂ / 2) * h2mα_rel + 2 * c₁ * hbd
    linarith [(mul_eq_zero.mp hmul).resolve_left hgp2_ne]
  have hc3_match : c₃ * (2 - α) ^ 2 = 4 * c₁ * α * (α + 2 * γ) := by
    have hc1_ne : c₁ ≠ 0 := ne_of_gt hc1_pos
    have hc3_8 : 8 * c₁ * (2 * c₁ + c₃) = 3 * c₂ ^ 2 := by
      rw [hc3_rel]; field_simp
    have hsq_c2 : (σ * c₂ * (2 - α)) ^ 2 = (-4 * c₁ * (α + γ)) ^ 2 := by rw [hc2_match]
    have hmul : 8 * c₁ * (c₃ * (2 - α) ^ 2 - 4 * c₁ * α * (α + 2 * γ)) = 0 := by
      linear_combination (2 - α) ^ 2 * hc3_8 + 3 * hsq_c2 -
        3 * c₂ ^ 2 * (2 - α) ^ 2 * hσ_sq + 16 * c₁ ^ 2 * hbd
    have h8_ne : 8 * c₁ ≠ 0 := mul_ne_zero (by norm_num) hc1_ne
    linarith [(mul_eq_zero.mp hmul).resolve_left h8_ne]
  simp only [isotropicQuartic, anisoBoundaryIso, hfrob_LXR, hdet_LXR]
  rw [hlam_def]
  have h2m_ne : (2 - α) ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt h2mα_pos)
  have hscaled : (2 - α) ^ 2 * (c₁ * (a₀₀ * b₀₀ * frobNormSq X) ^ 2 +
      c₂ * (a₀₀ * b₀₀ * frobNormSq X) * (σ * a₀₀ * b₀₀ * X.det) +
      c₃ * (σ * a₀₀ * b₀₀ * X.det) ^ 2) =
      4 * c₁ * (a₀₀ * b₀₀) ^ 2 * ((2 - α) ^ 2 / 4 * frobNormSq X ^ 2 -
        (2 - α) * (α + γ) * frobNormSq X * X.det +
        α * (α + 2 * γ) * X.det ^ 2) := by
    linear_combination
      (a₀₀ * b₀₀) ^ 2 * (2 - α) * frobNormSq X * X.det * hc2_match +
      (a₀₀ * b₀₀) ^ 2 * X.det ^ 2 * hc3_match +
      c₃ * (a₀₀ * b₀₀) ^ 2 * (2 - α) ^ 2 * X.det ^ 2 * hσ_sq
  rw [div_mul_eq_mul_div, eq_div_iff h2m_ne, mul_comm _ ((2 - α) ^ 2)]
  linarith [hscaled]

/-- Cone Separation Theorem for Linear Matrix Pullbacks of Bi-Isotropic Quartics: for every
non-zero anisotropy `α ∈ (-1, 1) \ {0}`, the upper-boundary energy `anisoDM α (sharpGammaPlus α)`
cannot be written as any finite sum of linear matrix pullbacks `X ↦ L k * X * R k`
(`L k, R k ∈ ℝ^{2×2}`, singular or nonsingular) of rank-one convex `SO(2) × SO(2)`-invariant
homogeneous quartics plus a polyconvex function `g : ℝ^{2×2} → ℝ`. -/
theorem not_in_biGL2_isotropic_plus_polyconvex_cone_proof {α : ℝ} (hα : |α| < 1) (hα0 : α ≠ 0) :
    ¬ ∃ (m : ℕ) (c₁ c₂ c₃ : Fin m → ℝ) (L R : Fin m → Mat2) (g : Mat2 → ℝ),
      (∀ k : Fin m, RankOneConvex (isotropicQuartic (c₁ k) (c₂ k) (c₃ k))) ∧
      Polyconvex g ∧
      ∀ X : Mat2, anisoDM α (sharpGammaPlus α) X =
        (∑ k : Fin m, isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * X * R k)) + g X := by
  suffices hpos : ∀ {β : ℝ}, 0 < β → β < 1 →
      ¬ ∃ (m : ℕ) (c₁ c₂ c₃ : Fin m → ℝ) (L R : Fin m → Mat2) (g : Mat2 → ℝ),
        (∀ k : Fin m, RankOneConvex (isotropicQuartic (c₁ k) (c₂ k) (c₃ k))) ∧
        Polyconvex g ∧
        ∀ X : Mat2, anisoDM β (sharpGammaPlus β) X =
          (∑ k : Fin m, isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * X * R k)) + g X by
    rcases lt_trichotomy α 0 with hlt | rfl | hgt
    · rintro ⟨m, c₁, c₂, c₃, L, R, g, hq, hg, hdecomp⟩
      have hβ0 : 0 < -α := by linarith
      have hβ1 : -α < 1 := by rw [abs_of_neg hlt] at hα; exact hα
      have hsg : sharpGammaPlus (-α) = sharpGammaPlus α := by
        simp only [sharpGammaPlus, abs_neg, neg_sq]
      refine hpos hβ0 hβ1 ⟨m, c₁, c₂, c₃, fun k => L k * rot90, R,
        fun X => g (rot90 * X), hq, polyconvex_comp_rot90 hg, ?_⟩
      intro X
      rw [hsg, anisoDM_neg_alpha, hdecomp (rot90 * X)]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_assoc (L k) rot90 X]
    · exact False.elim (hα0 rfl)
    · have hα1 : α < 1 := by rw [abs_of_pos hgt] at hα; exact hα
      exact hpos hgt hα1
  intro β hβ0 hβ1 ⟨m, c₁, c₂, c₃, L, R, g, hq, hg, hdecomp⟩
  set γ : ℝ := sharpGammaPlus β
  obtain ⟨hgt_pc, hbd_abs⟩ :=
    one_sub_abs_lt_sharpGammaPlus (by rw [abs_of_pos hβ0]; exact hβ1 : |β| < 1)
  rw [abs_of_pos hβ0] at hgt_pc hbd_abs
  have hγ0 : 0 < γ := by dsimp [γ]; linarith
  have hvan_each : ∀ (k : Fin m) (u : ℝ),
      isoC2Orth (c₁ k) (c₂ k) (c₃ k) (L k * critAu γ u * R k)
        (mulVecL (L k) (critVecA u)) (mulVecRT (R k) (critVecB u)) = 0 := by
    intro k₀ u
    let c2_k (k : Fin m) : ℝ :=
      isoC2Orth (c₁ k) (c₂ k) (c₃ k) (L k * critAu γ u * R k)
        (mulVecL (L k) (critVecA u)) (mulVecRT (R k) (critVecB u))
    have hc2_nn : ∀ k : Fin m, 0 ≤ c2_k k := by
      intro k
      obtain ⟨_, hb1, hb2⟩ := isotropicQuartic_blocks_nonneg (hq k)
      dsimp [c2_k, isoC2Orth]
      linarith [hb1 (matBilin (L k * critAu γ u * R k) (mulVecL (L k) (critVecA u))
          (vecPerp (mulVecRT (R k) (critVecB u))))
        (matBilin (L k * critAu γ u * R k) (vecPerp (mulVecL (L k) (critVecA u)))
          (mulVecRT (R k) (critVecB u))),
        hb2 (matBilin (L k * critAu γ u * R k) (mulVecL (L k) (critVecA u))
          (mulVecRT (R k) (critVecB u)))
        (matBilin (L k * critAu γ u * R k) (vecPerp (mulVecL (L k) (critVecA u)))
          (vecPerp (mulVecRT (R k) (critVecB u))))]
    let d4_k (k : Fin m) : ℝ :=
      c₁ k * frobNormSq (rankOne (mulVecL (L k) (critVecA u)) (mulVecRT (R k) (critVecB u))) ^ 2
    have hsum_eps : ∀ ε : ℝ, 0 < ε →
        (∑ k : Fin m, c2_k k) * ε ^ 2 + (∑ k : Fin m, d4_k k) * ε ^ 4 ≤
          4 * (β - 2) ^ 2 * (u ^ 2 + 1) ^ 4 * ε ^ 4 := by
      intro ε hε
      let X0 := critAu γ u
      let Xp := X0 + ε • rankOne (critVecA u) (critVecB u)
      let Xm := X0 + (-ε) • rankOne (critVecA u) (critVecB u)
      have han := anisoDM_crit_even_diff hbd_abs u ε
      have hg_rc := (Polyconvex.rankOneConvex hg) X0 (critVecA u) (critVecB u)
      have hg_mid := hg_rc.2 (Set.mem_univ ε) (Set.mem_univ (-ε))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simp only [smul_eq_mul] at hg_mid
      have hmid0 : (1 / 2 : ℝ) * ε + (1 / 2 : ℝ) * (-ε) = 0 := by ring
      rw [hmid0, zero_smul, add_zero] at hg_mid
      have hfk : ∀ k : Fin m,
          (1 / 2 : ℝ) * (isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * Xp * R k) +
              isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * Xm * R k)) -
            isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * X0 * R k) =
          c2_k k * ε ^ 2 + d4_k k * ε ^ 4 := by
        intro k
        have hlin : ∀ t : ℝ, L k * (X0 + t • rankOne (critVecA u) (critVecB u)) * R k =
            L k * X0 * R k +
              t • rankOne (mulVecL (L k) (critVecA u)) (mulVecRT (R k) (critVecB u)) := by
          intro t
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, rankOne_comp_mul]
        dsimp [Xp, Xm, c2_k, d4_k, X0]
        rw [hlin ε, hlin (-ε)]
        exact isotropicQuartic_even_diff (c₁ k) (c₂ k) (c₃ k) (L k * critAu γ u * R k)
          (mulVecL (L k) (critVecA u)) (mulVecRT (R k) (critVecB u)) ε
      have htot : (1 / 2 : ℝ) * (anisoDM β γ Xp + anisoDM β γ Xm) - anisoDM β γ X0 =
          (∑ k : Fin m, (c2_k k * ε ^ 2 + d4_k k * ε ^ 4)) +
            ((1 / 2 : ℝ) * (g Xp + g Xm) - g X0) := by
        rw [hdecomp Xp, hdecomp Xm, hdecomp X0]
        have hsum_lin : (1 / 2 : ℝ) *
            (((∑ k : Fin m, isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * Xp * R k)) + g Xp) +
             ((∑ k : Fin m, isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * Xm * R k)) + g Xm)) -
            ((∑ k : Fin m, isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * X0 * R k)) + g X0) =
            (∑ k : Fin m, ((1 / 2 : ℝ) * (isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * Xp * R k) +
              isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * Xm * R k)) -
              isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * X0 * R k))) +
            ((1 / 2 : ℝ) * (g Xp + g Xm) - g X0) := by
          have halg : ∀ (S₁ S₂ S₀ g₁ g₂ g₀ : ℝ),
              (1 / 2 : ℝ) * ((S₁ + g₁) + (S₂ + g₂)) - (S₀ + g₀) =
                ((1 / 2 : ℝ) * (S₁ + S₂) - S₀) + ((1 / 2 : ℝ) * (g₁ + g₂) - g₀) := by
            intros; ring
          rw [halg, ← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_sub_distrib]
        rw [hsum_lin]
        congr 1
        exact Finset.sum_congr rfl fun k _ => hfk k
      have hdistrib : (∑ k : Fin m, (c2_k k * ε ^ 2 + d4_k k * ε ^ 4)) =
          (∑ k : Fin m, c2_k k) * ε ^ 2 + (∑ k : Fin m, d4_k k) * ε ^ 4 := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul]
      change (1 / 2 : ℝ) * (anisoDM β γ Xp + anisoDM β γ Xm) - anisoDM β γ X0 = _ at han
      change g X0 ≤ (1 / 2 : ℝ) * g Xp + (1 / 2 : ℝ) * g Xm at hg_mid
      linarith
    have hsum_zero : (∑ k : Fin m, c2_k k) = 0 := by
      have hsum_nn : 0 ≤ ∑ k : Fin m, c2_k k := Finset.sum_nonneg fun k _ => hc2_nn k
      by_contra hne
      have hgt0 : 0 < ∑ k : Fin m, c2_k k := lt_of_le_of_ne hsum_nn (Ne.symm hne)
      set M : ℝ := |4 * (β - 2) ^ 2 * (u ^ 2 + 1) ^ 4 - ∑ k : Fin m, d4_k k| + 1
      have hMp : 0 < M := by dsimp [M]; positivity
      set ε : ℝ := Real.sqrt ((∑ k : Fin m, c2_k k) / (2 * M))
      have hε : 0 < ε := Real.sqrt_pos.mpr (div_pos hgt0 (by positivity))
      have hε2 : ε ^ 2 = (∑ k : Fin m, c2_k k) / (2 * M) :=
        Real.sq_sqrt (le_of_lt (div_pos hgt0 (by positivity)))
      have hbd_e := hsum_eps ε hε
      have hle_M : 4 * (β - 2) ^ 2 * (u ^ 2 + 1) ^ 4 - (∑ k : Fin m, d4_k k) ≤ M := by
        dsimp [M]
        linarith [le_abs_self (4 * (β - 2) ^ 2 * (u ^ 2 + 1) ^ 4 - ∑ k : Fin m, d4_k k)]
      have hdiv_e2 : (∑ k : Fin m, c2_k k) ≤
          (4 * (β - 2) ^ 2 * (u ^ 2 + 1) ^ 4 - ∑ k : Fin m, d4_k k) * ε ^ 2 := by
        have h1 : 0 ≤ ((4 * (β - 2) ^ 2 * (u ^ 2 + 1) ^ 4 - ∑ k : Fin m, d4_k k) * ε ^ 2 -
            (∑ k : Fin m, c2_k k)) * ε ^ 2 := by linarith
        linarith [nonneg_of_mul_nonneg_left h1 (sq_pos_of_pos hε)]
      have hMe : M * ε ^ 2 = (∑ k : Fin m, c2_k k) / 2 := by
        rw [hε2]
        have hMne : M ≠ 0 := ne_of_gt hMp
        field_simp
      nlinarith [sq_pos_of_pos hε]
    have hk_le : c2_k k₀ ≤ ∑ k : Fin m, c2_k k :=
      Finset.single_le_sum (fun k _ => hc2_nn k) (Finset.mem_univ k₀)
    linarith [hc2_nn k₀]
  have hrig : ∀ k : Fin m, ∃ lam : ℝ, 0 ≤ lam ∧
      ∀ X : Mat2, isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * X * R k) =
        lam * anisoBoundaryIso β γ X := fun k =>
    isotropicQuartic_comp_eq_smul_boundaryIso (L k) (R k) hβ0 hβ1 hγ0 hbd_abs (hq k) (hvan_each k)
  choose lam hlam_nn hlam_eq using hrig
  set Λ : ℝ := ∑ k : Fin m, lam k
  have hg_eq : ∀ X : Mat2, g X = anisoDM β γ X - Λ * anisoBoundaryIso β γ X := by
    intro X
    have hd := hdecomp X
    have hsum_lam : (∑ k : Fin m, isotropicQuartic (c₁ k) (c₂ k) (c₃ k) (L k * X * R k)) =
        Λ * anisoBoundaryIso β γ X := by
      simp_rw [hlam_eq]
      rw [← Finset.sum_mul]
    linarith
  have hg_tf : ∀ X : Mat2, divTrace X = 0 → g X = (1 - Λ) * anisoDM β γ X := by
    intro X htf
    rw [hg_eq X, anisoDM_eq_anisoBoundaryIso_add_rem β γ X, htf]
    ring
  rcases lt_trichotomy Λ 1 with hlt1 | hΛ1 | hgt1
  · rcases hg with ⟨G, hG, hgG⟩
    have hg0 : G (0, 0) = 0 := by
      have h0 := hgG 0
      have hd0 : (0 : Mat2).det = 0 := by simp
      have htf0 : divTrace 0 = 0 := by simp [divTrace]
      have han0 : anisoDM β γ 0 = 0 := by simp [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq]
      rw [hd0, hg_tf 0 htf0, han0, mul_zero] at h0
      exact h0.symm
    have hG_pair : ∀ Z : Mat2, divTrace Z = 0 → G (0, Z.det) ≤ (1 - Λ) * anisoDM β γ Z := by
      intro Z htfZ
      have htf_neg : divTrace (-Z) = 0 := by
        simp only [divTrace, Matrix.neg_apply] at htfZ ⊢; linarith
      have han_ev : anisoDM β γ (-Z) = anisoDM β γ Z := by
        simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, Matrix.det_fin_two,
          Matrix.neg_apply]; ring
      have hdet_ev : (-Z).det = Z.det := by simp [Matrix.det_fin_two]
      have hmid := hG.2 (Set.mem_univ (Z, Z.det)) (Set.mem_univ (-Z, (-Z).det))
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have hpt : (1 / 2 : ℝ) • (Z, Z.det) + (1 / 2 : ℝ) • (-Z, (-Z).det) = (0, Z.det) := by
        rw [hdet_ev]
        refine Prod.ext ?_ ?_
        · ext i j; simp
        · simp; ring
      rw [hpt, ← hgG Z, ← hgG (-Z), hg_tf Z htfZ, hg_tf (-Z) htf_neg, han_ev] at hmid
      simp only [smul_eq_mul] at hmid
      linarith
    have hZp_tf : divTrace rot90 = 0 := by simp [divTrace, rot90]
    have hZp_det : rot90.det = 1 := by simp [rot90, Matrix.det_fin_two]
    have hZp_val : (1 - Λ) * anisoDM β γ rot90 < 0 := by
      have hfJ : anisoDM β γ rot90 = 4 * (1 - β) * (1 - β - γ) := by
        simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, rot90,
          Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]; ring
      rw [hfJ]
      have h1 : 0 < 1 - Λ := by linarith
      have h2 : 0 < 4 * (1 - β) := by linarith
      have h3 : 1 - β - γ < 0 := by linarith
      have h12 : 0 < (1 - Λ) * (4 * (1 - β)) := mul_pos h1 h2
      linarith [mul_neg_of_pos_of_neg h12 h3]
    set vJ : ℝ := (1 - Λ) * anisoDM β γ rot90
    set M : ℝ := |(1 - Λ) * 4 * (1 + γ)| + 1
    have hMp : 0 < M := by dsimp [M]; positivity
    set t : ℝ := Real.sqrt (-vJ / (2 * M))
    have ht : 0 < t := Real.sqrt_pos.mpr (div_pos (by dsimp [vJ]; linarith) (by positivity))
    have ht2 : t ^ 2 = -vJ / (2 * M) :=
      Real.sq_sqrt (le_of_lt (div_pos (by dsimp [vJ]; linarith) (by positivity)))
    have hZn_tf : divTrace (t • diagRefl) = 0 := by simp [divTrace, diagRefl]
    have hZn_det : (t • diagRefl).det = -(t ^ 2) := by
      simp [diagRefl, Matrix.det_fin_two]; ring
    have hZn_val : (1 - Λ) * anisoDM β γ (t • diagRefl) = (1 - Λ) * 4 * (1 + γ) * t ^ 4 := by
      simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, diagRefl,
        Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    set w₁ : ℝ := t ^ 2 / (1 + t ^ 2)
    set w₂ : ℝ := 1 / (1 + t ^ 2)
    have hcvx := hG.2 (Set.mem_univ ((0 : Mat2), rot90.det))
      (Set.mem_univ ((0 : Mat2), (t • diagRefl).det)) (by positivity : 0 ≤ w₁)
      (by positivity : 0 ≤ w₂) (by dsimp [w₁, w₂]; field_simp; ring)
    have hzero : w₁ • ((0 : Mat2), rot90.det) + w₂ • ((0 : Mat2), (t • diagRefl).det) = (0, 0) := by
      rw [hZp_det, hZn_det]
      refine Prod.ext (by simp) ?_
      dsimp [w₁, w₂]; simp; field_simp; ring
    rw [hzero, hg0] at hcvx
    simp only [smul_eq_mul] at hcvx
    have hle1 : 0 ≤ w₁ * vJ + w₂ * ((1 - Λ) * 4 * (1 + γ) * t ^ 4) := by
      have hp1 := hG_pair rot90 hZp_tf
      have hp2 := hG_pair (t • diagRefl) hZn_tf
      rw [hZn_val] at hp2
      dsimp [vJ]
      nlinarith [show 0 ≤ w₁ by positivity, show 0 ≤ w₂ by positivity]
    have hmul := mul_nonneg hle1 (by positivity : (0 : ℝ) ≤ 1 + t ^ 2)
    have hsimp : (w₁ * vJ + w₂ * ((1 - Λ) * 4 * (1 + γ) * t ^ 4)) * (1 + t ^ 2) =
        t ^ 2 * (vJ + (1 - Λ) * 4 * (1 + γ) * t ^ 2) := by
      dsimp [w₁, w₂]; field_simp
    rw [hsimp] at hmul
    have hinner : 0 ≤ vJ + (1 - Λ) * 4 * (1 + γ) * t ^ 2 :=
      nonneg_of_mul_nonneg_right hmul (sq_pos_of_pos ht)
    have hbdM : (1 - Λ) * 4 * (1 + γ) ≤ M := by
      dsimp [M]; linarith [le_abs_self ((1 - Λ) * 4 * (1 + γ))]
    have hMt2 : M * t ^ 2 = -vJ / 2 := by
      rw [ht2]
      have hMne : M ≠ 0 := ne_of_gt hMp
      field_simp
    nlinarith [sq_pos_of_pos ht, hZp_val]
  · have hg_rc := Polyconvex.rankOneConvex hg
    let A_st : Mat2 := !![(-4 : ℝ), -6; 6, 9]
    let a_st : Fin 2 → ℝ := ![3, -2]
    let b_st : Fin 2 → ℝ := ![3, 2]
    have hline := hg_rc A_st a_st b_st
    set r₄ : ℝ := 50 * β * (169 - 72 * β)
    set r₃ : ℝ := 1250 * β * (2 - γ)
    set r₂ : ℝ := 100 * β * (72 * β - 25 * γ - 119)
    set r₁ : ℝ := 1250 * β * (2 - γ)
    set r₀ : ℝ := 50 * β * (169 - 72 * β)
    have hexp : (fun t : ℝ => g (A_st + t • rankOne a_st b_st)) =
        (fun t : ℝ => r₄ * t ^ 4 + r₃ * t ^ 3 + r₂ * t ^ 2 + r₁ * t + r₀) := by
      ext t
      rw [hg_eq, hΛ1, one_mul, anisoDM_eq_anisoBoundaryIso_add_rem]
      simp only [A_st, a_st, b_st, rankOne, divTrace, curlSkew, shearNormSq,
        r₄, r₃, r₂, r₁, r₀, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hexp, quartic_convexOn_univ_iff] at hline
    have h0 := hline 0
    dsimp [r₂] at h0
    nlinarith [hβ0, hβ1, hγ0]
  · have hg_rc := Polyconvex.rankOneConvex hg
    let a₀ : Fin 2 → ℝ := ![-1, 1]
    let b₀ : Fin 2 → ℝ := ![1, 1]
    have hline := hg_rc 0 a₀ b₀
    have hmid := hline.2 (Set.mem_univ (1 : ℝ)) (Set.mem_univ (-1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, zero_add] at hmid
    have h0_comb : (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * (-1) = 0 := by ring
    rw [h0_comb, zero_smul] at hmid
    have htf_t : ∀ t : ℝ, divTrace (t • rankOne a₀ b₀) = 0 := by
      intro t
      simp only [divTrace, a₀, b₀, rankOne, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hg_0 : g 0 = 0 := by
      rw [hg_tf 0 (by simp [divTrace])]
      simp [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq]
    have hg_1 : g ((1 : ℝ) • rankOne a₀ b₀) = (1 - Λ) * 4 * (2 - β) ^ 2 := by
      rw [hg_tf _ (htf_t 1)]
      simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, a₀, b₀, rankOne,
        Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    have hg_m1 : g ((-1 : ℝ) • rankOne a₀ b₀) = (1 - Λ) * 4 * (2 - β) ^ 2 := by
      rw [hg_tf _ (htf_t (-1))]
      simp only [anisoDM, anisoQuad, divTrace, curlSkew, shearNormSq, a₀, b₀, rankOne,
        Matrix.det_fin_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      ring
    rw [hg_0, hg_1, hg_m1] at hmid
    have h2mb : 0 < (2 - β) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith

end TruthMines.Results.MorreyAnisotropicDM
