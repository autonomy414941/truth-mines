module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact finite-shift Hessian, asymmetric caustic inverse, and rational exponent ledger

This internal proof module machine-checks the algebraic identities and rational exponent/threshold
bookkeeping underlying the `CubicHeckeCriticalLineZeros` blueprint (`§§2–4` of `README.md`):

* **§2.1 Finite-shift Hessian & principal minor**: exact `5`-fold `(μ_i - 1)` factorization of
  `det(M J₀ M - J₀)`, negative-semidefinite sum-of-squares `(2, 3)` minor
  `-(4 / 81) ((μ₂ - μ₃)² + 3 (μ₁⁻¹ - 1)²) ≤ 0`, strict positivity of `∑ (μ_i - 1)² / μ_i` for
  nonzero trace-zero shifts `h₁ + h₂ + h₃ = 0`, and planar blow-down onto `Γ_{h,1}` at `μ₁ = 1`.
* **§3.2–§3.3 Fiber factorization & asymmetric caustic inverse `h^*(m)`**: exact fiber identity for
  `h₂ m₂ - h₃ m₃`, non-vanishing denominator factorization of `h₂ x₃ - h₃ x₂`, exact inverse
  `h^*(α̃ Γ_{h,1}(T)) = (h₁, h₂, h₃)` on `V₀ = {h₁ + h₂ + h₃ = 0}`, and dual torus phase
  `ν · h^*(m) = A_ν p₁^{1/3} S^{2/3} + B_ν U p₁^{1/3} S^{-1/3}`.
* **§3.3 & §4 Rational exponent and threshold ledger**: all `13` squared-sum terms (`≤ 971 / 196`,
  leaving a `5 / 196` buffer below `976 / 196 ↔ N^{122/147}`), scale-separation thresholds, and
  Claim 2's smooth Hardy first-moment exponent `195 / 196 < 1`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.CubicHeckeCriticalLineZeros.HessianCausticAndLedger

/-- `(i, j)`-entry of the core finite-shift Hessian matrix `M J₀ M - J₀`, where
`J₀ = (2 / 9) (2 𝟏 𝟏ᵀ - 3 I₃)` and `M = diag(μ₁, μ₂, μ₃)`. -/
def shiftedHessianDiag (μ : ℝ) : ℝ := -(2 / 9 : ℝ) * (μ ^ 2 - 1)

/-- Off-diagonal entry of `M J₀ M - J₀`. -/
def shiftedHessianOff (μa μb : ℝ) : ℝ := (4 / 9 : ℝ) * (μa * μb - 1)

/-- Exact `5`-fold `(μ_i - 1)` factorization of `det(M J₀ M - J₀)` under `μ₁ μ₂ μ₃ = 1`. -/
theorem det_shifted_hessian_core {μ₁ μ₂ μ₃ : ℝ}
    (h₁ : μ₁ ≠ 0) (h₂ : μ₂ ≠ 0) (h₃ : μ₃ ≠ 0) (hprod : μ₁ * μ₂ * μ₃ = 1) :
    let a11 := shiftedHessianDiag μ₁
    let a22 := shiftedHessianDiag μ₂
    let a33 := shiftedHessianDiag μ₃
    let a12 := shiftedHessianOff μ₁ μ₂
    let a13 := shiftedHessianOff μ₁ μ₃
    let a23 := shiftedHessianOff μ₂ μ₃
    a11 * (a22 * a33 - a23 ^ 2) - a12 * (a12 * a33 - a23 * a13) +
        a13 * (a12 * a23 - a22 * a13) =
      (8 / 243 : ℝ) * (μ₁ - 1) * (μ₂ - 1) * (μ₃ - 1) *
        ((μ₁ - 1) ^ 2 / μ₁ + (μ₂ - 1) ^ 2 / μ₂ + (μ₃ - 1) ^ 2 / μ₃) := by
  dsimp [shiftedHessianDiag, shiftedHessianOff]
  have hμ₃ : μ₃ = 1 / (μ₁ * μ₂) := by
    field_simp [h₁, h₂]
    linarith [hprod]
  subst hμ₃
  field_simp [h₁, h₂]
  ring

/-- Exact negative sum-of-squares factorization of the `(2, 3)` principal `2 × 2` minor of
`M J₀ M - J₀` under `μ₁ μ₂ μ₃ = 1`. -/
theorem minor23_shifted_hessian_core {μ₁ μ₂ μ₃ : ℝ} (hprod : μ₁ * μ₂ * μ₃ = 1) :
    shiftedHessianDiag μ₂ * shiftedHessianDiag μ₃ - (shiftedHessianOff μ₂ μ₃) ^ 2 =
      -(4 / 81 : ℝ) * ((μ₂ - μ₃) ^ 2 + 3 * (μ₁⁻¹ - 1) ^ 2) := by
  dsimp [shiftedHessianDiag, shiftedHessianOff]
  have h23 : μ₂ * μ₃ = μ₁⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    linarith [hprod]
  calc
    -(2 / 9 : ℝ) * (μ₂ ^ 2 - 1) * (-(2 / 9 : ℝ) * (μ₃ ^ 2 - 1)) -
        ((4 / 9 : ℝ) * (μ₂ * μ₃ - 1)) ^ 2
      = -(4 / 81 : ℝ) * ((μ₂ - μ₃) ^ 2 + 3 * (μ₂ * μ₃ - 1) ^ 2) := by
          ring
    _ = -(4 / 81 : ℝ) * ((μ₂ - μ₃) ^ 2 + 3 * (μ₁⁻¹ - 1) ^ 2) := by
          rw [h23]

/-- Non-positivity of the `(2, 3)` principal minor on `μ₁ μ₂ μ₃ = 1`. -/
theorem minor23_shifted_hessian_nonpos {μ₁ μ₂ μ₃ : ℝ} (hprod : μ₁ * μ₂ * μ₃ = 1) :
    shiftedHessianDiag μ₂ * shiftedHessianDiag μ₃ - (shiftedHessianOff μ₂ μ₃) ^ 2 ≤ 0 := by
  rw [minor23_shifted_hessian_core hprod]
  have hsq : 0 ≤ (μ₂ - μ₃) ^ 2 + 3 * (μ₁⁻¹ - 1) ^ 2 := by positivity
  linarith

/-- Nonzero trace-zero shifts `h₁ + h₂ + h₃ = 0` on `ℝ_{>0}³` satisfy
`∑_{i=1}^3 (μ_i - 1)² / μ_i > 0` (preventing simultaneous vanishing `μ₁ = μ₂ = μ₃ = 1`). -/
theorem trace_zero_shift_sum_sq_pos {x₁ x₂ x₃ h₁ h₂ h₃ r : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 < x₂) (hx₃ : 0 < x₃)
    (hy₁ : 0 < x₁ + h₁) (hy₂ : 0 < x₂ + h₂) (hy₃ : 0 < x₃ + h₃)
    (hr : 0 < r) (htr : h₁ + h₂ + h₃ = 0) (hne : h₁ ≠ 0 ∨ h₂ ≠ 0 ∨ h₃ ≠ 0) :
    let μ₁ := r * x₁ / (x₁ + h₁)
    let μ₂ := r * x₂ / (x₂ + h₂)
    let μ₃ := r * x₃ / (x₃ + h₃)
    0 < (μ₁ - 1) ^ 2 / μ₁ + (μ₂ - 1) ^ 2 / μ₂ + (μ₃ - 1) ^ 2 / μ₃ := by
  intro μ₁ μ₂ μ₃
  have hμ₁ : 0 < μ₁ := by positivity
  have hμ₂ : 0 < μ₂ := by positivity
  have hμ₃ : 0 < μ₃ := by positivity
  have ht₁ : 0 ≤ (μ₁ - 1) ^ 2 / μ₁ := by positivity
  have ht₂ : 0 ≤ (μ₂ - 1) ^ 2 / μ₂ := by positivity
  have ht₃ : 0 ≤ (μ₃ - 1) ^ 2 / μ₃ := by positivity
  by_contra hnot
  have hzero : (μ₁ - 1) ^ 2 / μ₁ + (μ₂ - 1) ^ 2 / μ₂ + (μ₃ - 1) ^ 2 / μ₃ = 0 := by
    linarith
  have heq₁ : μ₁ = 1 := by
    have h0 : (μ₁ - 1) ^ 2 / μ₁ = 0 := by linarith
    have hsq : (μ₁ - 1) ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right hμ₁.ne'
    linarith [sq_eq_zero_iff.mp hsq]
  have heq₂ : μ₂ = 1 := by
    have h0 : (μ₂ - 1) ^ 2 / μ₂ = 0 := by linarith
    have hsq : (μ₂ - 1) ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right hμ₂.ne'
    linarith [sq_eq_zero_iff.mp hsq]
  have heq₃ : μ₃ = 1 := by
    have h0 : (μ₃ - 1) ^ 2 / μ₃ = 0 := by linarith
    have hsq : (μ₃ - 1) ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right hμ₃.ne'
    linarith [sq_eq_zero_iff.mp hsq]
  have hh₁ : h₁ = (r - 1) * x₁ := by
    have := (div_eq_one_iff_eq hy₁.ne').mp heq₁
    linarith
  have hh₂ : h₂ = (r - 1) * x₂ := by
    have := (div_eq_one_iff_eq hy₂.ne').mp heq₂
    linarith
  have hh₃ : h₃ = (r - 1) * x₃ := by
    have := (div_eq_one_iff_eq hy₃.ne').mp heq₃
    linarith
  have hr1 : r = 1 := by
    have hsum : (r - 1) * (x₁ + x₂ + x₃) = 0 := by linarith
    rcases mul_eq_zero.mp hsum with hr0 | hx0
    · linarith
    · linarith
  have : h₁ = 0 ∧ h₂ = 0 ∧ h₃ = 0 := by
    subst hr1
    exact ⟨by linarith, by linarith, by linarith⟩
  rcases hne with h1 | h2 | h3
  · exact h1 this.1
  · exact h2 this.2.1
  · exact h3 this.2.2

/-- Planar blow-down identity on the caustic sheet `S_{h,1} = {μ₁ = 1}` (`P = ((x₁+h₁)(x₂+h₂)(x₃+h₃))^{1/3}`,
`Q = (x₁ x₂ x₃)^{1/3}`, `T = Q / x₁`): the `3`D gradient `G_h(x)` collapses onto the `1`D planar curve
`((2 / 3) h₁ T², (2 / 3) h₃ T⁻¹, (2 / 3) h₂ T⁻¹)`. -/
theorem caustic_gradient_blowdown {x₁ x₂ x₃ h₁ h₂ h₃ P Q : ℝ}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hy₁ : x₁ + h₁ ≠ 0) (hy₂ : x₂ + h₂ ≠ 0) (hy₃ : x₃ + h₃ ≠ 0)
    (hQ : Q ≠ 0)
    (hP3 : P ^ 3 = (x₁ + h₁) * (x₂ + h₂) * (x₃ + h₃))
    (hQ3 : Q ^ 3 = x₁ * x₂ * x₃)
    (hμ₁ : P * x₁ = Q * (x₁ + h₁)) :
    let T := Q / x₁
    (2 / 3 : ℝ) * (P ^ 2 / (x₁ + h₁) - Q ^ 2 / x₁) = (2 / 3 : ℝ) * h₁ * T ^ 2 ∧
      (2 / 3 : ℝ) * (P ^ 2 / (x₂ + h₂) - Q ^ 2 / x₂) = (2 / 3 : ℝ) * h₃ * T⁻¹ ∧
      (2 / 3 : ℝ) * (P ^ 2 / (x₃ + h₃) - Q ^ 2 / x₃) = (2 / 3 : ℝ) * h₂ * T⁻¹ := by
  intro T
  have hPT : P = T * (x₁ + h₁) := by
    dsimp [T]
    field_simp [hx₁]
    linarith [hμ₁]
  have hQT : Q = T * x₁ := by
    dsimp [T]
    field_simp [hx₁]
  have hT : T ≠ 0 := div_ne_zero hQ hx₁
  have hP2_y2' : P ^ 2 / (x₂ + h₂) = (x₃ + h₃) / T := by
    have hmul : (P ^ 2 * T) * (x₁ + h₁) = ((x₂ + h₂) * (x₃ + h₃)) * (x₁ + h₁) := by
      calc
        (P ^ 2 * T) * (x₁ + h₁) = P ^ 3 := by rw [show P ^ 2 * T * (x₁ + h₁) = P ^ 2 * (T * (x₁ + h₁)) by ring, ← hPT]; ring
        _ = (x₁ + h₁) * (x₂ + h₂) * (x₃ + h₃) := hP3
        _ = ((x₂ + h₂) * (x₃ + h₃)) * (x₁ + h₁) := by ring
    have hcancel := mul_right_cancel₀ hy₁ hmul
    field_simp [hy₂, hT]
    linarith [hcancel]
  have hP2_y3 : P ^ 2 / (x₃ + h₃) = (x₂ + h₂) / T := by
    have hmul : (P ^ 2 * T) * (x₁ + h₁) = ((x₃ + h₃) * (x₂ + h₂)) * (x₁ + h₁) := by
      calc
        (P ^ 2 * T) * (x₁ + h₁) = P ^ 3 := by rw [show P ^ 2 * T * (x₁ + h₁) = P ^ 2 * (T * (x₁ + h₁)) by ring, ← hPT]; ring
        _ = (x₁ + h₁) * (x₂ + h₂) * (x₃ + h₃) := hP3
        _ = ((x₃ + h₃) * (x₂ + h₂)) * (x₁ + h₁) := by ring
    have hcancel := mul_right_cancel₀ hy₁ hmul
    field_simp [hy₃, hT]
    linarith [hcancel]
  have hQ2_x2 : Q ^ 2 / x₂ = x₃ / T := by
    have hmul : (Q ^ 2 * T) * x₁ = (x₂ * x₃) * x₁ := by
      calc
        (Q ^ 2 * T) * x₁ = Q ^ 3 := by rw [show Q ^ 2 * T * x₁ = Q ^ 2 * (T * x₁) by ring, ← hQT]; ring
        _ = x₁ * x₂ * x₃ := hQ3
        _ = (x₂ * x₃) * x₁ := by ring
    have hcancel := mul_right_cancel₀ hx₁ hmul
    field_simp [hx₂, hT]
    linarith [hcancel]
  have hQ2_x3 : Q ^ 2 / x₃ = x₂ / T := by
    have hmul : (Q ^ 2 * T) * x₁ = (x₃ * x₂) * x₁ := by
      calc
        (Q ^ 2 * T) * x₁ = Q ^ 3 := by rw [show Q ^ 2 * T * x₁ = Q ^ 2 * (T * x₁) by ring, ← hQT]; ring
        _ = x₁ * x₂ * x₃ := hQ3
        _ = (x₃ * x₂) * x₁ := by ring
    have hcancel := mul_right_cancel₀ hx₁ hmul
    field_simp [hx₃, hT]
    linarith [hcancel]
  refine ⟨?_, ?_, ?_⟩
  · rw [hPT, hQT]
    field_simp [hy₁, hx₁]
    ring
  · rw [hP2_y2', hQ2_x2]
    field_simp [hT]
    ring
  · rw [hP2_y3, hQ2_x3]
    field_simp [hT]
    ring

/-- General off-caustic fiber factorization (§3.2): along any transverse stationary fiber
`m₂ = (2 α̃ / 3)(P² / (x₂ + h₂) - Q² / x₂)`, `m₃ = (2 α̃ / 3)(P² / (x₃ + h₃) - Q² / x₃)`,
`h₂ m₂ - h₃ m₃` factors identically through `1 - μ₁` and `h₂ x₃ - h₃ x₂`. -/
theorem caustic_fiber_cross_identity {x₁ x₂ x₃ h₁ h₂ h₃ P Q αt : ℝ}
    (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hx₃ : x₃ ≠ 0)
    (hy₁ : x₁ + h₁ ≠ 0) (hy₂ : x₂ + h₂ ≠ 0) (hy₃ : x₃ + h₃ ≠ 0)
    (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hP3 : P ^ 3 = (x₁ + h₁) * (x₂ + h₂) * (x₃ + h₃))
    (hQ3 : Q ^ 3 = x₁ * x₂ * x₃) :
    let T := Q / x₁
    let μ₁ := (P / Q) * (x₁ / (x₁ + h₁))
    let m₂ := (2 * αt / 3) * (P ^ 2 / (x₂ + h₂) - Q ^ 2 / x₂)
    let m₃ := (2 * αt / 3) * (P ^ 2 / (x₃ + h₃) - Q ^ 2 / x₃)
    h₂ * m₂ - h₃ * m₃ = 2 * αt * (1 - μ₁) * (h₂ * x₃ - h₃ * x₂) / (3 * T * μ₁) := by
  intro T μ₁ m₂ m₃
  have hT : T ≠ 0 := div_ne_zero hQ hx₁
  have hμ₁ : μ₁ ≠ 0 := mul_ne_zero (div_ne_zero hP hQ) (div_ne_zero hx₁ hy₁)
  have hPT : P = μ₁ * T * (x₁ + h₁) := by
    dsimp [μ₁, T]
    field_simp [hQ, hx₁, hy₁]
  have hQT : Q = T * x₁ := by
    dsimp [T]
    field_simp [hx₁]
  have hP2_y2 : P ^ 2 / (x₂ + h₂) = (x₃ + h₃) / (μ₁ * T) := by
    have hmul : (P ^ 2 * (μ₁ * T)) * (x₁ + h₁) = ((x₂ + h₂) * (x₃ + h₃)) * (x₁ + h₁) := by
      calc
        (P ^ 2 * (μ₁ * T)) * (x₁ + h₁) = P ^ 3 := by
          rw [show (P ^ 2 * (μ₁ * T)) * (x₁ + h₁) = P ^ 2 * (μ₁ * T * (x₁ + h₁)) by ring, ← hPT]
          ring
        _ = (x₁ + h₁) * (x₂ + h₂) * (x₃ + h₃) := hP3
        _ = ((x₂ + h₂) * (x₃ + h₃)) * (x₁ + h₁) := by ring
    have hcancel := mul_right_cancel₀ hy₁ hmul
    field_simp [hy₂, hμ₁, hT]
    linarith [hcancel]
  have hP2_y3 : P ^ 2 / (x₃ + h₃) = (x₂ + h₂) / (μ₁ * T) := by
    have hmul : (P ^ 2 * (μ₁ * T)) * (x₁ + h₁) = ((x₃ + h₃) * (x₂ + h₂)) * (x₁ + h₁) := by
      calc
        (P ^ 2 * (μ₁ * T)) * (x₁ + h₁) = P ^ 3 := by
          rw [show (P ^ 2 * (μ₁ * T)) * (x₁ + h₁) = P ^ 2 * (μ₁ * T * (x₁ + h₁)) by ring, ← hPT]
          ring
        _ = (x₁ + h₁) * (x₂ + h₂) * (x₃ + h₃) := hP3
        _ = ((x₃ + h₃) * (x₂ + h₂)) * (x₁ + h₁) := by ring
    have hcancel := mul_right_cancel₀ hy₁ hmul
    field_simp [hy₃, hμ₁, hT]
    linarith [hcancel]
  have hQ2_x2 : Q ^ 2 / x₂ = x₃ / T := by
    have hmul : (Q ^ 2 * T) * x₁ = (x₂ * x₃) * x₁ := by
      calc
        (Q ^ 2 * T) * x₁ = Q ^ 3 := by rw [show (Q ^ 2 * T) * x₁ = Q ^ 2 * (T * x₁) by ring, ← hQT]; ring
        _ = x₁ * x₂ * x₃ := hQ3
        _ = (x₂ * x₃) * x₁ := by ring
    have hcancel := mul_right_cancel₀ hx₁ hmul
    field_simp [hx₂, hT]
    linarith [hcancel]
  have hQ2_x3 : Q ^ 2 / x₃ = x₂ / T := by
    have hmul : (Q ^ 2 * T) * x₁ = (x₃ * x₂) * x₁ := by
      calc
        (Q ^ 2 * T) * x₁ = Q ^ 3 := by rw [show (Q ^ 2 * T) * x₁ = Q ^ 2 * (T * x₁) by ring, ← hQT]; ring
        _ = x₁ * x₂ * x₃ := hQ3
        _ = (x₃ * x₂) * x₁ := by ring
    have hcancel := mul_right_cancel₀ hx₁ hmul
    field_simp [hx₃, hT]
    linarith [hcancel]
  dsimp [m₂, m₃]
  rw [hP2_y2, hP2_y3, hQ2_x2, hQ2_x3]
  field_simp [hμ₁, hT]
  ring

/-- Non-vanishing denominator identity (§3.2): `h₂ x₃ - h₃ x₂ = -(x₃ (x₂ + h₂) / μ₃) (μ₂ - μ₃)`. -/
theorem caustic_cross_denom_identity {x₂ x₃ h₂ h₃ r : ℝ}
    (hx₃ : x₃ ≠ 0) (hy₂ : x₂ + h₂ ≠ 0) (hy₃ : x₃ + h₃ ≠ 0) (hr : r ≠ 0) :
    let μ₂ := r * x₂ / (x₂ + h₂)
    let μ₃ := r * x₃ / (x₃ + h₃)
    h₂ * x₃ - h₃ * x₂ = -(x₃ * (x₂ + h₂) / μ₃) * (μ₂ - μ₃) := by
  intro μ₂ μ₃
  have hμ₃ : μ₃ ≠ 0 := div_ne_zero (mul_ne_zero hr hx₃) hy₃
  dsimp [μ₂, μ₃]
  field_simp [hx₃, hy₂, hy₃, hr]
  ring

/-- Asymmetric-lattice caustic reconstruction map `h^*(p₁, S, U)` in transformed dual coordinates
`(p₁, S, U) = (-m₁, m₂ + m₃, m₃ - m₂)`. -/
def causticInverse (αt p₁ S U : ℝ) : ℝ × ℝ × ℝ :=
  let T₀ := (p₁ / S) ^ ((1 : ℝ) / 3)
  ((3 / (2 * αt)) * (-p₁ * T₀ ^ (-2 : ℤ)),
   (3 / (2 * αt)) * (((S + U) / 2) * T₀),
   (3 / (2 * αt)) * (((S - U) / 2) * T₀))

/-- `causticInverse` always lands in the trace-zero hyperplane `V₀ = {v₁ + v₂ + v₃ = 0}` for all
`p₁ > 0`, `S > 0`, `U ∈ ℝ`, and `α̃ ≠ 0`. -/
theorem caustic_inverse_trace_zero {αt p₁ S U : ℝ} (hp₁ : 0 < p₁) (hS : 0 < S) :
    let h := causticInverse αt p₁ S U
    h.1 + h.2.1 + h.2.2 = 0 := by
  dsimp [causticInverse]
  set T₀ : ℝ := (p₁ / S) ^ ((1 : ℝ) / 3)
  have hT₀_pos : 0 < T₀ := Real.rpow_pos_of_pos (div_pos hp₁ hS) _
  have hT₀3 : T₀ ^ 3 = p₁ / S := by
    dsimp [T₀]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hp₁ hS).le]
    norm_num
  have hp1_eq : p₁ = S * T₀ ^ 3 := by
    field_simp [hS.ne'] at hT₀3 ⊢
    linarith
  rw [zpow_neg, zpow_two, hp1_eq]
  field_simp [hT₀_pos.ne']
  ring

/-- Exact caustic reconstruction on `α̃ Γ_{h,1}(T)` for any trace-zero shift `h₁ + h₂ + h₃ = 0`
with `h₁ < 0`, `α̃ > 0`, and `T > 0` (covering asymmetric ideal lattices `(S + U)/2 ↔ h₂`,
`(S - U)/2 ↔ h₃`). -/
theorem caustic_inverse_exact {αt h₁ h₂ h₃ T : ℝ}
    (hα : 0 < αt) (hh₁ : h₁ < 0) (htr : h₁ + h₂ + h₃ = 0) (hT : 0 < T) :
    let m₁ := (2 * αt / 3) * h₁ * T ^ 2
    let m₂ := (2 * αt / 3) * h₃ * T⁻¹
    let m₃ := (2 * αt / 3) * h₂ * T⁻¹
    let p₁ := -m₁
    let S := m₂ + m₃
    let U := m₃ - m₂
    causticInverse αt p₁ S U = (h₁, h₂, h₃) := by
  dsimp [causticInverse]
  have hnh₁ : 0 < -h₁ := neg_pos.mpr hh₁
  have hS_eq : (2 * αt / 3) * h₃ * T⁻¹ + (2 * αt / 3) * h₂ * T⁻¹ =
      (2 * αt / 3) * (-h₁) * T⁻¹ := by
    have : h₂ + h₃ = -h₁ := by linarith
    calc
      (2 * αt / 3) * h₃ * T⁻¹ + (2 * αt / 3) * h₂ * T⁻¹ =
          (2 * αt / 3) * (h₂ + h₃) * T⁻¹ := by ring
      _ = (2 * αt / 3) * (-h₁) * T⁻¹ := by rw [this]
  have hdiv : -((2 * αt / 3) * h₁ * T ^ 2) /
      ((2 * αt / 3) * h₃ * T⁻¹ + (2 * αt / 3) * h₂ * T⁻¹) = T ^ 3 := by
    rw [hS_eq]
    field_simp [hα.ne', hh₁.ne, hnh₁.ne', hT.ne']
  have hT₀ : (T ^ 3) ^ ((1 : ℝ) / 3) = T := by
    rw [← Real.rpow_natCast T 3, ← Real.rpow_mul hT.le]
    norm_num
  rw [hdiv, hT₀, zpow_neg, zpow_two]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · field_simp [hα.ne', hT.ne']
  · field_simp [hα.ne', hT.ne']; ring
  · field_simp [hα.ne', hT.ne']; ring

/-- Exact dual torus phase identity `ν · h^*(p₁, S, U) = A_ν p₁^{1/3} S^{2/3} + B_ν U p₁^{1/3} S^{-1/3}`
for `ν ∈ V₀` (`ν₁ + ν₂ + ν₃ = 0`), with `A_ν = -9 ν₁ / (4 α̃)` and `B_ν = 3 (ν₂ - ν₃) / (4 α̃)`. -/
theorem caustic_dual_phase_exact {αt ν₁ ν₂ ν₃ p₁ S U : ℝ}
    (hα : αt ≠ 0) (hν : ν₁ + ν₂ + ν₃ = 0) (hp₁ : 0 < p₁) (hS : 0 < S) :
    let h := causticInverse αt p₁ S U
    ν₁ * h.1 + ν₂ * h.2.1 + ν₃ * h.2.2 =
      (-(9 * ν₁) / (4 * αt)) * p₁ ^ ((1 : ℝ) / 3) * S ^ ((2 : ℝ) / 3) +
        (3 * (ν₂ - ν₃) / (4 * αt)) * U * p₁ ^ ((1 : ℝ) / 3) * S ^ (-(1 : ℝ) / 3) := by
  dsimp [causticInverse]
  have hp1_3 : 0 < p₁ ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hp₁ _
  have hS_3 : 0 < S ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hS _
  have hdiv_rpow : (p₁ / S) ^ ((1 : ℝ) / 3) =
      p₁ ^ ((1 : ℝ) / 3) / S ^ ((1 : ℝ) / 3) :=
    Real.div_rpow hp₁.le hS.le _
  have hp1_cube : p₁ = (p₁ ^ ((1 : ℝ) / 3)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp₁.le]
    norm_num
  have hS_cube : S = (S ^ ((1 : ℝ) / 3)) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS.le]
    norm_num
  have hS_23 : S ^ ((2 : ℝ) / 3) = (S ^ ((1 : ℝ) / 3)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hS.le]
    norm_num
  have hS_m13 : S ^ (-(1 : ℝ) / 3) = (S ^ ((1 : ℝ) / 3))⁻¹ := by
    rw [show (-(1 : ℝ) / 3) = -((1 : ℝ) / 3) by ring, Real.rpow_neg hS.le]
  have hν₃ : ν₃ = -ν₁ - ν₂ := by linarith
  rw [hdiv_rpow, zpow_neg, zpow_two, hS_23, hS_m13, hν₃]
  set a := p₁ ^ ((1 : ℝ) / 3)
  set b := S ^ ((1 : ℝ) / 3)
  have hp1_a : p₁ = a ^ 3 := hp1_cube
  have hS_b : S = b ^ 3 := hS_cube
  rw [hp1_a, hS_b]
  field_simp [hα, hp1_3.ne', hS_3.ne']
  ring

/-- Complete rational exponent and scale-threshold ledger for `CubicHeckeCriticalLineZeros`
(`§§3.1–3.3` and `§4` of `README.md`), verified over `ℚ` under
`(H₀, H_*, η, η₁, K₀, δ_h) = (57 / 98, 54 / 98, 7 / 98, 9 / 196, 53 / 98, -5 / 196)`. -/
theorem ledger_exponents_and_thresholds :
    let eH0 : ℚ := 57 / 98
    let eHstar : ℚ := 54 / 98
    let eEta : ℚ := 7 / 98
    let eEta1 : ℚ := 9 / 196
    let eK0 : ℚ := 53 / 98
    let eDeltaH : ℚ := eEta1 - eEta
    let eTargetSqX : ℚ := 971 / 196
    let eStatedSqX : ℚ := 976 / 196
    let eWeylSqX : ℚ := 5
    -- 1. Scale-separation and uniqueness thresholds:
    (eK0 - 1 = -45 / 98 ∧ eK0 - 1 < 0) ∧
    (eK0 - 2 = -143 / 98 ∧ eK0 - 2 < 0) ∧
    ((-1 / 2 - eH0 / 2) - (-eH0 - eEta) = -27 / 196 ∧ -27 / 196 < (0 : ℚ)) ∧
    (eDeltaH = -5 / 196 ∧ eDeltaH < 0) ∧
    (eHstar - eEta1 = 99 / 196 ∧ (0 : ℚ) < 99 / 196) ∧
    -- 2. All 13 squared-sum ledger terms in |S(X)|² ≤ X^{971/196} (5/196 buffer below 976/196):
    (2 * (3 - eK0) = 964 / 196 ∧ 2 * (3 - eK0) ≤ eTargetSqX) ∧
    (6 - 2 * eH0 = 948 / 196 ∧ 6 - 2 * eH0 ≤ eTargetSqX) ∧
    (11 / 2 + eHstar - 2 * eH0 = 958 / 196 ∧ 11 / 2 + eHstar - 2 * eH0 ≤ eTargetSqX) ∧
    (5 + 2 * eHstar - 2 * eH0 = 968 / 196 ∧ 5 + 2 * eHstar - 2 * eH0 ≤ eTargetSqX) ∧
    (5 - eEta1 = 971 / 196 ∧ 5 - eEta1 ≤ eTargetSqX) ∧
    (11 / 2 - eH0 - eEta1 = 955 / 196 ∧ 11 / 2 - eH0 - eEta1 ≤ eTargetSqX) ∧
    (11 / 2 - eH0 = 964 / 196 ∧ 11 / 2 - eH0 ≤ eTargetSqX) ∧
    (7 / 2 + (5 / 2) * eH0 = 971 / 196 ∧ 7 / 2 + (5 / 2) * eH0 ≤ eTargetSqX) ∧
    (9 / 2 - eH0 / 2 = 825 / 196 ∧ 9 / 2 - eH0 / 2 ≤ eTargetSqX) ∧
    (11 / 2 + eEta / 2 - eH0 = 971 / 196 ∧ 11 / 2 + eEta / 2 - eH0 ≤ eTargetSqX) ∧
    (5 + 2 * eDeltaH = 970 / 196 ∧ 5 + 2 * eDeltaH ≤ eTargetSqX) ∧
    (5 - (5 / 2) * eDeltaH - eH0 / 2 = 1871 / 392 ∧ 5 - (5 / 2) * eDeltaH - eH0 / 2 ≤ eTargetSqX) ∧
    (5 - 2 * eDeltaH - eH0 = 876 / 196 ∧ 5 - 2 * eDeltaH - eH0 ≤ eTargetSqX) ∧
    -- 3. Public Claim 1 & Claim 2 exponents and 5/196 buffer:
    (eStatedSqX - eTargetSqX = 5 / 196) ∧
    (eStatedSqX / 6 = 122 / 147 ∧ (122 / 147 : ℚ) = 5 / 6 - 1 / 294 ∧ eStatedSqX < eWeylSqX) ∧
    (-1 / 4 + (3 / 2) * (122 / 147 : ℚ) = 195 / 196 ∧ (195 / 196 : ℚ) < 1) := by
  dsimp
  norm_num

end TruthMines.Results.CubicHeckeCriticalLineZeros.HessianCausticAndLedger
