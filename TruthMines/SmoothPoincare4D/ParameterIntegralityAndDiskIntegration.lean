/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TruthMines.SmoothPoincare4D.FirstJetAndHorizontalKernel

/-!
# Matched Surface Geometric Integrality, Derivation Constants `ker(∂) = k`, and Disk Integration Bounds

Formalizes Pillar VIII of the `TruthMines.SmoothPoincare4D` verification and gap-audit campaign,
machine-checking the order-zero matched-surface geometry, all-order jet transversality, exact
derivation-constant criterion `ker(∂|_{A^{0,0}}) = k` (discharging hypothesis `hconst` of
`horizontalKernelSignEquiv`), and the spatial disk / four-holed page prism-filtration horizontal
elimination theorems of OpenAI's December 4, 2026 preprints (*Exotic four-spheres detected by
Khovanov homology*, `X-param.tex` §3.3, `X-positive.tex` §§10.1–10.2, `X-sew.tex` §§11.2–11.4,
`X-close.tex` §§12.1–12.4, and *Gluing, sweep operators, and skein width in dimension four*,
`F-integrate.tex` §1):

1. **Knot-Bar Conic Parametrizations & Quadratic Double-Cover Domain Criterion (`X-param.tex` §3.3)**:
   * Machine-checks `firstKnotBarConic_parametrization` and `secondKnotBarConic_parametrization`
     (`X-param.tex` Proposition `prop:matched-pins`, Eq. `(eq:param-conics)`): for split meridian
     eigenvalues `c = q + q⁻¹` and `C₀ = Q + Q⁻¹`, the multiplicative coordinates `(T, U) ∈ (Rˣ)²`
     via `M(q)⁻¹ (T, b T⁻¹)^T` and `M(Q)⁻¹ (U, B U⁻¹)^T` satisfy
     `x - 2 = h (x² + y² + c² - c x y - 4)` and `y - 2 = H' (X² + Y² + C₀² - C₀ X Y - 4)`
     identically over every commutative ring.
   * Proves `quadCover_noZeroDivisors_iff_no_square_ratio`: for any integral domain `R` and
     discriminant polynomial `F ∈ R`, the Bar-`45` quadratic cover `QuadExt R 0 F` (`Z² = F`) has
     no zero divisors (`IsDomain`) **if and only if** `F` is not a square in `FractionRing R`
     (`∀ a b : R, b ≠ 0 → a² ≠ F b²`).

2. **Exact Constants `ker(∂|_{A^{0,0}}) = k` on Localized Charts & Quadratic Double Covers, plus
   All-Order Jet Jacobian Surjectivity (`X-positive.tex` Lemma `lem:positive-match`)**:
   * Proves `mvPolynomial_joint_pderiv_eq_zero_iff_const` (`(∀ i, ∂_i P = 0) ↔ P ∈ k` in
     `MvPolynomial ι k` over `[Field k] [CharZero k]`) and `ratFunc_quotient_derivative_eq_zero_iff`
     (`s · f' = f · s' ↔ ∃ c ∈ K, f = C c · s` in `K[X]` over `[Field K] [CharZero K]`, via monic
     Euclidean descent with zero UFD/gcd overhead).
   * Constructs the unique `k`-derivation lift `quadCoverDerivation half F D` across any unbranched
     quadratic double cover `QuadExt R 0 (↑F)` (`2 F ∈ Rˣ`), proves the Leibniz rule, and proves
     `quadCover_joint_derivation_ker_eq_constants`: over a quadratically closed field `k` of
     characteristic zero, if `(D_i)` has joint kernel `k` on `R` and `F` is geometrically
     non-square (`b² F = γ² ⇒ b = 0`), then the joint kernel on `QuadExt R 0 (↑F)` is **strictly
     `k`**, plugging directly into `horizontalKernelSignEquiv` (`quadCover_horizontalKernelSignEquiv`
     of dimension `2^m`), paired with the sharpness counterexample
     `reducible_quadCover_extra_horizontal_constant` when `F = r₀²`.
   * Proves `blockLowerTriJetMap_surjective` and `blockLowerTriJetKerEquiv`: full row rank of the
     order-zero matching Jacobian `J₀` propagates inductively to split surjectivity and free kernel
     `((Fin (N + 1)) → ker J₀)` at every finite jet truncation order `N ∈ ℕ`.

3. **Spatial Disk Integration Shift Audit, Simplicial Prism Word-Insertion Injectivity, and
   Bar-Filtration Horizontal Survival (`F-integrate.tex` §1, `X-sew.tex` §§11.2–11.4,
   `X-close.tex` §12.1)**:
   * Verifies band-adjoint quantum-shift reversal, stacking additivity, and exact cancellation of
     the product-cap shift `{-|p|/2}` against the 3-face coend pasting shift `{+|p|/2}`
     (`spatial_disk_cap_pasting_shift_audit`).
   * Formalizes the simplicial prism word-insertion operator `prismInsertionOp`
     (`e_c ↦ ∑_{j=0}^{r-1} (c_j + 1) e_{c + e_j}`) of `X-sew.tex` Lemma `sew:elimination` and proves
     strict injectivity `prismInsertionOp_injective` on `((Fin r → ℕ) →₀ V)` (`1 ≤ r`, torsion-free
     `V`).
   * Proves `skeletal_filtration_horizontal_in_vacuum` (`X-sew.tex` Theorem `sew:page`),
     `normalized_bar_layer_delta_nonneg` (`X-close.tex` Theorem `sew:inj`), and
     `filtered_positive_layers_horizontal_in_vacuum` (`X-close.tex` Lemma `sew:step`), establishing
     that positive bar lengths add zero horizontal classes in `q ≤ 0`.
-/

open scoped Polynomial

noncomputable section

namespace TruthMines.SmoothPoincare4D

/-! ## Section 1: Knot-Bar Conic Parametrizations and Double-Cover Domain Criterion -/

section KnotBarConicsAndCoverDomain

/-- **First Knot-Bar Commutator Conic Parametrization (`X-param.tex` Prop. `prop:matched-pins`,
Eq. `(eq:param-conics)(1)`)**:
for `c = q + q⁻¹`, center `(x₀, y₀) = (2 / (h (4 - c²)), c x₀ / 2)`, and multiplicative coordinate
`T ∈ Rˣ`, `(x, y)^T = (x₀, y₀)^T + M(q)⁻¹ (T, b T⁻¹)^T` satisfies the linear eigen-projections
`(x - x₀) - q (y - y₀) = T`, `(x - x₀) - q⁻¹ (y - y₀) = b T⁻¹` and solves
`x - 2 = h (x² + y² + c² - c x y - 4)` identically over any commutative ring `R`. -/
theorem firstKnotBarConic_parametrization {R : Type*} [CommRing R]
    {half invDisc invDiff : R} (q h T : Rˣ)
    (h2 : (2 : R) * half = 1)
    (hdisc : (4 - ((↑q : R) + (↑(q⁻¹) : R)) ^ 2) * invDisc = 1)
    (hdiff : ((↑q : R) - (↑(q⁻¹) : R)) * invDiff = 1) :
    let c : R := (↑q : R) + (↑(q⁻¹) : R)
    let x₀ : R := 2 * (↑(h⁻¹) : R) * invDisc
    let y₀ : R := c * x₀ * half
    let b : R := (x₀ - 2) * (↑(h⁻¹) : R) - (x₀ ^ 2 + y₀ ^ 2 + c ^ 2 - c * x₀ * y₀ - 4)
    let x : R := x₀ + (-(↑(q⁻¹) : R) * (↑T : R) + (↑q : R) * b * (↑(T⁻¹) : R)) * invDiff
    let y : R := y₀ + (-(↑T : R) + b * (↑(T⁻¹) : R)) * invDiff
    (x - x₀) - (↑q : R) * (y - y₀) = (↑T : R) ∧
      (x - x₀) - (↑(q⁻¹) : R) * (y - y₀) = b * (↑(T⁻¹) : R) ∧
      x - 2 = (↑h : R) * (x ^ 2 + y ^ 2 + c ^ 2 - c * x * y - 4) := by
  dsimp only
  set c : R := (↑q : R) + (↑(q⁻¹) : R)
  set x₀ : R := 2 * (↑(h⁻¹) : R) * invDisc
  set y₀ : R := c * x₀ * half
  set b : R := (x₀ - 2) * (↑(h⁻¹) : R) - (x₀ ^ 2 + y₀ ^ 2 + c ^ 2 - c * x₀ * y₀ - 4)
  set dx : R := (-(↑(q⁻¹) : R) * (↑T : R) + (↑q : R) * b * (↑(T⁻¹) : R)) * invDiff
  set dy : R := (-(↑T : R) + b * (↑(T⁻¹) : R)) * invDiff
  have hq : (↑q : R) * (↑(q⁻¹) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hh : (↑h : R) * (↑(h⁻¹) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hT : (↑T : R) * (↑(T⁻¹) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hproj1 : dx - (↑q : R) * dy = (↑T : R) := by
    dsimp only [dx, dy]
    linear_combination (↑T : R) * hdiff
  have hproj2 : dx - (↑(q⁻¹) : R) * dy = b * (↑(T⁻¹) : R) := by
    dsimp only [dx, dy]
    linear_combination b * (↑(T⁻¹) : R) * hdiff
  have hquad_d : dx ^ 2 + dy ^ 2 - c * dx * dy = b := by
    have hfac : (dx - (↑q : R) * dy) * (dx - (↑(q⁻¹) : R) * dy) =
        dx ^ 2 + dy ^ 2 - c * dx * dy := by
      dsimp only [c]
      linear_combination dy ^ 2 * hq
    rw [← hfac, hproj1, hproj2]
    linear_combination b * hT
  have hgrad_y : 2 * y₀ - c * x₀ = 0 := by
    dsimp only [y₀]
    linear_combination c * x₀ * h2
  have hgrad_x : 2 * x₀ - c * y₀ = (↑(h⁻¹) : R) := by
    have h1 : 2 * x₀ - c * y₀ =
        (↑(h⁻¹) : R) * ((4 - c ^ 2) * invDisc) * ((2 : R) * half) +
          2 * x₀ * (1 - (2 : R) * half) := by
      dsimp only [x₀, y₀]
      ring
    rw [h1, hdisc, h2]
    ring
  have htaylor : (x₀ + dx) ^ 2 + (y₀ + dy) ^ 2 + c ^ 2 - c * (x₀ + dx) * (y₀ + dy) - 4 =
      (x₀ + dx - 2) * (↑(h⁻¹) : R) := by
    have hexp : (x₀ + dx) ^ 2 + (y₀ + dy) ^ 2 + c ^ 2 - c * (x₀ + dx) * (y₀ + dy) - 4 =
        (x₀ ^ 2 + y₀ ^ 2 + c ^ 2 - c * x₀ * y₀ - 4) +
          (2 * x₀ - c * y₀) * dx + (2 * y₀ - c * x₀) * dy +
          (dx ^ 2 + dy ^ 2 - c * dx * dy) := by
      ring
    rw [hexp, hgrad_x, hgrad_y, hquad_d]
    dsimp only [b]
    ring
  refine ⟨by simpa only [add_sub_cancel_left] using hproj1,
          by simpa only [add_sub_cancel_left] using hproj2, ?_⟩
  rw [htaylor]
  linear_combination -(x₀ + dx - 2) * hh

/-- **Second Knot-Bar Commutator Conic Parametrization (`X-param.tex` Prop. `prop:matched-pins`,
Eq. `(eq:param-conics)(2)`)**:
for `C₀ = Q + Q⁻¹`, `B = (y - 2) (H')⁻¹ - C₀² + 4`, and multiplicative coordinate `U ∈ Rˣ`,
`(X, Y)^T = M(Q)⁻¹ (U, B U⁻¹)^T` satisfies `X - Q Y = U`, `X - Q⁻¹ Y = B U⁻¹`, and solves
`y - 2 = H' (X² + Y² + C₀² - C₀ X Y - 4)` identically over any commutative ring `R`. -/
theorem secondKnotBarConic_parametrization {R : Type*} [CommRing R]
    {invDiffQ : R} (Q H' U : Rˣ) (y : R)
    (hdiffQ : ((↑Q : R) - (↑(Q⁻¹) : R)) * invDiffQ = 1) :
    let C₀ : R := (↑Q : R) + (↑(Q⁻¹) : R)
    let B : R := (y - 2) * (↑(H'⁻¹) : R) - C₀ ^ 2 + 4
    let X : R := (-(↑(Q⁻¹) : R) * (↑U : R) + (↑Q : R) * B * (↑(U⁻¹) : R)) * invDiffQ
    let Y : R := (-(↑U : R) + B * (↑(U⁻¹) : R)) * invDiffQ
    X - (↑Q : R) * Y = (↑U : R) ∧
      X - (↑(Q⁻¹) : R) * Y = B * (↑(U⁻¹) : R) ∧
      y - 2 = (↑H' : R) * (X ^ 2 + Y ^ 2 + C₀ ^ 2 - C₀ * X * Y - 4) := by
  dsimp only
  set C₀ : R := (↑Q : R) + (↑(Q⁻¹) : R)
  set B : R := (y - 2) * (↑(H'⁻¹) : R) - C₀ ^ 2 + 4
  set X : R := (-(↑(Q⁻¹) : R) * (↑U : R) + (↑Q : R) * B * (↑(U⁻¹) : R)) * invDiffQ
  set Y : R := (-(↑U : R) + B * (↑(U⁻¹) : R)) * invDiffQ
  have hQ : (↑Q : R) * (↑(Q⁻¹) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hH : (↑H' : R) * (↑(H'⁻¹) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hU : (↑U : R) * (↑(U⁻¹) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hp1 : X - (↑Q : R) * Y = (↑U : R) := by
    dsimp only [X, Y]
    linear_combination (↑U : R) * hdiffQ
  have hp2 : X - (↑(Q⁻¹) : R) * Y = B * (↑(U⁻¹) : R) := by
    dsimp only [X, Y]
    linear_combination B * (↑(U⁻¹) : R) * hdiffQ
  have hquad : X ^ 2 + Y ^ 2 - C₀ * X * Y = B := by
    have hfac : (X - (↑Q : R) * Y) * (X - (↑(Q⁻¹) : R) * Y) = X ^ 2 + Y ^ 2 - C₀ * X * Y := by
      dsimp only [C₀]
      linear_combination Y ^ 2 * hQ
    rw [← hfac, hp1, hp2]
    linear_combination B * hU
  refine ⟨hp1, hp2, ?_⟩
  have hsum : X ^ 2 + Y ^ 2 + C₀ ^ 2 - C₀ * X * Y - 4 = (y - 2) * (↑(H'⁻¹) : R) := by
    have h1 : X ^ 2 + Y ^ 2 + C₀ ^ 2 - C₀ * X * Y - 4 =
        (X ^ 2 + Y ^ 2 - C₀ * X * Y) + C₀ ^ 2 - 4 := by ring
    rw [h1, hquad]
    dsimp only [B]
    ring
  rw [hsum]
  linear_combination -(y - 2) * hH

/-- **Necessary and Sufficient Domain Criterion for the Bar-`45` Quadratic Double Cover
(`X-param.tex` Eq. `(eq:param-cover)` & `X-positive.tex` Lemma `lem:positive-match`)**:
over any integral domain `R`, the quadratic cover `QuadExt R 0 F` (`Z² = F`) has no zero divisors
if and only if `F` is not a square in `FractionRing R` (`∀ a b : R, b ≠ 0 → a² ≠ F b²`). -/
theorem quadCover_noZeroDivisors_iff_no_square_ratio {R : Type*} [CommRing R] [IsDomain R]
    (F : R) :
    (∀ w₁ w₂ : QuadExt R 0 F, w₁ * w₂ = 0 → w₁ = 0 ∨ w₂ = 0) ↔
      (∀ a b : R, b ≠ 0 → a ^ 2 ≠ F * b ^ 2) := by
  constructor
  · intro hdom a b hb hsq
    have hmul : (⟨a, b⟩ : QuadExt R 0 F) * ⟨a, -b⟩ = 0 := by
      ext
      · dsimp only [QuadExt.mul_re, QuadExt.zero_re]
        linear_combination hsq
      · dsimp only [QuadExt.mul_im, QuadExt.zero_im]
        ring
    rcases hdom ⟨a, b⟩ ⟨a, -b⟩ hmul with h1 | h2
    · exact hb (congrArg QuadExt.im h1)
    · exact hb (neg_eq_zero.mp (congrArg QuadExt.im h2))
  · intro hnosq w₁ w₂ hmul
    have hre : w₁.re * w₂.re + F * w₁.im * w₂.im = 0 := congrArg QuadExt.re hmul
    have him : w₁.re * w₂.im + w₁.im * w₂.re = 0 := by
      have h0 := congrArg QuadExt.im hmul
      dsimp only [QuadExt.mul_im, QuadExt.zero_im] at h0
      linear_combination h0
    have hnorm : (w₁.re ^ 2 - F * w₁.im ^ 2) * (w₂.re ^ 2 - F * w₂.im ^ 2) = 0 := by
      calc
        (w₁.re ^ 2 - F * w₁.im ^ 2) * (w₂.re ^ 2 - F * w₂.im ^ 2)
          = (w₁.re * w₂.re + F * w₁.im * w₂.im) ^ 2 -
              F * (w₁.re * w₂.im + w₁.im * w₂.re) ^ 2 := by ring
        _ = 0 := by rw [hre, him]; ring
    rcases mul_eq_zero.mp hnorm with h1 | h2
    · left
      by_cases hb1 : w₁.im = 0
      · rw [hb1] at h1
        have hsq1 : w₁.re * w₁.re = 0 := by linear_combination h1
        have ha1 : w₁.re = 0 := by
          rcases mul_eq_zero.mp hsq1 with h0 | h0 <;> exact h0
        ext <;> simp [ha1, hb1]
      · exfalso
        exact hnosq w₁.re w₁.im hb1 (sub_eq_zero.mp h1)
    · right
      by_cases hb2 : w₂.im = 0
      · rw [hb2] at h2
        have hsq2 : w₂.re * w₂.re = 0 := by linear_combination h2
        have ha2 : w₂.re = 0 := by
          rcases mul_eq_zero.mp hsq2 with h0 | h0 <;> exact h0
        ext <;> simp [ha2, hb2]
      · exfalso
        exact hnosq w₂.re w₂.im hb2 (sub_eq_zero.mp h2)

/-- Univariate degree-`≤ 4` polynomial `a₄ X⁴ + a₃ X³ + a₂ X² + a₁ X + a₀ ∈ R[X]` representing the
Bar-`45` double-cover quartic `F(U)` (`X-param.tex` §3.3). -/
noncomputable def quarticPoly {R : Type*} [CommRing R] (a₄ a₃ a₂ a₁ a₀ : R) : R[X] :=
  Polynomial.C a₄ * Polynomial.X ^ 4 + Polynomial.C a₃ * Polynomial.X ^ 3 +
    Polynomial.C a₂ * Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀

/-- Classical weight-`2` binary quartic invariant `I = 12 a₄ a₀ - 3 a₃ a₁ + a₂²`
(`X-param.tex` §3.3). -/
def quarticInvI {R : Type*} [CommRing R] (a₄ a₃ a₂ a₁ a₀ : R) : R :=
  12 * a₄ * a₀ - 3 * a₃ * a₁ + a₂ ^ 2

/-- Classical weight-`3` binary quartic invariant
`J₄ = 72 a₄ a₂ a₀ + 9 a₃ a₂ a₁ - 27 a₄ a₁² - 27 a₃² a₀ - 2 a₂³` (`X-param.tex` §3.3). -/
def quarticInvJ4 {R : Type*} [CommRing R] (a₄ a₃ a₂ a₁ a₀ : R) : R :=
  72 * a₄ * a₂ * a₀ + 9 * a₃ * a₂ * a₁ - 27 * a₄ * a₁ ^ 2 - 27 * a₃ ^ 2 * a₀ - 2 * a₂ ^ 3

private theorem quarticPoly_coeffs {R : Type*} [CommRing R] (a₄ a₃ a₂ a₁ a₀ : R) :
    (quarticPoly a₄ a₃ a₂ a₁ a₀).coeff 0 = a₀ ∧
      (quarticPoly a₄ a₃ a₂ a₁ a₀).coeff 1 = a₁ ∧
      (quarticPoly a₄ a₃ a₂ a₁ a₀).coeff 2 = a₂ ∧
      (quarticPoly a₄ a₃ a₂ a₁ a₀).coeff 3 = a₃ ∧
      (quarticPoly a₄ a₃ a₂ a₁ a₀).coeff 4 = a₄ := by
  unfold quarticPoly
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_X]

/-- **Universal Square-Quartic Discriminant Syzygy**:
over any commutative ring `R`, if `quarticPoly a₄ a₃ a₂ a₁ a₀` is the square of a degree-`≤ 2`
polynomial `q₂ X² + q₁ X + q₀`, then its quartic discriminant invariant `4 I³ - J₄²` vanishes
identically (`I = (q₁² - 4 q₂ q₀)²`, `J₄ = -2 (q₁² - 4 q₂ q₀)³`). -/
theorem quartic_discriminant_eq_zero_of_eq_sq_quad {R : Type*} [CommRing R]
    {a₄ a₃ a₂ a₁ a₀ q₂ q₁ q₀ : R}
    (hsq : quarticPoly a₄ a₃ a₂ a₁ a₀ =
      (Polynomial.C q₂ * Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X +
        Polynomial.C q₀) ^ 2) :
    4 * (quarticInvI a₄ a₃ a₂ a₁ a₀) ^ 3 - (quarticInvJ4 a₄ a₃ a₂ a₁ a₀) ^ 2 = 0 := by
  have hrhs : (Polynomial.C q₂ * Polynomial.X ^ 2 + Polynomial.C q₁ * Polynomial.X +
      Polynomial.C q₀) ^ 2 =
      quarticPoly (q₂ ^ 2) (2 * q₂ * q₁) (2 * q₂ * q₀ + q₁ ^ 2) (2 * q₁ * q₀) (q₀ ^ 2) := by
    unfold quarticPoly
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [hrhs] at hsq
  have hL := quarticPoly_coeffs a₄ a₃ a₂ a₁ a₀
  have hR := quarticPoly_coeffs (q₂ ^ 2) (2 * q₂ * q₁) (2 * q₂ * q₀ + q₁ ^ 2)
    (2 * q₁ * q₀) (q₀ ^ 2)
  have ha₀ : a₀ = q₀ ^ 2 := by rw [← hL.1, hsq, hR.1]
  have ha₁ : a₁ = 2 * q₁ * q₀ := by rw [← hL.2.1, hsq, hR.2.1]
  have ha₂ : a₂ = 2 * q₂ * q₀ + q₁ ^ 2 := by rw [← hL.2.2.1, hsq, hR.2.2.1]
  have ha₃ : a₃ = 2 * q₂ * q₁ := by rw [← hL.2.2.2.1, hsq, hR.2.2.2.1]
  have ha₄ : a₄ = q₂ ^ 2 := by rw [← hL.2.2.2.2, hsq, hR.2.2.2.2]
  rw [ha₀, ha₁, ha₂, ha₃, ha₄]
  unfold quarticInvI quarticInvJ4
  ring

/-- Over any integral domain `D`, if `quarticPoly a₄ a₃ a₂ a₁ a₀ = Q²` for *any* polynomial
`Q ∈ D[X]`, then `4 I³ - J₄² = 0`. -/
theorem quartic_discriminant_eq_zero_of_eq_sq {D : Type*} [CommRing D] [IsDomain D]
    {a₄ a₃ a₂ a₁ a₀ : D} {Q : D[X]}
    (hsq : quarticPoly a₄ a₃ a₂ a₁ a₀ = Q ^ 2) :
    4 * (quarticInvI a₄ a₃ a₂ a₁ a₀) ^ 3 - (quarticInvJ4 a₄ a₃ a₂ a₁ a₀) ^ 2 = 0 := by
  by_cases hQ0 : Q = 0
  · subst hQ0
    rw [zero_pow (by omega)] at hsq
    have hq0 : (0 : D[X]) =
        (Polynomial.C (0 : D) * Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X +
          Polynomial.C 0) ^ 2 := by simp
    exact quartic_discriminant_eq_zero_of_eq_sq_quad (hsq.trans hq0)
  · have hdeg_le4 : (quarticPoly a₄ a₃ a₂ a₁ a₀).natDegree ≤ 4 := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun n hn => ?_)
      unfold quarticPoly
      simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
        Polynomial.coeff_X, Polynomial.coeff_C_of_ne_zero (by omega : n ≠ 0),
        show ¬ (n = 4) by omega, show ¬ (n = 3) by omega, show ¬ (n = 2) by omega,
        show ¬ (1 = n) by omega, ↓reduceIte, mul_zero, add_zero]
    have hdeg_Q2 : (Q ^ 2).natDegree = 2 * Q.natDegree := by
      rw [sq, Polynomial.natDegree_mul hQ0 hQ0]; omega
    have hdeg_Q : Q.natDegree ≤ 2 := by
      rw [hsq, hdeg_Q2] at hdeg_le4
      omega
    have hQ_expand : Q = Polynomial.C (Q.coeff 2) * Polynomial.X ^ 2 +
        Polynomial.C (Q.coeff 1) * Polynomial.X + Polynomial.C (Q.coeff 0) := by
      ext n
      rcases n with _ | _ | _ | m
      · simp [Polynomial.coeff_X_pow]
      · simp [Polynomial.coeff_X_pow]
      · simp [Polynomial.coeff_X_pow]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
          Polynomial.coeff_X, Polynomial.coeff_C_of_ne_zero (by omega : m + 3 ≠ 0),
          show ¬ (m + 3 = 2) by omega, show ¬ (1 = m + 3) by omega, ↓reduceIte,
          mul_zero, add_zero]
    rw [hQ_expand] at hsq
    exact quartic_discriminant_eq_zero_of_eq_sq_quad hsq

/-- **Quartic Double-Cover Domain & Non-Squareness Theorem from `4 I³ - J₄² ≠ 0`**:
over any field `K`, whenever `4 I³ - J₄² ≠ 0`, `F = quarticPoly a₄ a₃ a₂ a₁ a₀ ∈ K[X]` has no
square ratio in `K(X)`, `QuadExt K[X] 0 F` is an integral domain (`NoZeroDivisors`), and
`B² F = C(γ²) → B = 0` for all `B ∈ K[X]` and `γ ∈ K`. -/
theorem quarticPoly_domain_and_nonsquare_of_discriminant_ne_zero {K : Type*} [Field K]
    {a₄ a₃ a₂ a₁ a₀ : K}
    (hdisc : 4 * (quarticInvI a₄ a₃ a₂ a₁ a₀) ^ 3 - (quarticInvJ4 a₄ a₃ a₂ a₁ a₀) ^ 2 ≠ 0) :
    let F := quarticPoly a₄ a₃ a₂ a₁ a₀
    (∀ A B : K[X], B ≠ 0 → A ^ 2 ≠ F * B ^ 2) ∧
      (∀ w₁ w₂ : QuadExt K[X] 0 F, w₁ * w₂ = 0 → w₁ = 0 ∨ w₂ = 0) ∧
      (∀ (B : K[X]) (γ : K), B ^ 2 * F = Polynomial.C (γ ^ 2) → B = 0) := by
  intro F
  have hno_ratio : ∀ A B : K[X], B ≠ 0 → A ^ 2 ≠ F * B ^ 2 := by
    intro A B hB hAB
    have hAB' : A ^ 2 = B ^ 2 * F := by rw [mul_comm]; exact hAB
    obtain ⟨Q, _, hQ2⟩ := exists_eq_mul_and_sq_eq_of_sq_eq_mul_sq hB hAB'
    exact hdisc (quartic_discriminant_eq_zero_of_eq_sq hQ2.symm)
  refine ⟨hno_ratio, (quadCover_noZeroDivisors_iff_no_square_ratio F).mpr hno_ratio, ?_⟩
  intro B γ hBγ
  by_contra hB_ne
  have hC_sq : (Polynomial.C γ : K[X]) ^ 2 = F * B ^ 2 := by
    rw [← map_pow, mul_comm]
    exact hBγ.symm
  exact hno_ratio (Polynomial.C γ) B hB_ne hC_sq

/-- **Characteristic-Zero Non-Vanishing of the Knot-Bar Quartic Discriminant
`4 i(T)³ - j₄(T)² ≠ 0`**:
for *every* field `k` of characteristic zero (including algebraically closed `k`), the cleared
Bar-`45` quartic discriminant polynomial at `(q, Q, h, H') = (2, 3, 1, 2)` is nonzero in `k[X]`
(verified unconditionally by evaluating at `T = 1`). -/
theorem knotBarQuartic_charZero_discriminant_ne_zero (k : Type*) [Field k] [CharZero k] :
    let i_poly := knotBarQuarticI (2 : k) 3 1 2
    let j4_poly := knotBarQuarticJ4 (2 : k) 3 1 2
    4 * i_poly ^ 3 - j4_poly ^ 2 ≠ 0 := by
  dsimp only
  intro hzero
  have hev := congrArg (Polynomial.eval (1 : k)) hzero
  simp only [knotBarQuarticI, knotBarQuarticJ4, knotBarAT, knotBarBT, knotBarXT, knotBarYT,
    knotBarB, knotBarY0, knotBarX0, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_ofNat, Polynomial.eval_zero] at hev
  norm_num at hev

/-- Exact generic-fiber Bar-`45` quartic polynomial `F(U) ∈ k(T)[U]` (`(U Z)² = F(U)` over
`k(T) = FractionRing k[X]`, `X-param.tex` §3.3 lines 490–498). -/
noncomputable def knotBar45FiberQuartic {k : Type*} [Field k] (q Q h Hp : k) :
    (FractionRing k[X])[X] :=
  let ι : k[X] →+* FractionRing k[X] := algebraMap k[X] (FractionRing k[X])
  let ι₀ : k →+* FractionRing k[X] := ι.comp Polynomial.C
  let T : FractionRing k[X] := ι Polynomial.X
  let dQ_inv : FractionRing k[X] := ι₀ ((Q - Q⁻¹)⁻¹)
  let α : FractionRing k[X] := ι₀ (-Q⁻¹) * dQ_inv
  let β : FractionRing k[X] := ι₀ Q * dQ_inv
  let γ : FractionRing k[X] := -dQ_inv
  let ε : FractionRing k[X] := dQ_inv
  let A : FractionRing k[X] := ι (knotBarAT q h) * (T ^ 2)⁻¹
  let B : FractionRing k[X] := ι (knotBarBT q Q h Hp) * T⁻¹
  quarticPoly (α ^ 2 * A) (4 * γ) (2 * α * β * A * B - 4 * A - 8)
    (4 * ε * B) (β ^ 2 * A * B ^ 2)

/-- **Unconditional Characteristic-Zero Geometric Integrality & Non-Squareness of the Concrete
Bar-`45` Double Cover (`X-param.tex` §3.3 Proposition `prop:matched-pins`)**:
for *every* field `k` of characteristic zero (in particular for `k` algebraically closed, proving
geometric non-squareness), the concrete Bar-`45` generic-fiber double cover
`QuadExt (FractionRing k[X])[X] 0 (knotBar45FiberQuartic (2 : k) 3 1 2)` at
`(q, Q, h, H') = (2, 3, 1, 2)` is an integral domain (`NoZeroDivisors`) and satisfies the exact
non-square hypothesis `hnon_sq` (`B² F = C(γ²) → B = 0`). -/
theorem knotBar45_charZero_cover_domain_and_nonsquare (k : Type*) [Field k] [CharZero k] :
    let F := knotBar45FiberQuartic (2 : k) 3 1 2
    (∀ A B : (FractionRing k[X])[X], B ≠ 0 → A ^ 2 ≠ F * B ^ 2) ∧
      (∀ w₁ w₂ : QuadExt (FractionRing k[X])[X] 0 F, w₁ * w₂ = 0 → w₁ = 0 ∨ w₂ = 0) ∧
      (∀ (B : (FractionRing k[X])[X]) (γ : FractionRing k[X]),
        B ^ 2 * F = Polynomial.C (γ ^ 2) → B = 0) := by
  let ι : k[X] →+* FractionRing k[X] := algebraMap k[X] (FractionRing k[X])
  let ι₀ : k →+* FractionRing k[X] := ι.comp Polynomial.C
  have hι_inj : Function.Injective ι := IsFractionRing.injective k[X] (FractionRing k[X])
  let T : FractionRing k[X] := ι Polynomial.X
  have hT_ne : ι Polynomial.X ≠ 0 := fun h0 =>
    Polynomial.X_ne_zero (hι_inj (h0.trans (map_zero ι).symm))
  let q : k := 2
  let Q : k := 3
  let h : k := 1
  let Hp : k := 2
  let dQ_inv_k : k := (Q - Q⁻¹)⁻¹
  let dQ_inv : FractionRing k[X] := ι₀ dQ_inv_k
  let α : FractionRing k[X] := ι₀ (-Q⁻¹) * dQ_inv
  let β : FractionRing k[X] := ι₀ Q * dQ_inv
  let γ : FractionRing k[X] := -dQ_inv
  let ε : FractionRing k[X] := dQ_inv
  let AT : FractionRing k[X] := ι (knotBarAT q h)
  let BT : FractionRing k[X] := ι (knotBarBT q Q h Hp)
  let A : FractionRing k[X] := AT * (T ^ 2)⁻¹
  let B : FractionRing k[X] := BT * T⁻¹
  have hI_rel : T ^ 6 * quarticInvI (α ^ 2 * A) (4 * γ)
      (2 * α * β * A * B - 4 * A - 8) (4 * ε * B) (β ^ 2 * A * B ^ 2) =
      ι (knotBarQuarticI q Q h Hp) := by
    unfold quarticInvI knotBarQuarticI
    have hT2_def : (T ^ 2)⁻¹ = T⁻¹ * T⁻¹ := by
      rw [sq, mul_inv_rev]
    dsimp only [A, B]
    rw [hT2_def]
    dsimp only [ι₀, RingHom.comp_apply, AT, BT, T, α, β, γ, ε, dQ_inv, dQ_inv_k]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    field_simp [hT_ne]
  have hJ_rel : T ^ 9 * quarticInvJ4 (α ^ 2 * A) (4 * γ)
      (2 * α * β * A * B - 4 * A - 8) (4 * ε * B) (β ^ 2 * A * B ^ 2) =
      ι (knotBarQuarticJ4 q Q h Hp) := by
    unfold quarticInvJ4 knotBarQuarticJ4
    have hT2_def : (T ^ 2)⁻¹ = T⁻¹ * T⁻¹ := by
      rw [sq, mul_inv_rev]
    dsimp only [A, B]
    rw [hT2_def]
    dsimp only [ι₀, RingHom.comp_apply, AT, BT, T, α, β, γ, ε, dQ_inv, dQ_inv_k]
    simp only [map_add, map_sub, map_mul, map_pow, map_neg, map_ofNat]
    field_simp [hT_ne]
  have hdisc_rel : T ^ 18 * (4 * (quarticInvI (α ^ 2 * A) (4 * γ)
        (2 * α * β * A * B - 4 * A - 8) (4 * ε * B) (β ^ 2 * A * B ^ 2)) ^ 3 -
      (quarticInvJ4 (α ^ 2 * A) (4 * γ)
        (2 * α * β * A * B - 4 * A - 8) (4 * ε * B) (β ^ 2 * A * B ^ 2)) ^ 2) =
      ι (4 * (knotBarQuarticI q Q h Hp) ^ 3 - (knotBarQuarticJ4 q Q h Hp) ^ 2) := by
    rw [map_sub, map_mul, map_ofNat, map_pow, map_pow, ← hI_rel, ← hJ_rel]
    ring
  have hdisc_ne : 4 * (quarticInvI (α ^ 2 * A) (4 * γ)
        (2 * α * β * A * B - 4 * A - 8) (4 * ε * B) (β ^ 2 * A * B ^ 2)) ^ 3 -
      (quarticInvJ4 (α ^ 2 * A) (4 * γ)
        (2 * α * β * A * B - 4 * A - 8) (4 * ε * B) (β ^ 2 * A * B ^ 2)) ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdisc_rel
    have hpoly0 := hι_inj ((map_zero ι).trans hdisc_rel)
    exact knotBarQuartic_charZero_discriminant_ne_zero k hpoly0.symm
  exact quarticPoly_domain_and_nonsquare_of_discriminant_ne_zero hdisc_ne

end KnotBarConicsAndCoverDomain

/-! ## Section 2: Exact Constants `ker(∂|_{A^{0,0}}) = k` and All-Order Jet Jacobian Surjectivity -/

section MatchRingConstantsAndAllOrderJets

/-- **Exact Multivariate Polynomial Constants in Characteristic Zero**:
over any characteristic-zero field `k`, a polynomial `P ∈ MvPolynomial ι k` has vanishing partial
derivatives in every variable (`∀ i, pderiv i P = 0`) if and only if `P ∈ k`. -/
theorem mvPolynomial_joint_pderiv_eq_zero_iff_const {ι k : Type*} [Field k] [CharZero k]
    (P : MvPolynomial ι k) :
    (∀ i : ι, MvPolynomial.pderiv i P = 0) ↔ ∃ c : k, MvPolynomial.C c = P := by
  classical
  constructor
  · intro hp
    refine ⟨P.coeff 0, ?_⟩
    ext d
    by_cases hd : d = 0
    · subst hd
      simp
    · have h0d : (0 : ι →₀ ℕ) ≠ d := Ne.symm hd
      rw [MvPolynomial.coeff_C]
      simp only [h0d, ↓reduceIte]
      have hsupp : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd
      obtain ⟨i, hi_mem⟩ := hsupp
      have hdi : d i ≠ 0 := Finsupp.mem_support_iff.mp hi_mem
      let m : ι →₀ ℕ := d - Finsupp.single i 1
      have hm_add : m + Finsupp.single i 1 = d := by
        ext j
        by_cases hji : j = i
        · subst hji
          simp only [m, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_eq_same]
          omega
        · have hs0 : (Finsupp.single i 1 : ι →₀ ℕ) j = 0 :=
            Finsupp.single_eq_of_ne hji
          simp only [m, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            hs0, Nat.sub_zero, add_zero]
      have hc0 : (MvPolynomial.pderiv i P).coeff m = 0 := by
        rw [hp i]
        rfl
      rw [MvPolynomial.coeff_pderiv, hm_add] at hc0
      have hnat_ne : ((m i + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hmul0 : P.coeff d * ((m i + 1 : ℕ) : k) = 0 := by
        simpa only [Nat.cast_add, Nat.cast_one] using hc0
      exact ((mul_eq_zero.mp hmul0).resolve_right hnat_ne).symm
  · rintro ⟨c, rfl⟩ i
    simp

/-- Univariate polynomial in `K[X]` (`[Field K] [CharZero K]`) with zero derivative is constant. -/
theorem polynomial_eq_C_of_derivative_eq_zero {K : Type*} [Field K] [CharZero K]
    {p : K[X]} (hp : p.derivative = 0) :
    p = Polynomial.C (p.coeff 0) := by
  ext n
  rcases n with _ | m
  · simp
  · rw [Polynomial.coeff_C_of_ne_zero (by omega)]
    have hc := congrArg (fun q : K[X] => q.coeff m) hp
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero] at hc
    have hne : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hm0 : p.coeff (m + 1) * ((m + 1 : ℕ) : K) = 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using hc
    exact (mul_eq_zero.mp hm0).resolve_right hne

private theorem ratFunc_quotient_derivative_aux {K : Type*} [Field K] [CharZero K] :
    ∀ (d : ℕ) {f s : K[X]}, s ≠ 0 → s.natDegree ≤ d →
      s * f.derivative = f * s.derivative →
      ∃ c : K, f = Polynomial.C c * s := by
  intro d
  induction d with
  | zero =>
    intro f s hs hdeg hquot
    have hs0 : s.natDegree = 0 := Nat.eq_zero_of_le_zero hdeg
    have hsC : s = Polynomial.C (s.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hs0
    have hc0_ne : s.coeff 0 ≠ 0 := by
      intro h0
      apply hs
      rw [hsC, h0, map_zero]
    have hds : s.derivative = 0 := by rw [hsC, Polynomial.derivative_C]
    rw [hds, mul_zero] at hquot
    have hdf : f.derivative = 0 := (mul_eq_zero.mp hquot).resolve_left hs
    have hfC : f = Polynomial.C (f.coeff 0) := polynomial_eq_C_of_derivative_eq_zero hdf
    let cf : K := f.coeff 0
    let cs : K := s.coeff 0
    change s = Polynomial.C cs at hsC
    change cs ≠ 0 at hc0_ne
    change f = Polynomial.C cf at hfC
    refine ⟨cf * cs⁻¹, ?_⟩
    rw [hfC, hsC, ← map_mul, mul_assoc, inv_mul_cancel₀ hc0_ne, mul_one]
  | succ d ih =>
    intro f s hs hdeg hquot
    by_cases hle : s.natDegree ≤ d
    · exact ih hs hle hquot
    · have hs_deg : s.natDegree = d + 1 := by omega
      let a : K := s.leadingCoeff
      have ha_ne : a ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hs
      let s₁ : K[X] := Polynomial.C a⁻¹ * s
      have hs₁_monic : s₁.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C]
        exact inv_mul_cancel₀ ha_ne
      have hs₁_ne : s₁ ≠ 0 := hs₁_monic.ne_zero
      have hs₁_deg : s₁.natDegree = d + 1 := by
        rw [Polynomial.natDegree_C_mul (inv_ne_zero ha_ne), hs_deg]
      have hs₁_quot : s₁ * f.derivative = f * s₁.derivative := by
        dsimp only [s₁]
        rw [Polynomial.derivative_C_mul]
        linear_combination Polynomial.C a⁻¹ * hquot
      let q : K[X] := f /ₘ s₁
      let r : K[X] := f %ₘ s₁
      have hf_div : r + s₁ * q = f := Polynomial.modByMonic_add_div f s₁
      have hr_lt : r.degree < s₁.degree := Polynomial.degree_modByMonic_lt f hs₁_monic
      have hdf_eq : f.derivative = r.derivative + (s₁.derivative * q + s₁ * q.derivative) := by
        rw [← hf_div, Polynomial.derivative_add, Polynomial.derivative_mul]
      have hrel : s₁ * s₁ * q.derivative = r * s₁.derivative - s₁ * r.derivative := by
        have hsub := hs₁_quot
        rw [hdf_eq] at hsub
        rw [← hf_div] at hsub
        linear_combination hsub
      have hqd_zero : q.derivative = 0 := by
        by_contra hqd_ne
        have hlhs_deg : 2 * (d + 1) ≤ (s₁ * s₁ * q.derivative).natDegree := by
          rw [Polynomial.natDegree_mul (mul_ne_zero hs₁_ne hs₁_ne) hqd_ne,
            Polynomial.natDegree_mul hs₁_ne hs₁_ne, hs₁_deg]
          omega
        have hrhs_lt : (r * s₁.derivative - s₁ * r.derivative).degree <
            ((2 * (d + 1) : ℕ) : WithBot ℕ) := by
          refine lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt ?_ ?_)
          · by_cases hr0 : r = 0
            · rw [hr0, zero_mul, Polynomial.degree_zero]
              exact WithBot.bot_lt_coe _
            · by_cases hsd0 : s₁.derivative = 0
              · rw [hsd0, mul_zero, Polynomial.degree_zero]
                exact WithBot.bot_lt_coe _
              · have hr_nd : r.natDegree < d + 1 := by
                  rw [Polynomial.degree_eq_natDegree hr0,
                    Polynomial.degree_eq_natDegree hs₁_ne, hs₁_deg, Nat.cast_lt] at hr_lt
                  exact hr_lt
                have hsd_nd : s₁.derivative.natDegree ≤ d := by
                  have h1 := Polynomial.natDegree_derivative_le s₁
                  omega
                rw [Polynomial.degree_eq_natDegree (mul_ne_zero hr0 hsd0),
                  Polynomial.natDegree_mul hr0 hsd0, Nat.cast_lt]
                omega
          · by_cases hrd0 : r.derivative = 0
            · rw [hrd0, mul_zero, Polynomial.degree_zero]
              exact WithBot.bot_lt_coe _
            · have hr0 : r ≠ 0 := by
                intro h0; apply hrd0; rw [h0, Polynomial.derivative_zero]
              have hr_nd : r.natDegree < d + 1 := by
                rw [Polynomial.degree_eq_natDegree hr0,
                  Polynomial.degree_eq_natDegree hs₁_ne, hs₁_deg, Nat.cast_lt] at hr_lt
                exact hr_lt
              have hrd_nd : r.derivative.natDegree ≤ d := by
                have h1 := Polynomial.natDegree_derivative_le r
                omega
              rw [Polynomial.degree_eq_natDegree (mul_ne_zero hs₁_ne hrd0),
                Polynomial.natDegree_mul hs₁_ne hrd0, hs₁_deg, Nat.cast_lt]
              omega
        rw [← hrel,
          Polynomial.degree_eq_natDegree (mul_ne_zero (mul_ne_zero hs₁_ne hs₁_ne) hqd_ne),
          Nat.cast_lt] at hrhs_lt
        omega
      rw [hqd_zero, mul_zero] at hrel
      have hr_quot : r * s₁.derivative = s₁ * r.derivative :=
        (sub_eq_zero.mp hrel.symm)
      have hr_zero : r = 0 := by
        by_contra hr_ne
        have hr_nd : r.natDegree ≤ d := by
          rw [Polynomial.degree_eq_natDegree hr_ne,
            Polynomial.degree_eq_natDegree hs₁_ne, hs₁_deg, Nat.cast_lt] at hr_lt
          omega
        obtain ⟨c₁, hc₁⟩ := ih hr_ne hr_nd hr_quot
        have hc₁_ne : c₁ ≠ 0 := by
          intro h0; apply hs₁_ne; rw [hc₁, h0, map_zero, zero_mul]
        have heq_deg := congrArg Polynomial.natDegree hc₁
        rw [hs₁_deg, Polynomial.natDegree_C_mul hc₁_ne] at heq_deg
        omega
      have hqC : q = Polynomial.C (q.coeff 0) :=
        polynomial_eq_C_of_derivative_eq_zero hqd_zero
      let cq : K := q.coeff 0
      change q = Polynomial.C cq at hqC
      refine ⟨cq * a⁻¹, ?_⟩
      rw [← hf_div, hr_zero, zero_add, hqC]
      dsimp only [s₁]
      rw [map_mul]
      ring

/-- **Exact Rational-Function Constants in Characteristic Zero**:
over any characteristic-zero field `K`, a fraction `f / s` (`f, s ∈ K[X]`, `s ≠ 0`) has zero
quotient-rule derivative (`s · f' - f · s' = 0`) if and only if `f = C c · s` for some constant
`c ∈ K` (discharging localized rational/Laurent base charts by induction on variables). -/
theorem ratFunc_quotient_derivative_eq_zero_iff {K : Type*} [Field K] [CharZero K]
    (f s : K[X]) (hs : s ≠ 0) :
    s * f.derivative = f * s.derivative ↔ ∃ c : K, f = Polynomial.C c * s := by
  constructor
  · intro hquot
    exact ratFunc_quotient_derivative_aux s.natDegree hs (le_refl _) hquot
  · rintro ⟨c, rfl⟩
    rw [Polynomial.derivative_C_mul]
    ring

/-- Canonical `k`-algebra structure on `QuadExt R 0 β` induced by `[Algebra k R]`. -/
abbrev quadCoverAlgebra (k R : Type*) [CommRing k] [CommRing R] [Algebra k R] (β : R) :
    Algebra k (QuadExt R 0 β) :=
  (QuadExt.ofBase.comp (algebraMap k R)).toAlgebra

attribute [local instance] quadCoverAlgebra

/-- Canonical `k`-linear derivation lift `D̃(a + b Z) = D a + (D b + b · half · F⁻¹ · D F) Z`
across an unbranched quadratic double cover `QuadExt R 0 (↑F)` (`2 * half = 1`, `F ∈ Rˣ`). -/
def quadCoverDerivation {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (half : R) (F : Rˣ) (D : R →ₗ[k] R) :
    QuadExt R 0 (↑F) →ₗ[k] QuadExt R 0 (↑F) where
  toFun w :=
    ⟨D w.re, D w.im + w.im * half * (↑(F⁻¹) : R) * D (↑F)⟩
  map_add' w₁ w₂ := by
    ext
    · exact map_add D w₁.re w₂.re
    · dsimp only [QuadExt.add_im]
      rw [map_add]
      ring
  map_smul' c w := by
    rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def]
    have hc_re : (@algebraMap k (QuadExt R 0 (↑F)) _ _ (quadCoverAlgebra k R (↑F)) c).re =
        algebraMap k R c := rfl
    have hc_im : (@algebraMap k (QuadExt R 0 (↑F)) _ _ (quadCoverAlgebra k R (↑F)) c).im = 0 := rfl
    ext
    · dsimp only [QuadExt.mul_re]
      rw [hc_re, hc_im]
      simp only [mul_zero, zero_mul, add_zero]
      rw [← Algebra.smul_def c w.re, map_smul, Algebra.smul_def]
    · dsimp only [QuadExt.mul_im]
      rw [hc_re, hc_im]
      simp only [mul_zero, zero_mul, add_zero]
      rw [← Algebra.smul_def c w.im, map_smul]
      simp only [Algebra.smul_def]
      ring

/-- **Leibniz Rule for `quadCoverDerivation` on `QuadExt R 0 (↑F)`**:
whenever `(2 : R) * half = 1` and `D` satisfies the Leibniz rule on `R`, `quadCoverDerivation`
satisfies `D̃(w₁ w₂) = (D̃ w₁) w₂ + w₁ (D̃ w₂)`. -/
theorem quadCoverDerivation_leibniz {k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    {half : R} (h2 : (2 : R) * half = 1) (F : Rˣ) (D : R →ₗ[k] R)
    (hLeib : ∀ x y : R, D (x * y) = D x * y + x * D y)
    (w₁ w₂ : QuadExt R 0 (↑F)) :
    quadCoverDerivation half F D (w₁ * w₂) =
      quadCoverDerivation half F D w₁ * w₂ + w₁ * quadCoverDerivation half F D w₂ := by
  have hF : (↑F : R) * (↑(F⁻¹) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  ext
  · dsimp only [quadCoverDerivation, LinearMap.coe_mk, AddHom.coe_mk, QuadExt.mul_re,
      QuadExt.add_re]
    rw [map_add, hLeib w₁.re w₂.re, hLeib ((↑F : R) * w₁.im) w₂.im, hLeib (↑F : R) w₁.im]
    linear_combination -w₁.im * w₂.im * D (↑F) * ((2 : R) * half * hF + h2)
  · dsimp only [quadCoverDerivation, LinearMap.coe_mk, AddHom.coe_mk, QuadExt.mul_im,
      QuadExt.add_im]
    simp only [zero_mul, add_zero]
    rw [map_add, hLeib w₁.re w₂.im, hLeib w₁.im w₂.re]
    ring

/-- **Discharging `hconst` (`ker(∂|_{A^{0,0}}) = k`) on Geometrically Integral Double Covers
(`X-positive.tex` Lemma `lem:positive-match` & Theorem `thm:positive-profiles`)**:
let `R` be a commutative domain over a quadratically closed field `k` (`∀ c : k, ∃ γ : k, γ² = c`)
with `(2 : R) * half = 1`, let `(D i)_{i : ι}` be `k`-derivations on `R` whose joint kernel on `R`
is `k`, and let `F ∈ Rˣ` be geometrically non-square (`∀ (b : R) (γ : k), b² F = γ² → b = 0`,
verified unconditionally in characteristic zero on the concrete Bar-`45` generic fiber at
`(q, Q, h, H') = (2, 3, 1, 2)` by `knotBar45_charZero_cover_domain_and_nonsquare`). Then the joint
kernel of `quadCoverDerivation half F (D i)` on `QuadExt R 0 (↑F)` is **strictly `k`**. -/
theorem quadCover_joint_derivation_ker_eq_constants
    {ι k R : Type*} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
    {half : R} (h2 : (2 : R) * half = 1) (F : Rˣ)
    (D : ι → (R →ₗ[k] R))
    (hLeib : ∀ (i : ι) (x y : R), D i (x * y) = D i x * y + x * D i y)
    (hR_const : ∀ r : R, (∀ i : ι, D i r = 0) ↔ ∃ c : k, algebraMap k R c = r)
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c)
    (hnon_sq : ∀ (b : R) (γ : k), b ^ 2 * (↑F : R) = algebraMap k R (γ ^ 2) → b = 0)
    (w : QuadExt R 0 (↑F)) :
    (∀ i : ι, quadCoverDerivation half F (D i) w = 0) ↔
      ∃ c : k, @algebraMap k (QuadExt R 0 (↑F)) _ _ (quadCoverAlgebra k R (↑F)) c = w := by
  have hF : (↑F : R) * (↑(F⁻¹) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hd1 : ∀ i : ι, D i 1 = 0 := by
    intro i
    have h := hLeib i 1 1
    simp only [mul_one, one_mul] at h
    have h0 : D i 1 + 0 = D i 1 + D i 1 := by rw [add_zero]; exact h
    exact add_left_cancel h0.symm
  constructor
  · intro hw
    have hre : ∀ i : ι, D i w.re = 0 := fun i => congrArg QuadExt.re (hw i)
    obtain ⟨c, hc⟩ := (hR_const w.re).mp hre
    have him_const : ∀ i : ι, D i (w.im ^ 2 * (↑F : R)) = 0 := by
      intro i
      have hi := congrArg QuadExt.im (hw i)
      dsimp only [quadCoverDerivation, LinearMap.coe_mk, AddHom.coe_mk, QuadExt.zero_im] at hi
      rw [hLeib i (w.im ^ 2) (↑F), sq, hLeib i w.im w.im]
      calc
        (D i w.im * w.im + w.im * D i w.im) * (↑F : R) + w.im * w.im * D i (↑F)
          = 2 * w.im * (↑F : R) * (D i w.im + w.im * half * (↑(F⁻¹) : R) * D i (↑F)) +
              w.im * w.im * D i (↑F) * (1 - ((2 : R) * half) * ((↑F : R) * (↑(F⁻¹) : R))) := by
            ring
        _ = 0 := by
            rw [hi, h2, hF]
            ring
    obtain ⟨c₂, hc₂⟩ := (hR_const (w.im ^ 2 * (↑F : R))).mp him_const
    obtain ⟨γ, hγ⟩ := hquad_closed c₂
    have hsq_eq : w.im ^ 2 * (↑F : R) = algebraMap k R (γ ^ 2) := by
      rw [hγ, hc₂]
    have him0 : w.im = 0 := hnon_sq w.im γ hsq_eq
    refine ⟨c, ?_⟩
    ext
    · exact hc
    · exact him0.symm
  · rintro ⟨c, rfl⟩ i
    have hdc : D i (algebraMap k R c) = 0 := by
      have hsmul : algebraMap k R c = c • (1 : R) := by rw [Algebra.smul_def, mul_one]
      rw [hsmul, map_smul, hd1 i, smul_zero]
    ext
    · exact hdc
    · change D i 0 + (0 : R) * half * (↑(F⁻¹) : R) * D i (↑F) = 0
      simp

/-- **Sharpness — Single Coordinate Derivation vs. Total First-Jet Differential**:
on `MvPolynomial (Fin 2) k` (`[CommRing k] [Nontrivial k]`), the single partial derivative
`pderiv 0` annihilates `X 1`, even though `X 1` is not in the scalar subring `k`. By contrast,
the arc-translation operator `∂ : A_{0, 0} → A_{0, 2}` in `X-positive.tex` Theorem
`thm:positive-profiles` maps into the degree-`2` first-jet module `A_{0, 2}` and tests *all*
coordinate partials jointly (`mvPolynomial_joint_pderiv_eq_zero_iff_const`). -/
theorem single_pderiv_ker_strictly_larger_than_constants (k : Type*) [CommRing k] [Nontrivial k] :
    MvPolynomial.pderiv (0 : Fin 2) (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k) = 0 ∧
      ¬ ∃ c : k, MvPolynomial.C c = (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) k) := by
  refine ⟨?_, ?_⟩
  · simp [MvPolynomial.pderiv_X]
  · rintro ⟨c, hc⟩
    have h1 := congrArg (fun P : MvPolynomial (Fin 2) k => P.coeff (Finsupp.single 1 1)) hc
    have hne : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 1 := by
      intro h0
      have := congrFun (congrArg DFunLike.coe h0) 1
      simp at this
    rw [MvPolynomial.coeff_C, MvPolynomial.coeff_X] at h1
    simp only [hne, ↓reduceIte] at h1
    exact zero_ne_one h1

/-- Total first-jet differential `QuadExt R 0 (↑F) →ₗ[k] (ι → QuadExt R 0 (↑F))` modeling the
arc-algebra translation `∂|_{A_{0, 0}} : A_{0, 0} → A_{0, 2} ≅ ⨁_{i ∈ ι} A_{0, 0} · x_i^{(1)}`
across all local étale coordinate partials `(D i)_{i : ι}` (`X-positive.tex` lines 726–734). -/
def quadCoverFirstJetDifferential {ι k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (half : R) (F : Rˣ) (D : ι → (R →ₗ[k] R)) :
    QuadExt R 0 (↑F) →ₗ[k] (ι → QuadExt R 0 (↑F)) where
  toFun w i := quadCoverDerivation half F (D i) w
  map_add' w₁ w₂ := by funext i; exact map_add (quadCoverDerivation half F (D i)) w₁ w₂
  map_smul' c w := by funext i; exact map_smul (quadCoverDerivation half F (D i)) c w

/-- **Multi-Derivation First-Jet `2^m` Horizontal Kernel Isomorphism
(`X-positive.tex` Theorem `thm:positive-profiles`)**:
composing `quadCover_joint_derivation_ker_eq_constants` directly with
`horizontalKernelMapSignEquiv` yields the `2^m`-dimensional horizontal kernel isomorphism for the
full first-jet differential `quadCoverFirstJetDifferential half F D` (requiring only that the
*joint* kernel `⋂_i ker(D i)` on `R` is `k`, with zero single-derivation quantifier gap). -/
def quadCoverFirstJet_horizontalKernelSignEquiv
    {ι k R : Type*} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
    {half : R} (h2 : (2 : R) * half = 1) (F : Rˣ)
    (D : ι → (R →ₗ[k] R))
    (hLeib : ∀ (i : ι) (x y : R), D i (x * y) = D i x * y + x * D i y)
    (hR_const : ∀ r : R, (∀ i : ι, D i r = 0) ↔ ∃ c : k, algebraMap k R c = r)
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c)
    (hnon_sq : ∀ (b : R) (γ : k), b ^ 2 * (↑F : R) = algebraMap k R (γ ^ 2) → b = 0)
    (m : ℕ) :
    ((Fin m → Bool) → k) ≃ₗ[k]
      LinearMap.ker (profileCoordMap (quadCoverFirstJetDifferential half F D) m) := by
  refine horizontalKernelMapSignEquiv (quadCoverFirstJetDifferential half F D) (fun w => ?_) m
  have hfun : quadCoverFirstJetDifferential half F D w = 0 ↔
      (∀ i : ι, quadCoverDerivation half F (D i) w = 0) :=
    ⟨fun h0 i => congrFun h0 i, fun hall => funext hall⟩
  rw [hfun]
  exact quadCover_joint_derivation_ker_eq_constants h2 F D hLeib hR_const hquad_closed hnon_sq w

/-- Denominator-cleared first-jet differential `F · ∂` on `QuadExt R 0 F` (`a + b Z ↦
(F · D_i a) + (F · D_i b + b · half · D_i F) Z`), defined for *any* `F ∈ R` without requiring
`F` to be invertible in `R`. -/
def scaledQuadCoverFirstJetDifferential {ι k R : Type*} [CommRing k] [CommRing R] [Algebra k R]
    (half F : R) (D : ι → (R →ₗ[k] R)) :
    QuadExt R 0 F →ₗ[k] (ι → QuadExt R 0 F) where
  toFun w i := ⟨F * D i w.re, F * D i w.im + w.im * half * D i F⟩
  map_add' w₁ w₂ := by
    funext i
    dsimp only [Pi.add_apply]
    ext
    · dsimp only [QuadExt.add_re]; rw [map_add]; ring
    · dsimp only [QuadExt.add_im]; rw [map_add]; ring
  map_smul' c w := by
    funext i
    rw [RingHom.id_apply, Pi.smul_apply, Algebra.smul_def, Algebra.smul_def]
    have hc_re : (@algebraMap k (QuadExt R 0 F) _ _ (quadCoverAlgebra k R F) c).re =
        algebraMap k R c := rfl
    have hc_im : (@algebraMap k (QuadExt R 0 F) _ _ (quadCoverAlgebra k R F) c).im = 0 := rfl
    ext
    · dsimp only [QuadExt.mul_re]
      rw [hc_re, hc_im]
      simp only [mul_zero, zero_mul, add_zero]
      rw [← Algebra.smul_def c w.re, map_smul, Algebra.smul_def]
      ring
    · dsimp only [QuadExt.mul_im]
      rw [hc_re, hc_im]
      simp only [mul_zero, zero_mul, add_zero]
      rw [← Algebra.smul_def c w.im, map_smul]
      simp only [Algebra.smul_def]
      ring

/-- **Concrete Polynomial-Base End-to-End `2^m` Horizontal Kernel Isomorphism Discharging
`hR_const` Unconditionally**:
over any quadratically closed characteristic-zero field `k`, for the polynomial base
`R = MvPolynomial ι k` (`D i = pderiv i`) and any nonzero non-square polynomial `F ∈ R` (`F ≠ 0`),
`mvPolynomial_joint_pderiv_eq_zero_iff_const` discharges `hR_const` unconditionally, proving that
`ker(profileCoordMap (scaledQuadCoverFirstJetDifferential (C 2⁻¹) F pderiv) m)` is `k`-linearly
isomorphic to `((Fin m → Bool) → k)` of dimension `2^m`. -/
noncomputable def mvPolynomial_scaledQuadCover_horizontalKernelSignEquiv
    {ι k : Type*} [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c)
    {F : MvPolynomial ι k} (hF_ne : F ≠ 0)
    (hnon_sq : ∀ (b : MvPolynomial ι k) (γ : k),
      b ^ 2 * F = MvPolynomial.C (γ ^ 2) → b = 0)
    (m : ℕ) :
    ((Fin m → Bool) → k) ≃ₗ[k]
      LinearMap.ker (profileCoordMap
        (scaledQuadCoverFirstJetDifferential (MvPolynomial.C (2⁻¹ : k)) F
          (fun i => (MvPolynomial.pderiv i).toLinearMap)) m) := by
  have h2 : (2 : MvPolynomial ι k) * MvPolynomial.C (2⁻¹ : k) = 1 := by
    have h2ne : (2 : k) ≠ 0 := two_ne_zero
    rw [← map_ofNat MvPolynomial.C 2, ← map_mul, mul_inv_cancel₀ h2ne, map_one]
  refine horizontalKernelMapSignEquiv _ (fun w => ?_) m
  constructor
  · intro hw
    have hre : ∀ i : ι, MvPolynomial.pderiv i w.re = 0 := by
      intro i
      have h0 : F * MvPolynomial.pderiv i w.re = 0 := congrArg QuadExt.re (congrFun hw i)
      exact (mul_eq_zero.mp h0).resolve_left hF_ne
    obtain ⟨c, hc⟩ := (mvPolynomial_joint_pderiv_eq_zero_iff_const w.re).mp hre
    have him_const : ∀ i : ι, MvPolynomial.pderiv i (w.im ^ 2 * F) = 0 := by
      intro i
      have hi : F * MvPolynomial.pderiv i w.im +
          w.im * MvPolynomial.C (2⁻¹ : k) * MvPolynomial.pderiv i F = 0 :=
        congrArg QuadExt.im (congrFun hw i)
      rw [Derivation.leibniz (MvPolynomial.pderiv i) (w.im ^ 2) F, sq,
        Derivation.leibniz (MvPolynomial.pderiv i) w.im w.im]
      simp only [smul_eq_mul]
      linear_combination 2 * w.im * hi - w.im * w.im * (MvPolynomial.pderiv i F) * h2
    obtain ⟨c₂, hc₂⟩ := (mvPolynomial_joint_pderiv_eq_zero_iff_const (w.im ^ 2 * F)).mp him_const
    obtain ⟨γ, hγ⟩ := hquad_closed c₂
    have hsq_eq : w.im ^ 2 * F = MvPolynomial.C (γ ^ 2) := by rw [hγ, hc₂]
    have him0 : w.im = 0 := hnon_sq w.im γ hsq_eq
    refine ⟨c, ?_⟩
    apply QuadExt.ext
    · exact hc
    · exact him0.symm
  · rintro ⟨c, rfl⟩
    funext i
    have hdc : MvPolynomial.pderiv i (MvPolynomial.C c : MvPolynomial ι k) = 0 :=
      MvPolynomial.pderiv_C
    apply QuadExt.ext
    · change F * MvPolynomial.pderiv i (MvPolynomial.C c) = 0
      rw [hdc, mul_zero]
    · change F * MvPolynomial.pderiv i 0 +
          0 * MvPolynomial.C (2⁻¹ : k) * MvPolynomial.pderiv i F = 0
      simp

/-- **End-to-End `2^m` Horizontal Kernel Splitting on Geometrically Integral Quadratic Covers
(Single-Derivation Specialization)**:
specializing `quadCover_joint_derivation_ker_eq_constants` to a single derivation `D : R →ₗ[k] R`
with `ker D = k` directly discharges hypothesis `hconst` of `horizontalKernelSignEquiv`
(`FirstJetAndHorizontalKernel.lean`), yielding an explicit `k`-linear
isomorphism `((Fin m → Bool) → k) ≃ₗ[k] ker(profileCoordDerivation D̃ m)` of dimension `2^m`. -/
def quadCover_horizontalKernelSignEquiv
    {k R : Type*} [Field k] [CommRing R] [IsDomain R] [Algebra k R]
    {half : R} (h2 : (2 : R) * half = 1) (F : Rˣ)
    (D : R →ₗ[k] R)
    (hLeib : ∀ x y : R, D (x * y) = D x * y + x * D y)
    (hR_const : ∀ r : R, D r = 0 ↔ ∃ c : k, algebraMap k R c = r)
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c)
    (hnon_sq : ∀ (b : R) (γ : k), b ^ 2 * (↑F : R) = algebraMap k R (γ ^ 2) → b = 0)
    (m : ℕ) :
    ((Fin m → Bool) → k) ≃ₗ[k]
      LinearMap.ker (profileCoordDerivation (quadCoverDerivation half F D) m) := by
  refine horizontalKernelSignEquiv (quadCoverDerivation half F D) (fun w => ?_) m
  have hunit := quadCover_joint_derivation_ker_eq_constants (ι := Unit) h2 F
    (fun _ => D) (fun _ => hLeib) (fun r => by simpa using hR_const r)
    hquad_closed hnon_sq w
  simpa using hunit

/-- **Sharpness Ruling — Unit-Square Reducible Double Covers (`F = r₀²`, `r₀ ∈ Rˣ`) Acquire Extra
Non-Scalar Horizontal Constants**:
when `F = r₀²` is the square of a **unit** `r₀ ∈ Rˣ` (as occurs on any smooth/localized locus where
`F ∈ Rˣ` splits as a square), the non-scalar involution `w = r₀⁻¹ Z ∈ QuadExt R 0 (↑(r₀²))`
satisfies `w² = 1`, `w.im ≠ 0` (so `w ∉ k`), and `quadCoverDerivation half (r₀²) D w = 0` for
*every* `k`-derivation `D` on `R` (contrast with `reducible_nonunit_square_poly_vs_localized`
below when `F = X²` before `X` is inverted). -/
theorem reducible_quadCover_extra_horizontal_constant
    {k R : Type*} [CommRing k] [CommRing R] [Nontrivial R] [Algebra k R]
    {half : R} (h2 : (2 : R) * half = 1) (r₀ : Rˣ)
    (D : R →ₗ[k] R) (hLeib : ∀ x y : R, D (x * y) = D x * y + x * D y) :
    let w : QuadExt R 0 (↑(r₀ ^ 2)) := ⟨0, (↑(r₀⁻¹) : R)⟩
    w ^ 2 = 1 ∧
      w.im ≠ 0 ∧
      quadCoverDerivation half (r₀ ^ 2) D w = 0 := by
  have hr₀ : (↑r₀ : R) * (↑(r₀⁻¹) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hd_inv : D (↑(r₀⁻¹) : R) + (↑(r₀⁻¹) : R) * (↑(r₀⁻¹) : R) * D (↑r₀ : R) = 0 := by
    have hd1 : D 1 = 0 := by
      have h := hLeib 1 1
      simp only [mul_one, one_mul] at h
      have h0 : D 1 + 0 = D 1 + D 1 := by rw [add_zero]; exact h
      exact add_left_cancel h0.symm
    have hprod := hLeib (↑r₀ : R) (↑(r₀⁻¹) : R)
    rw [hr₀, hd1] at hprod
    linear_combination -(↑(r₀⁻¹) : R) * hprod - D (↑(r₀⁻¹) : R) * hr₀
  intro w
  refine ⟨?_, Units.ne_zero (r₀⁻¹), ?_⟩
  · rw [sq w]
    ext
    · dsimp only [w, QuadExt.mul_re, QuadExt.one_re]
      rw [Units.val_pow_eq_pow_val]
      linear_combination ((↑r₀ : R) * (↑(r₀⁻¹) : R) + 1) * hr₀
    · dsimp only [w, QuadExt.mul_im, QuadExt.one_im]
      ring
  · ext
    · exact map_zero D
    · dsimp only [w, quadCoverDerivation, LinearMap.coe_mk, AddHom.coe_mk, QuadExt.zero_im]
      have hval_sq : (↑(r₀ ^ 2) : R) = (↑r₀ : R) * (↑r₀ : R) := by
        rw [Units.val_pow_eq_pow_val, sq]
      have hval_inv_sq : (↑((r₀ ^ 2)⁻¹) : R) = (↑(r₀⁻¹) : R) * (↑(r₀⁻¹) : R) := by
        have hu : (r₀ ^ 2)⁻¹ = r₀⁻¹ * r₀⁻¹ := by rw [sq, mul_inv_rev]
        rw [hu, Units.val_mul]
      rw [hval_sq, hval_inv_sq, hLeib (↑r₀ : R) (↑r₀ : R)]
      linear_combination hd_inv +
        (↑(r₀⁻¹) : R) ^ 2 * D (↑r₀ : R) * ((↑r₀ : R) * (↑(r₀⁻¹) : R)) * h2 +
        (↑(r₀⁻¹) : R) ^ 2 * D (↑r₀ : R) * hr₀

/-- **Contrast Between Non-Unit Square `F = X²` on `k[X]` and Localized Unit Square on `k(X)`**:
on `R = MvPolynomial (Fin 1) k` (`F = (X 0)²`), the cover `QuadExt R 0 F` is reducible
(`(X 0 - Z)(X 0 + Z) = 0` with nonzero factors), yet *before* inverting `X 0` the equation
`b² · (X 0)² = C(γ²)` still forces `b = 0` (so the unlocalized scaled kernel has dimension `2^m` via
`mvPolynomial_scaledQuadCover_horizontalKernelSignEquiv`), whereas *after* localizing into
`FractionRing k[X]` where `X` becomes a unit `r₀`, `w = r₀⁻¹ Z ∉ k` becomes an extra horizontal
constant (`quadCoverDerivation (2⁻¹) (r₀²) D w = 0` for every derivation `D`). -/
theorem reducible_nonunit_square_poly_vs_localized
    (k : Type*) [Field k] [CharZero k] :
    let R := MvPolynomial (Fin 1) k
    let X₀ : R := MvPolynomial.X 0
    let F : R := X₀ ^ 2
    let zMinus : QuadExt R 0 F := ⟨X₀, -1⟩
    let zPlus : QuadExt R 0 F := ⟨X₀, 1⟩
    (zMinus ≠ 0 ∧ zPlus ≠ 0 ∧ zMinus * zPlus = 0) ∧
      (∀ (b : R) (γ : k), b ^ 2 * F = MvPolynomial.C (γ ^ 2) → b = 0) ∧
      (∃ r₀ : (FractionRing k[X])ˣ,
        (↑r₀ : FractionRing k[X]) = algebraMap k[X] (FractionRing k[X]) Polynomial.X ∧
        ∀ (D : FractionRing k[X] →ₗ[k] FractionRing k[X]),
          (∀ x y : FractionRing k[X], D (x * y) = D x * y + x * D y) →
          let w : QuadExt (FractionRing k[X]) 0 (↑(r₀ ^ 2)) := ⟨0, (↑(r₀⁻¹) : FractionRing k[X])⟩
          w ^ 2 = 1 ∧ w.im ≠ 0 ∧
            quadCoverDerivation ((algebraMap k (FractionRing k[X])) (2⁻¹ : k)) (r₀ ^ 2) D w = 0) := by
  intro R X₀ F zMinus zPlus
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro h0
    have him : (-1 : R) = 0 := congrArg QuadExt.im h0
    exact neg_ne_zero.mpr one_ne_zero him
  · intro h0
    have him : (1 : R) = 0 := congrArg QuadExt.im h0
    exact one_ne_zero him
  · apply QuadExt.ext
    · dsimp only [zMinus, zPlus, F, QuadExt.mul_re, QuadExt.zero_re]; ring
    · dsimp only [zMinus, zPlus, F, QuadExt.mul_im, QuadExt.zero_im]; ring
  · intro b γ hb
    let toUni : R →+* k[X] := MvPolynomial.eval₂Hom Polynomial.C (fun _ => Polynomial.X)
    let fromUni : k[X] →+* R := Polynomial.eval₂RingHom MvPolynomial.C X₀
    have hleft : ∀ Q : R, fromUni (toUni Q) = Q := by
      have hcomp : fromUni.comp toUni = RingHom.id R := by
        apply MvPolynomial.ringHom_ext
        · intro c; dsimp only [toUni, fromUni]; simp
        · intro i; fin_cases i
          change fromUni (MvPolynomial.eval₂ Polynomial.C (fun _ => Polynomial.X)
            (MvPolynomial.X (0 : Fin 1))) = MvPolynomial.X (0 : Fin 1)
          dsimp only [fromUni, X₀]
          simp
      intro Q
      exact congrArg (fun f : R →+* R => f Q) hcomp
    have huni : (toUni b) ^ 2 * Polynomial.X ^ 2 = Polynomial.C (γ ^ 2) := by
      have hm := congrArg toUni hb
      rw [map_mul, map_pow] at hm
      have hF_map : toUni F = Polynomial.X ^ 2 := by
        rw [show F = X₀ ^ 2 from rfl, map_pow]
        change (MvPolynomial.eval₂ (Polynomial.C : k →+* k[X]) (fun _ : Fin 1 => Polynomial.X)
          (MvPolynomial.X (0 : Fin 1))) ^ 2 = Polynomial.X ^ 2
        simp
      have hC_map : toUni (MvPolynomial.C (γ ^ 2)) = Polynomial.C (γ ^ 2) := by
        change MvPolynomial.eval₂ (Polynomial.C : k →+* k[X]) (fun _ : Fin 1 => Polynomial.X)
          (MvPolynomial.C (γ ^ 2)) = Polynomial.C (γ ^ 2)
        simp
      rw [hF_map, hC_map] at hm
      exact hm
    by_contra hb_ne
    have htb_ne : toUni b ≠ 0 := by
      intro h0
      apply hb_ne
      rw [← hleft b, h0, map_zero]
    have hX_ne : (Polynomial.X : k[X]) ≠ 0 := Polynomial.X_ne_zero
    have hprod_ne : toUni b * Polynomial.X ≠ 0 := mul_ne_zero htb_ne hX_ne
    have hdeg_lhs : ((toUni b) ^ 2 * Polynomial.X ^ 2).natDegree =
        2 * ((toUni b).natDegree + 1) := by
      have hsq : (toUni b) ^ 2 * Polynomial.X ^ 2 = (toUni b * Polynomial.X) ^ 2 := by ring
      rw [hsq, sq, Polynomial.natDegree_mul hprod_ne hprod_ne,
        Polynomial.natDegree_mul htb_ne hX_ne, Polynomial.natDegree_X]
      omega
    rw [huni, Polynomial.natDegree_C] at hdeg_lhs
    omega
  · let ι : k[X] →+* FractionRing k[X] := algebraMap k[X] (FractionRing k[X])
    have hι_inj : Function.Injective ι := IsFractionRing.injective k[X] (FractionRing k[X])
    have hX_ne : ι Polynomial.X ≠ 0 := fun h0 =>
      Polynomial.X_ne_zero (hι_inj (h0.trans (map_zero ι).symm))
    refine ⟨Units.mk0 (ι Polynomial.X) hX_ne, rfl, fun D hLeib => ?_⟩
    have h2 : (2 : FractionRing k[X]) * (algebraMap k (FractionRing k[X])) (2⁻¹ : k) = 1 := by
      rw [← map_ofNat (algebraMap k (FractionRing k[X])) 2, ← map_mul,
        mul_inv_cancel₀ (two_ne_zero : (2 : k) ≠ 0), map_one]
    exact reducible_quadCover_extra_horizontal_constant h2 (Units.mk0 (ι Polynomial.X) hX_ne) D hLeib

/-- Canonical ring homomorphism `MvPolynomial (Fin 2) k →+* (k[X])[X]` sending `X 0 ↦ T` (inner `X`)
and `X 1 ↦ U` (outer `X`). -/
noncomputable def mvFin2ToIterPoly (k : Type*) [CommRing k] :
    MvPolynomial (Fin 2) k →+* (k[X])[X] :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp Polynomial.C)
    ![Polynomial.C Polynomial.X, Polynomial.X]

/-- Inverse ring homomorphism `(k[X])[X] →+* MvPolynomial (Fin 2) k` sending inner `X ↦ X 0` (`T`)
and outer `X ↦ X 1` (`U`). -/
noncomputable def iterPolyToMvFin2 (k : Type*) [CommRing k] :
    (k[X])[X] →+* MvPolynomial (Fin 2) k :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0))
    (MvPolynomial.X 1)

private theorem mvFin2_iterPoly_inverses (k : Type*) [CommRing k] :
    (iterPolyToMvFin2 k).comp (mvFin2ToIterPoly k) = RingHom.id (MvPolynomial (Fin 2) k) ∧
      (mvFin2ToIterPoly k).comp (iterPolyToMvFin2 k) = RingHom.id ((k[X])[X]) := by
  refine ⟨?_, ?_⟩
  · apply MvPolynomial.ringHom_ext
    · intro c; simp [mvFin2ToIterPoly, iterPolyToMvFin2]
    · intro i; fin_cases i <;> simp [mvFin2ToIterPoly, iterPolyToMvFin2]
  · apply Polynomial.ringHom_ext
    · intro p
      have hp : ((mvFin2ToIterPoly k).comp ((iterPolyToMvFin2 k).comp Polynomial.C)) p =
          Polynomial.C p := by
        refine RingHom.congr_fun ?_ p
        apply Polynomial.ringHom_ext
        · intro c; simp [mvFin2ToIterPoly, iterPolyToMvFin2]
        · simp [mvFin2ToIterPoly, iterPolyToMvFin2]
      exact hp
    · simp [mvFin2ToIterPoly, iterPolyToMvFin2]

private theorem mvFin2ToIterPoly_pderiv_one {k : Type*} [CommRing k]
    (P : MvPolynomial (Fin 2) k) :
    mvFin2ToIterPoly k (MvPolynomial.pderiv (1 : Fin 2) P) =
      (mvFin2ToIterPoly k P).derivative := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hd : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.C c : MvPolynomial (Fin 2) k) = 0 :=
      MvPolynomial.pderiv_C
    rw [hd, map_zero]
    simp [mvFin2ToIterPoly]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, Polynomial.derivative_add]
  | mul_X p i hp =>
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    rcases hi with rfl | rfl
    · rw [Derivation.leibniz (MvPolynomial.pderiv (1 : Fin 2)) p (MvPolynomial.X 0),
        map_add, map_mul, Polynomial.derivative_mul, ← hp]
      simp only [smul_eq_mul, map_mul]
      have h01 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (0 : Fin 2) :
          MvPolynomial (Fin 2) k) = 0 := by
        simp [MvPolynomial.pderiv_X]
      have hx0 : mvFin2ToIterPoly k (MvPolynomial.X (0 : Fin 2)) =
          Polynomial.C (Polynomial.X : k[X]) := by
        simp [mvFin2ToIterPoly]
      rw [h01, hx0, map_zero, Polynomial.derivative_C]
      ring
    · rw [Derivation.leibniz (MvPolynomial.pderiv (1 : Fin 2)) p (MvPolynomial.X 1),
        map_add, map_mul, Polynomial.derivative_mul, ← hp]
      simp only [smul_eq_mul, map_mul]
      have h11 : MvPolynomial.pderiv (1 : Fin 2) (MvPolynomial.X (1 : Fin 2) :
          MvPolynomial (Fin 2) k) = 1 := by
        simp [MvPolynomial.pderiv_X]
      have hx1 : mvFin2ToIterPoly k (MvPolynomial.X (1 : Fin 2)) = Polynomial.X := by
        simp [mvFin2ToIterPoly]
      rw [h11, hx1, map_one, Polynomial.derivative_X]
      ring

private theorem iterPolyToMvFin2_C_pderiv_zero {k : Type*} [CommRing k] (p : k[X]) :
    MvPolynomial.pderiv (0 : Fin 2) (iterPolyToMvFin2 k (Polynomial.C p)) =
      iterPolyToMvFin2 k (Polynomial.C p.derivative) := by
  induction p using Polynomial.induction_on with
  | C c =>
    simp [iterPolyToMvFin2]
  | add f g hf hg =>
    rw [map_add, map_add, map_add, hf, hg, Polynomial.derivative_add, map_add, map_add]
  | monomial n c ih =>
    have hsplit : Polynomial.C c * Polynomial.X ^ (n + 1) =
        (Polynomial.C c * Polynomial.X ^ n) * Polynomial.X := by ring
    have hder_split : (Polynomial.C c * Polynomial.X ^ n * Polynomial.X).derivative =
        (Polynomial.C c * Polynomial.X ^ n).derivative * Polynomial.X +
          (Polynomial.C c * Polynomial.X ^ n) := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_X, mul_one]
    have hx0 : iterPolyToMvFin2 k (Polynomial.C (Polynomial.X : k[X])) =
        MvPolynomial.X (0 : Fin 2) := by
      simp [iterPolyToMvFin2]
    have hd0 : MvPolynomial.pderiv (0 : Fin 2)
        (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) k) = 1 := by
      simp [MvPolynomial.pderiv_X]
    rw [hsplit, hder_split]
    have hlhs : MvPolynomial.pderiv (0 : Fin 2)
        (iterPolyToMvFin2 k (Polynomial.C (Polynomial.C c * Polynomial.X ^ n * Polynomial.X))) =
        iterPolyToMvFin2 k (Polynomial.C (Polynomial.C c * Polynomial.X ^ n)) * 1 +
          MvPolynomial.X (0 : Fin 2) *
            iterPolyToMvFin2 k (Polynomial.C (Polynomial.C c * Polynomial.X ^ n).derivative) := by
      rw [Polynomial.C_mul, map_mul,
        Derivation.leibniz (MvPolynomial.pderiv (0 : Fin 2)), ih, hx0, hd0]
      simp only [smul_eq_mul]
    rw [hlhs]
    simp only [map_add, map_mul, hx0]
    ring

/-- **Joint `(∂/∂T, ∂/∂U)` Rational-Function Constants on Localized Bivariate Charts**:
over any characteristic-zero field `k`, a bivariate fraction `P / S` (`P, S ∈ MvPolynomial (Fin 2) k`,
`S ≠ 0`) has vanishing quotient-rule partial derivatives in *both* `T = X 0` and `U = X 1`
(`∀ i : Fin 2, S * pderiv i P = P * pderiv i S`) if and only if `P = C c * S` for some scalar
`c ∈ k` (bridging `k(T)[U]` localizations to `k` once both `∂/∂T` and `∂/∂U` are enforced). -/
theorem bivariate_quotient_pderiv_eq_zero_iff_const {k : Type*} [Field k] [CharZero k]
    (P S : MvPolynomial (Fin 2) k) (hS : S ≠ 0) :
    (∀ i : Fin 2, S * MvPolynomial.pderiv i P = P * MvPolynomial.pderiv i S) ↔
      ∃ c : k, P = MvPolynomial.C c * S := by
  constructor
  · intro hquot
    let ι : k[X] →+* FractionRing k[X] := algebraMap k[X] (FractionRing k[X])
    have hι_inj : Function.Injective ι := IsFractionRing.injective k[X] (FractionRing k[X])
    let ι₀ : k →+* FractionRing k[X] := ι.comp Polynomial.C
    have : CharZero (FractionRing k[X]) :=
      ⟨fun m n hmn => Nat.cast_injective (R := k) (ι₀.injective (by simpa using hmn))⟩
    obtain ⟨hleft, _⟩ := mvFin2_iterPoly_inverses k
    have hmv_inj : Function.Injective (mvFin2ToIterPoly k) :=
      Function.LeftInverse.injective (fun Q => by
        have h := congrArg (fun f => f Q) hleft
        simpa using h)
    let φ : MvPolynomial (Fin 2) k →+* (FractionRing k[X])[X] :=
      (Polynomial.mapRingHom ι).comp (mvFin2ToIterPoly k)
    have hφ_inj : Function.Injective φ :=
      (Polynomial.map_injective ι hι_inj).comp hmv_inj
    have hφ_der1 : ∀ Q : MvPolynomial (Fin 2) k,
        φ (MvPolynomial.pderiv (1 : Fin 2) Q) = (φ Q).derivative := by
      intro Q
      change Polynomial.map ι (mvFin2ToIterPoly k (MvPolynomial.pderiv 1 Q)) =
        (Polynomial.map ι (mvFin2ToIterPoly k Q)).derivative
      rw [mvFin2ToIterPoly_pderiv_one, Polynomial.derivative_map]
    have hφS_ne : φ S ≠ 0 := fun h0 => hS (hφ_inj (h0.trans (map_zero φ).symm))
    have hU_quot : φ S * (φ P).derivative = φ P * (φ S).derivative := by
      have hm := congrArg φ (hquot 1)
      simp only [map_mul, hφ_der1] at hm
      exact hm
    obtain ⟨g, hg⟩ := (ratFunc_quotient_derivative_eq_zero_iff (φ P) (φ S) hφS_ne).mp hU_quot
    obtain ⟨a, b, hb_mem, hab⟩ := IsFractionRing.div_surjective (A := k[X]) g
    have hb_ne : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb_mem
    have hιb_ne : ι b ≠ 0 := fun h0 => hb_ne (hι_inj (h0.trans (map_zero ι).symm))
    have hg_mul : g * ι b = ι a := by
      rw [← hab]
      exact div_mul_cancel₀ (ι a) hιb_ne
    let A₀ : MvPolynomial (Fin 2) k := iterPolyToMvFin2 k (Polynomial.C a)
    let B₀ : MvPolynomial (Fin 2) k := iterPolyToMvFin2 k (Polynomial.C b)
    have hφ_C : ∀ p : k[X], φ (iterPolyToMvFin2 k (Polynomial.C p)) = Polynomial.C (ι p) := by
      intro p
      obtain ⟨_, hright⟩ := mvFin2_iterPoly_inverses k
      have hr : mvFin2ToIterPoly k (iterPolyToMvFin2 k (Polynomial.C p)) = Polynomial.C p := by
        have h := congrArg (fun f => f (Polynomial.C p)) hright
        simpa using h
      change Polynomial.map ι (mvFin2ToIterPoly k (iterPolyToMvFin2 k (Polynomial.C p))) = _
      rw [hr, Polynomial.map_C]
    have hBP : B₀ * P = A₀ * S := by
      apply hφ_inj
      simp only [map_mul, A₀, B₀, hφ_C, hg]
      rw [← mul_assoc, ← Polynomial.C_mul, mul_comm (ι b) g, hg_mul]
    have hB₀_ne : B₀ ≠ 0 := by
      intro h0
      have hm := congrArg φ h0
      rw [map_zero, hφ_C] at hm
      exact hιb_ne (Polynomial.C_eq_zero.mp hm)
    have hderiv_eq : MvPolynomial.pderiv 0 B₀ * P + B₀ * MvPolynomial.pderiv 0 P =
        MvPolynomial.pderiv 0 A₀ * S + A₀ * MvPolynomial.pderiv 0 S := by
      have hd := congrArg (MvPolynomial.pderiv (0 : Fin 2)) hBP
      simp only [Derivation.leibniz, smul_eq_mul] at hd
      linear_combination hd
    have hrel0 : (B₀ * MvPolynomial.pderiv 0 A₀ - A₀ * MvPolynomial.pderiv 0 B₀) * S ^ 2 = 0 := by
      linear_combination -B₀ * S * hderiv_eq + B₀ * B₀ * (hquot 0) +
        (MvPolynomial.pderiv 0 B₀ * S + B₀ * MvPolynomial.pderiv 0 S) * hBP
    have hS2_ne : S ^ 2 ≠ 0 := pow_ne_zero 2 hS
    have hBA_der : B₀ * MvPolynomial.pderiv 0 A₀ = A₀ * MvPolynomial.pderiv 0 B₀ :=
      sub_eq_zero.mp ((mul_eq_zero.mp hrel0).resolve_right hS2_ne)
    have hba_poly : b * a.derivative = a * b.derivative := by
      dsimp only [A₀, B₀] at hBA_der
      rw [iterPolyToMvFin2_C_pderiv_zero, iterPolyToMvFin2_C_pderiv_zero] at hBA_der
      simp only [← map_mul] at hBA_der
      have hm := congrArg (mvFin2ToIterPoly k) hBA_der
      obtain ⟨_, hright⟩ := mvFin2_iterPoly_inverses k
      have hr1 := congrArg (fun f => f (Polynomial.C (b * a.derivative))) hright
      have hr2 := congrArg (fun f => f (Polynomial.C (a * b.derivative))) hright
      dsimp only [RingHom.comp_apply, RingHom.id_apply] at hr1 hr2
      rw [hr1, hr2] at hm
      exact Polynomial.C_inj.mp hm
    obtain ⟨c, hc⟩ := (ratFunc_quotient_derivative_eq_zero_iff a b hb_ne).mp hba_poly
    have hA₀_eq : A₀ = MvPolynomial.C c * B₀ := by
      dsimp only [A₀, B₀]
      rw [hc, Polynomial.C_mul, map_mul]
      congr 1
      simp [iterPolyToMvFin2]
    rw [hA₀_eq] at hBP
    have hmul_eq : B₀ * P = B₀ * (MvPolynomial.C c * S) := by linear_combination hBP
    exact ⟨c, mul_left_cancel₀ hB₀_ne hmul_eq⟩
  · rintro ⟨c, rfl⟩ i
    have hdc : MvPolynomial.pderiv i (MvPolynomial.C c : MvPolynomial (Fin 2) k) = 0 :=
      MvPolynomial.pderiv_C
    rw [Derivation.leibniz (MvPolynomial.pderiv i) (MvPolynomial.C c) S, hdc]
    simp only [smul_eq_mul]
    ring

/-- Denominator-cleared bivariate Bar-`45` cover polynomial `T⁴ · F(T, U) ∈ (k[X])[X]`
(`(T² U Z)² = T⁴ F(T, U)`), clearing the `T⁻⁴` poles of `knotBar45FiberQuartic` by the square factor
`T⁴ = (T²)²` (`X-param.tex` §3.3). -/
noncomputable def knotBar45PolyTU {k : Type*} [Field k] (q Q h Hp : k) : (k[X])[X] :=
  let dQ_inv : k[X] := Polynomial.C ((Q - Q⁻¹)⁻¹)
  let α : k[X] := Polynomial.C (-Q⁻¹) * dQ_inv
  let β : k[X] := Polynomial.C Q * dQ_inv
  let γ : k[X] := -dQ_inv
  let ε : k[X] := dQ_inv
  let AT : k[X] := knotBarAT q h
  let BT : k[X] := knotBarBT q Q h Hp
  let T : k[X] := Polynomial.X
  quarticPoly (α ^ 2 * T ^ 2 * AT)
    (4 * γ * T ^ 4)
    (2 * α * β * T * AT * BT - 4 * T ^ 2 * AT - 8 * T ^ 4)
    (4 * ε * T ^ 3 * BT)
    (β ^ 2 * AT * BT ^ 2)

/-- Denominator-cleared bivariate Bar-`45` cover polynomial in `MvPolynomial (Fin 2) k`
(`X 0 = T`, `X 1 = U`). -/
noncomputable def knotBar45BivariatePoly {k : Type*} [Field k] (q Q h Hp : k) :
    MvPolynomial (Fin 2) k :=
  iterPolyToMvFin2 k (knotBar45PolyTU q Q h Hp)

private theorem quarticPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a₄ a₃ a₂ a₁ a₀ : R) :
    Polynomial.map f (quarticPoly a₄ a₃ a₂ a₁ a₀) =
      quarticPoly (f a₄) (f a₃) (f a₂) (f a₁) (f a₀) := by
  unfold quarticPoly
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X]

private theorem C_mul_quarticPoly {R : Type*} [CommRing R] (u a₄ a₃ a₂ a₁ a₀ : R) :
    Polynomial.C u * quarticPoly a₄ a₃ a₂ a₁ a₀ =
      quarticPoly (u * a₄) (u * a₃) (u * a₂) (u * a₁) (u * a₀) := by
  unfold quarticPoly
  simp only [mul_add, ← mul_assoc, ← Polynomial.C_mul]

private theorem map_knotBar45PolyTU {k : Type*} [Field k] (q Q h Hp : k)
    (hT_ne : (algebraMap k[X] (FractionRing k[X])) Polynomial.X ≠ 0) :
    Polynomial.map (algebraMap k[X] (FractionRing k[X])) (knotBar45PolyTU q Q h Hp) =
      Polynomial.C (((algebraMap k[X] (FractionRing k[X])) Polynomial.X) ^ 4) *
        knotBar45FiberQuartic q Q h Hp := by
  have hT2_def : (((algebraMap k[X] (FractionRing k[X])) Polynomial.X) ^ 2)⁻¹ =
      ((algebraMap k[X] (FractionRing k[X])) Polynomial.X)⁻¹ *
        ((algebraMap k[X] (FractionRing k[X])) Polynomial.X)⁻¹ := by
    rw [sq, mul_inv_rev]
  unfold knotBar45PolyTU knotBar45FiberQuartic
  dsimp only
  rw [quarticPoly_map, C_mul_quarticPoly]
  generalize knotBarAT q h = AT_poly
  generalize knotBarBT q Q h Hp = BT_poly
  change quarticPoly _ _ _ _ _ = quarticPoly _ _ _ _ _
  have h1' : (algebraMap k[X] (FractionRing k[X]))
        ((Polynomial.C (-Q⁻¹) * Polynomial.C ((Q - Q⁻¹)⁻¹)) ^ 2 *
          Polynomial.X ^ 2 * AT_poly) =
      ((algebraMap k[X] (FractionRing k[X])) Polynomial.X) ^ 4 *
        (((((algebraMap k[X] (FractionRing k[X])).comp Polynomial.C) (-Q⁻¹) *
            ((algebraMap k[X] (FractionRing k[X])).comp Polynomial.C) ((Q - Q⁻¹)⁻¹)) ^ 2) *
          ((algebraMap k[X] (FractionRing k[X])) AT_poly *
            (((algebraMap k[X] (FractionRing k[X])) Polynomial.X) ^ 2)⁻¹)) := by
    dsimp only [RingHom.comp_apply]
    simp only [map_mul, map_pow]
    rw [hT2_def]
    field_simp [hT_ne]
  have h2 : (algebraMap k[X] (FractionRing k[X]))
        (4 * -Polynomial.C ((Q - Q⁻¹)⁻¹) * Polynomial.X ^ 4) =
      ((algebraMap k[X] (FractionRing k[X])) Polynomial.X) ^ 4 *
        (4 * -((algebraMap k[X] (FractionRing k[X])).comp Polynomial.C) ((Q - Q⁻¹)⁻¹)) := by
    dsimp only [RingHom.comp_apply]
    simp only [map_mul, map_pow, map_neg, map_ofNat]
    ring
  have h3 : (algebraMap k[X] (FractionRing k[X]))
        (2 * (Polynomial.C (-Q⁻¹) * Polynomial.C ((Q - Q⁻¹)⁻¹)) *
            (Polynomial.C Q * Polynomial.C ((Q - Q⁻¹)⁻¹)) * Polynomial.X * AT_poly * BT_poly -
          4 * Polynomial.X ^ 2 * AT_poly - 8 * Polynomial.X ^ 4) =
      ((algebraMap k[X] (FractionRing k[X])) Polynomial.X) ^ 4 *
        (2 * (((algebraMap k[X] (FractionRing k[X])).comp Polynomial.C) (-Q⁻¹) *
              ((algebraMap k[X] (FractionRing k[X])).comp Polynomial.C) ((Q - Q⁻¹)⁻¹)) *
            (((algebraMap k[X] (FractionRing k[X])).comp Polynomial.C) Q *
              ((algebraMap k[X] (FractionRing k[X])).comp Polynomial.C) ((Q - Q⁻¹)⁻¹)) *
            ((algebraMap k[X] (FractionRing k[X])) AT_poly *
              (((algebraMap k[X] (FractionRing k[X])) Polynomial.X) ^ 2)⁻¹) *
            ((algebraMap k[X] (FractionRing k[X])) BT_poly *
              ((algebraMap k[X] (FractionRing k[X])) Polynomial.X)⁻¹) -
          4 * ((algebraMap k[X] (FractionRing k[X])) AT_poly *
            (((algebraMap k[X] (FractionRing k[X])) Polynomial.X) ^ 2)⁻¹) - 8) := by
    dsimp only [RingHom.comp_apply]
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    rw [hT2_def]
    field_simp [hT_ne]
  have h4 : (algebraMap k[X] (FractionRing k[X]))
        (4 * Polynomial.C ((Q - Q⁻¹)⁻¹) * Polynomial.X ^ 3 * BT_poly) =
      ((algebraMap k[X] (FractionRing k[X])) Polynomial.X) ^ 4 *
        (4 * ((algebraMap k[X] (FractionRing k[X])).comp Polynomial.C) ((Q - Q⁻¹)⁻¹) *
          ((algebraMap k[X] (FractionRing k[X])) BT_poly *
            ((algebraMap k[X] (FractionRing k[X])) Polynomial.X)⁻¹)) := by
    dsimp only [RingHom.comp_apply]
    simp only [map_mul, map_pow, map_ofNat]
    field_simp [hT_ne]
  have h5 : (algebraMap k[X] (FractionRing k[X]))
        ((Polynomial.C Q * Polynomial.C ((Q - Q⁻¹)⁻¹)) ^ 2 * AT_poly * BT_poly ^ 2) =
      ((algebraMap k[X] (FractionRing k[X])) Polynomial.X) ^ 4 *
        (((((algebraMap k[X] (FractionRing k[X])).comp Polynomial.C) Q *
            ((algebraMap k[X] (FractionRing k[X])).comp Polynomial.C) ((Q - Q⁻¹)⁻¹)) ^ 2) *
          ((algebraMap k[X] (FractionRing k[X])) AT_poly *
            (((algebraMap k[X] (FractionRing k[X])) Polynomial.X) ^ 2)⁻¹) *
          ((algebraMap k[X] (FractionRing k[X])) BT_poly *
            ((algebraMap k[X] (FractionRing k[X])) Polynomial.X)⁻¹) ^ 2) := by
    dsimp only [RingHom.comp_apply]
    simp only [map_mul, map_pow]
    rw [hT2_def]
    field_simp [hT_ne]
  rw [h1', h2, h3, h4, h5]

/-- **Unconditional Characteristic-Zero Domain & Non-Squareness of the Concrete Bivariate Bar-`45`
Polynomial Cover over `(T, U)`**:
for *every* characteristic-zero field `k` (including algebraically closed `k`),
`F̃ = knotBar45BivariatePoly (2 : k) 3 1 2 ∈ MvPolynomial (Fin 2) k` is nonzero, defines an
integral-domain double cover `QuadExt (MvPolynomial (Fin 2) k) 0 F̃`, and satisfies
`B² · F̃ = C(γ²) → B = 0` for all `B ∈ MvPolynomial (Fin 2) k` and `γ ∈ k`. -/
theorem knotBar45Bivariate_domain_and_nonsquare (k : Type*) [Field k] [CharZero k] :
    let Fbiv := knotBar45BivariatePoly (2 : k) 3 1 2
    Fbiv ≠ 0 ∧
      (∀ A B : MvPolynomial (Fin 2) k, B ≠ 0 → A ^ 2 ≠ Fbiv * B ^ 2) ∧
      (∀ w₁ w₂ : QuadExt (MvPolynomial (Fin 2) k) 0 Fbiv,
        w₁ * w₂ = 0 → w₁ = 0 ∨ w₂ = 0) ∧
      (∀ (B : MvPolynomial (Fin 2) k) (γ : k),
        B ^ 2 * Fbiv = MvPolynomial.C (γ ^ 2) → B = 0) := by
  intro Fbiv
  let ι : k[X] →+* FractionRing k[X] := algebraMap k[X] (FractionRing k[X])
  have hι_inj : Function.Injective ι := IsFractionRing.injective k[X] (FractionRing k[X])
  let T : FractionRing k[X] := ι Polynomial.X
  have hT_ne : T ≠ 0 := fun h0 =>
    Polynomial.X_ne_zero (hι_inj (h0.trans (map_zero ι).symm))
  obtain ⟨hleft, hright⟩ := mvFin2_iterPoly_inverses k
  have hmv_inj : Function.Injective (mvFin2ToIterPoly k) :=
    Function.LeftInverse.injective (fun Q => by
      have h := congrArg (fun f => f Q) hleft
      simpa using h)
  let φ : MvPolynomial (Fin 2) k →+* (FractionRing k[X])[X] :=
    (Polynomial.mapRingHom ι).comp (mvFin2ToIterPoly k)
  have hφ_inj : Function.Injective φ :=
    (Polynomial.map_injective ι hι_inj).comp hmv_inj
  have hφ_Fbiv : φ Fbiv = Polynomial.C (T ^ 4) * knotBar45FiberQuartic (2 : k) 3 1 2 := by
    have hr : mvFin2ToIterPoly k Fbiv = knotBar45PolyTU (2 : k) 3 1 2 := by
      have h := congrArg (fun f => f (knotBar45PolyTU (2 : k) 3 1 2)) hright
      simpa [Fbiv, knotBar45BivariatePoly] using h
    change Polynomial.map ι (mvFin2ToIterPoly k Fbiv) = _
    rw [hr]
    exact map_knotBar45PolyTU (2 : k) 3 1 2 hT_ne
  obtain ⟨hfiber_noratio, _, hfiber_nonsq⟩ := knotBar45_charZero_cover_domain_and_nonsquare k
  have hCT2_ne : (Polynomial.C (T ^ 2) : (FractionRing k[X])[X]) ≠ 0 := by
    intro h0
    exact pow_ne_zero 2 hT_ne (Polynomial.C_inj.mp (h0.trans Polynomial.C_0.symm))
  have hno_ratio : ∀ A B : MvPolynomial (Fin 2) k, B ≠ 0 → A ^ 2 ≠ Fbiv * B ^ 2 := by
    intro A B hB hAB
    have hφB_ne : φ B ≠ 0 := fun h0 => hB (hφ_inj (h0.trans (map_zero φ).symm))
    have hTB_ne : Polynomial.C (T ^ 2) * φ B ≠ 0 := mul_ne_zero hCT2_ne hφB_ne
    have hm := congrArg φ hAB
    rw [map_pow, map_mul, map_pow, hφ_Fbiv] at hm
    have hsq : (φ A) ^ 2 = knotBar45FiberQuartic (2 : k) 3 1 2 *
        (Polynomial.C (T ^ 2) * φ B) ^ 2 := by
      have hC4 : (Polynomial.C (T ^ 4) : (FractionRing k[X])[X]) =
          (Polynomial.C (T ^ 2)) ^ 2 := by
        rw [← Polynomial.C_pow]; congr 1; ring
      rw [hm, hC4]; ring
    exact hfiber_noratio (φ A) (Polynomial.C (T ^ 2) * φ B) hTB_ne hsq
  have hFbiv_ne : Fbiv ≠ 0 := by
    intro h0
    apply hno_ratio 0 1 one_ne_zero
    rw [h0, zero_mul, sq, zero_mul]
  refine ⟨hFbiv_ne, hno_ratio, (quadCover_noZeroDivisors_iff_no_square_ratio Fbiv).mpr hno_ratio, ?_⟩
  intro B γ hBγ
  have hm := congrArg φ hBγ
  rw [map_mul, map_pow, hφ_Fbiv] at hm
  have hC4 : (Polynomial.C (T ^ 4) : (FractionRing k[X])[X]) =
      (Polynomial.C (T ^ 2)) ^ 2 := by
    rw [← Polynomial.C_pow]; congr 1; ring
  have hγ_map : φ (MvPolynomial.C (γ ^ 2)) =
      Polynomial.C (((ι.comp Polynomial.C) γ) ^ 2) := by
    simp [φ, mvFin2ToIterPoly]
  rw [hC4, hγ_map] at hm
  have hsq : (Polynomial.C (T ^ 2) * φ B) ^ 2 * knotBar45FiberQuartic (2 : k) 3 1 2 =
      Polynomial.C (((ι.comp Polynomial.C) γ) ^ 2) := by
    linear_combination hm
  have hTB0 := hfiber_nonsq (Polynomial.C (T ^ 2) * φ B) ((ι.comp Polynomial.C) γ) hsq
  have hφB0 : φ B = 0 := (mul_eq_zero.mp hTB0).resolve_left hCT2_ne
  exact hφ_inj (hφB0.trans (map_zero φ).symm)

/-- **Concrete End-to-End `2^m` Horizontal Kernel Isomorphism on the Bivariate Bar-`45` Cover
with Both `(∂/∂T, ∂/∂U)` Enforced**:
synthesizing `knotBar45Bivariate_domain_and_nonsquare` and
`mvPolynomial_scaledQuadCover_horizontalKernelSignEquiv` over *any* quadratically closed
characteristic-zero field `k` (such as `ℂ` or `ℚ̄`) discharges `hF_ne`, `hnon_sq`, and `hR_const`
simultaneously on the concrete Bar-`45` bivariate cover over `(T, U)`, yielding an unconditional
`2^m`-dimensional `k`-linear isomorphism onto its first-jet horizontal kernel. -/
noncomputable def knotBar45_concrete_bivariate_horizontalKernelSignEquiv
    {k : Type*} [Field k] [CharZero k]
    (hquad_closed : ∀ c : k, ∃ γ : k, γ ^ 2 = c)
    (m : ℕ) :
    ((Fin m → Bool) → k) ≃ₗ[k]
      LinearMap.ker (profileCoordMap
        (scaledQuadCoverFirstJetDifferential (MvPolynomial.C (2⁻¹ : k))
          (knotBar45BivariatePoly (2 : k) 3 1 2)
          (fun i => (MvPolynomial.pderiv i).toLinearMap)) m) :=
  mvPolynomial_scaledQuadCover_horizontalKernelSignEquiv hquad_closed
    (knotBar45Bivariate_domain_and_nonsquare k).1
    (knotBar45Bivariate_domain_and_nonsquare k).2.2.2 m

/-- Block lower-triangular jet-order-`N` Jacobian map
`((Fin (N + 1) → W) →ₗ[A] (Fin (N + 1) → E))` sending `(w_0, ..., w_N)` to
`m ↦ J₀(w_m) + ∑_{r < m} L_{m, r}(w_r)` (`X-positive.tex` Lemma `lem:positive-match`,
"Matching to all orders"). -/
def blockLowerTriJetMap {A W E : Type*} [CommRing A] [AddCommGroup W] [AddCommGroup E]
    [Module A W] [Module A E]
    (J₀ : W →ₗ[A] E) (L : ℕ → ℕ → (W →ₗ[A] E)) (N : ℕ) :
    (Fin (N + 1) → W) →ₗ[A] (Fin (N + 1) → E) where
  toFun w m :=
    J₀ (w m) + ∑ r : Fin (N + 1), if r.1 < m.1 then L m.1 r.1 (w r) else 0
  map_add' w₁ w₂ := by
    ext m
    dsimp only [Pi.add_apply]
    rw [map_add J₀]
    have hsum : (∑ r : Fin (N + 1), if r.1 < m.1 then L m.1 r.1 (w₁ r + w₂ r) else 0) =
        (∑ r : Fin (N + 1), if r.1 < m.1 then L m.1 r.1 (w₁ r) else 0) +
          (∑ r : Fin (N + 1), if r.1 < m.1 then L m.1 r.1 (w₂ r) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      split_ifs
      · exact map_add (L m.1 r.1) (w₁ r) (w₂ r)
      · exact (add_zero 0).symm
    rw [hsum]
    abel
  map_smul' a w := by
    ext m
    dsimp only [Pi.smul_apply]
    rw [RingHom.id_apply, smul_add, map_smul J₀]
    congr 1
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun r _ => ?_)
    split_ifs
    · exact map_smul (L m.1 r.1) a (w r)
    · exact (smul_zero a).symm

/-- **All-Order Jet Jacobian Surjectivity (`X-positive.tex` Lemma `lem:positive-match`)**:
whenever the order-zero matching Jacobian `J₀ : W →ₗ[A] E` admits a right inverse `R₀ : E →ₗ[A] W`
(`∀ e, J₀ (R₀ e) = e`, e.g. rank `11` in `15` variables), `blockLowerTriJetMap J₀ L N` is
surjective at **every** finite jet order `N ∈ ℕ`. -/
theorem blockLowerTriJetMap_surjective {A W E : Type*} [CommRing A]
    [AddCommGroup W] [AddCommGroup E] [Module A W] [Module A E]
    (J₀ : W →ₗ[A] E) (R₀ : E →ₗ[A] W) (hR₀ : ∀ e : E, J₀ (R₀ e) = e)
    (L : ℕ → ℕ → (W →ₗ[A] E)) (N : ℕ) :
    Function.Surjective (blockLowerTriJetMap J₀ L N) := by
  intro target
  have hstep : ∀ k : ℕ, k ≤ N + 1 →
      ∃ w : Fin (N + 1) → W, ∀ m : Fin (N + 1), m.1 < k →
        blockLowerTriJetMap J₀ L N w m = target m := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨0, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨wPrev, hwPrev⟩ := ih (by omega)
      let mkFin : Fin (N + 1) := ⟨k, hk⟩
      let corr : E := ∑ r : Fin (N + 1), if r.1 < k then L k r.1 (wPrev r) else 0
      let wNew : Fin (N + 1) → W := Function.update wPrev mkFin (R₀ (target mkFin - corr))
      refine ⟨wNew, fun m hm => ?_⟩
      by_cases hmk : m.1 < k
      · have hm_ne : m ≠ mkFin := fun h => by
          have : m.1 = k := congrArg Fin.val h
          omega
        have heq_row : blockLowerTriJetMap J₀ L N wNew m =
            blockLowerTriJetMap J₀ L N wPrev m := by
          dsimp only [blockLowerTriJetMap, LinearMap.coe_mk, AddHom.coe_mk, wNew]
          rw [Function.update_of_ne hm_ne]
          congr 1
          refine Finset.sum_congr rfl (fun r _ => ?_)
          split_ifs with hrm
          · have hr_ne : r ≠ mkFin := fun h => by
              have : r.1 = k := congrArg Fin.val h
              omega
            rw [Function.update_of_ne hr_ne]
          · rfl
        rw [heq_row]
        exact hwPrev m hmk
      · have hm_val : m.1 = k := by omega
        have hm_eq : m = mkFin := Fin.ext hm_val
        subst hm_eq
        dsimp only [blockLowerTriJetMap, LinearMap.coe_mk, AddHom.coe_mk, wNew]
        rw [Function.update_self, hR₀]
        have hsum_eq :
            (∑ r : Fin (N + 1),
              if r.1 < k then
                L k r.1 (Function.update wPrev mkFin (R₀ (target mkFin - corr)) r)
              else 0) = corr := by
          dsimp only [corr]
          refine Finset.sum_congr rfl (fun r _ => ?_)
          split_ifs with hrk
          · have hr_ne : r ≠ mkFin := fun h => by
              have : r.1 = k := congrArg Fin.val h
              omega
            rw [Function.update_of_ne hr_ne]
          · rfl
        change target mkFin - corr +
            (∑ r : Fin (N + 1),
              if r.1 < k then
                L k r.1 (Function.update wPrev mkFin (R₀ (target mkFin - corr)) r)
              else 0) = target mkFin
        rw [hsum_eq, sub_add_cancel]
  obtain ⟨w, hw⟩ := hstep (N + 1) (le_refl _)
  refine ⟨w, ?_⟩
  ext m
  exact hw m m.2

/-- **Explicit Kernel Isomorphism `ker(blockLowerTriJetMap J₀ L N) ≃ₗ[A] (Fin (N + 1) → ker J₀)`**:
given a right inverse `R₀` of `J₀` (`J₀ ∘ R₀ = id`), the tangent jet kernel at truncation order `N`
is canonically `A`-linearly isomorphic to `(N + 1)` copies of `ker J₀` (giving rank `4 (N + 1)` for
the smooth matched fourfold of `X-positive.tex` Lemma `lem:positive-match`). -/
def blockLowerTriJetKerEquiv {A W E : Type*} [CommRing A]
    [AddCommGroup W] [AddCommGroup E] [Module A W] [Module A E]
    (J₀ : W →ₗ[A] E) (R₀ : E →ₗ[A] W) (hR₀ : ∀ e : E, J₀ (R₀ e) = e)
    (L : ℕ → ℕ → (W →ₗ[A] E)) (N : ℕ) :
    LinearMap.ker (blockLowerTriJetMap J₀ L N) ≃ₗ[A] (Fin (N + 1) → LinearMap.ker J₀) := by
  let projKer : W →ₗ[A] LinearMap.ker J₀ :=
    { toFun := fun x => ⟨x - R₀ (J₀ x), by rw [LinearMap.mem_ker, map_sub, hR₀, sub_self]⟩
      map_add' := fun x y => by
        apply Subtype.ext
        change (x + y) - R₀ (J₀ (x + y)) = (x - R₀ (J₀ x)) + (y - R₀ (J₀ y))
        rw [map_add, map_add]
        abel
      map_smul' := fun a x => by
        apply Subtype.ext
        change (a • x - R₀ (J₀ (a • x))) = a • (x - R₀ (J₀ x))
        rw [map_smul, map_smul, smul_sub] }
  let buildRec : ((Fin (N + 1) → LinearMap.ker J₀)) → ℕ → (Fin (N + 1) → W) :=
    fun u => Nat.rec (fun _ => 0) (fun k wPrev =>
      if hk : k < N + 1 then
        let mkFin : Fin (N + 1) := ⟨k, hk⟩
        let corr : E := ∑ r : Fin (N + 1), if r.1 < k then L k r.1 (wPrev r) else 0
        Function.update wPrev mkFin ((u mkFin).1 - R₀ corr)
      else wPrev)
  have hbuild_stable : ∀ (u : Fin (N + 1) → LinearMap.ker J₀) (k : ℕ) (m : Fin (N + 1)),
      m.1 < k → buildRec u k m =
        (u m).1 - R₀ (∑ r : Fin (N + 1), if r.1 < m.1 then L m.1 r.1 (buildRec u m.1 r) else 0) ∧
      ∀ s : ℕ, m.1 < s → buildRec u s m = buildRec u (m.1 + 1) m := by
    intro u
    have hstab : ∀ (s : ℕ) (m : Fin (N + 1)), m.1 < s →
        buildRec u s m = buildRec u (m.1 + 1) m := by
      intro s
      induction s with
      | zero => intro m hm; exact absurd hm (Nat.not_lt_zero _)
      | succ s ih =>
        intro m hm
        by_cases hms : m.1 < s
        · have hstep_s : buildRec u (s + 1) m = buildRec u s m := by
            dsimp only [buildRec]
            split_ifs with hsN
            · have hne : m ≠ ⟨s, hsN⟩ := fun h => by
                have : m.1 = s := congrArg Fin.val h
                omega
              exact Function.update_of_ne hne _ _
            · rfl
          rw [hstep_s, ih m hms]
        · have heq : s = m.1 := by omega
          subst heq
          rfl
    intro k m hmk
    refine ⟨?_, fun s hs => hstab s m hs⟩
    rw [hstab k m hmk]
    dsimp only [buildRec]
    simp only [m.2, ↓reduceDIte]
    have hm_eta : (⟨m.1, m.2⟩ : Fin (N + 1)) = m := Fin.ext rfl
    rw [hm_eta, Function.update_self]
  have hbuild_ker : ∀ u : Fin (N + 1) → LinearMap.ker J₀,
      buildRec u (N + 1) ∈ LinearMap.ker (blockLowerTriJetMap J₀ L N) := by
    intro u
    rw [LinearMap.mem_ker]
    ext m
    obtain ⟨hform, _⟩ := hbuild_stable u (N + 1) m m.2
    dsimp only [blockLowerTriJetMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    have hsum_eq : (∑ r : Fin (N + 1), if r.1 < m.1 then L m.1 r.1 (buildRec u (N + 1) r) else 0) =
        (∑ r : Fin (N + 1), if r.1 < m.1 then L m.1 r.1 (buildRec u m.1 r) else 0) := by
      refine Finset.sum_congr rfl (fun r _ => ?_)
      split_ifs with hrm
      · have hsr := (hbuild_stable u (N + 1) r r.2).2
        rw [hsr (N + 1) r.2, (hsr m.1 hrm).symm]
      · rfl
    rw [hform, hsum_eq, map_sub, LinearMap.mem_ker.mp (u m).2, hR₀, zero_sub, neg_add_cancel]
  have huniq : ∀ w₁ w₂ : Fin (N + 1) → W,
      w₁ ∈ LinearMap.ker (blockLowerTriJetMap J₀ L N) →
      w₂ ∈ LinearMap.ker (blockLowerTriJetMap J₀ L N) →
      (fun m => projKer (w₁ m)) = (fun m => projKer (w₂ m)) →
      w₁ = w₂ := by
    intro w₁ w₂ hw₁ hw₂ hproj
    have hind : ∀ k : ℕ, ∀ m : Fin (N + 1), m.1 < k → w₁ m = w₂ m := by
      intro k
      induction k with
      | zero => intro m hm; exact absurd hm (Nat.not_lt_zero _)
      | succ k ih =>
        intro m hm
        by_cases hmk : m.1 < k
        · exact ih m hmk
        · have hm_val : m.1 = k := by omega
          have hsum_eq : (∑ r : Fin (N + 1), if r.1 < m.1 then L m.1 r.1 (w₁ r) else 0) =
              (∑ r : Fin (N + 1), if r.1 < m.1 then L m.1 r.1 (w₂ r) else 0) := by
            refine Finset.sum_congr rfl (fun r _ => ?_)
            split_ifs with hrm
            · rw [ih r (by omega)]
            · rfl
          have hJ₁ : J₀ (w₁ m) = -(∑ r : Fin (N + 1), if r.1 < m.1 then L m.1 r.1 (w₁ r) else 0) := by
            have h0 := congrFun (LinearMap.mem_ker.mp hw₁) m
            dsimp only [blockLowerTriJetMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
            exact eq_neg_of_add_eq_zero_left h0
          have hJ₂ : J₀ (w₂ m) = -(∑ r : Fin (N + 1), if r.1 < m.1 then L m.1 r.1 (w₂ r) else 0) := by
            have h0 := congrFun (LinearMap.mem_ker.mp hw₂) m
            dsimp only [blockLowerTriJetMap, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at h0
            exact eq_neg_of_add_eq_zero_left h0
          have hJ_eq : J₀ (w₁ m) = J₀ (w₂ m) := by rw [hJ₁, hJ₂, hsum_eq]
          have hp_eq : (projKer (w₁ m)).1 = (projKer (w₂ m)).1 :=
            congrArg Subtype.val (congrFun hproj m)
          dsimp only [projKer, LinearMap.coe_mk, AddHom.coe_mk] at hp_eq
          rw [hJ_eq] at hp_eq
          exact sub_left_inj.mp hp_eq
    ext m
    exact hind (N + 1) m m.2
  have hright : ∀ u : Fin (N + 1) → LinearMap.ker J₀,
      (fun m => projKer (buildRec u (N + 1) m)) = u := by
    intro u
    funext m
    apply Subtype.ext
    obtain ⟨hform, _⟩ := hbuild_stable u (N + 1) m m.2
    change buildRec u (N + 1) m - R₀ (J₀ (buildRec u (N + 1) m)) = (u m).1
    rw [hform, map_sub, LinearMap.mem_ker.mp (u m).2, hR₀, zero_sub, map_neg]
    abel
  refine
    { toFun := fun w m => projKer (w.1 m)
      map_add' := fun w₁ w₂ => funext (fun m => map_add projKer (w₁.1 m) (w₂.1 m))
      map_smul' := fun a w => funext (fun m => map_smul projKer a (w.1 m))
      invFun := fun u => ⟨buildRec u (N + 1), hbuild_ker u⟩
      left_inv := fun w =>
        Subtype.ext (huniq _ _ (hbuild_ker (fun m => projKer (w.1 m))) w.2
          (hright (fun m => projKer (w.1 m))))
      right_inv := hright }

end MatchRingConstantsAndAllOrderJets

/-! ## Section 3: Spatial Disk Integration Shifts, Simplicial Prism Insertion, and Bar Survival -/

section SpatialDiskAndPrismFiltration

/-- Band right-adjoint twice-quantum-shift `2 d(p → p') = |p| - |p'|` (`F-integrate.tex`
Theorem `thm:integration`(2)). -/
def bandTwiceQuantumShift (p p' : ℤ) : ℤ :=
  p - p'

/-- **Spatial Disk Integration Cap & Pasting Quantum-Shift Audit (`F-integrate.tex` Thm 1.1)**:
1. Band reversal negates `bandTwiceQuantumShift`,
2. Stacking bands `p → p' → p''` adds shifts (`d(p → p') + d(p' → p'') = d(p → p'')`), and
3. The product-cap shift `-|p|` (`M × I` evaluation `{-|p|/2}`) cancels the 3-face pasting shift
   `+|p|` (`{+|p|/2}`), preserving `(h, q) = (0, 0)` and `δ = h + q = 0` on transverse length-zero
   fillings. -/
theorem spatial_disk_cap_pasting_shift_audit (p p' p'' : ℤ) :
    bandTwiceQuantumShift p' p = -bandTwiceQuantumShift p p' ∧
      bandTwiceQuantumShift p p' + bandTwiceQuantumShift p' p'' =
        bandTwiceQuantumShift p p'' ∧
      (-p) + p = 0 := by
  unfold bandTwiceQuantumShift
  refine ⟨by ring, by ring, by ring⟩

/-- Single basis-term action of the simplicial prism word-insertion operator
`e_c ↦ ∑_{j=0}^{r-1} (c_j + 1) e_{c + e_j}` (`X-sew.tex` Lemma `sew:elimination`, Eq. `(499)`). -/
def prismSingleInsert (r : ℕ) {V : Type*} [AddCommGroup V]
    (c : Fin r → ℕ) (v : V) : (Fin r → ℕ) →₀ V :=
  ∑ j : Fin r, Finsupp.single (Function.update c j (c j + 1)) ((c j + 1) • v)

/-- The simplicial prism word-insertion additive operator on `((Fin r → ℕ) →₀ V)`
(`X-sew.tex` Lemmas `sew:prism` & `sew:elimination`). -/
def prismInsertionOp (r : ℕ) (V : Type*) [AddCommGroup V] :
    ((Fin r → ℕ) →₀ V) →+ ((Fin r → ℕ) →₀ V) :=
  Finsupp.liftAddHom (fun c =>
    { toFun := fun v => prismSingleInsert r c v
      map_zero' := by simp [prismSingleInsert]
      map_add' := fun v₁ v₂ => by
        dsimp only [prismSingleInsert]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [smul_add, Finsupp.single_add] })

/-- **Injectivity of the Simplicial Prism Word-Insertion Operator (`X-sew.tex` Lemma 11.5)**:
for `r ≥ 1` nonzero block visits and any `ℕ`-torsion-free abelian group `V` (in particular any
characteristic-zero vector space), `prismInsertionOp r V` is strictly injective. -/
theorem prismInsertionOp_injective {r : ℕ} (hr : 1 ≤ r) {V : Type*} [AddCommGroup V]
    (htorsionFree : ∀ (n : ℕ) (v : V), 1 ≤ n → n • v = 0 → v = 0) :
    Function.Injective (prismInsertionOp r V) := by
  have hker : ∀ f : (Fin r → ℕ) →₀ V, prismInsertionOp r V f = 0 → f = 0 := by
    intro f hf
    by_contra hf_ne
    have hsupp : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hf_ne
    let j₀ : Fin r := ⟨0, hr⟩
    obtain ⟨cMax, hcMax_mem, hcMax_ge⟩ :=
      Finset.exists_max_image f.support (fun c => c j₀) hsupp
    let cTarget : Fin r → ℕ := Function.update cMax j₀ (cMax j₀ + 1)
    have hev0 : (prismInsertionOp r V f) cTarget = 0 := by
      rw [hf, Finsupp.zero_apply]
    have hexpand : (prismInsertionOp r V f) cTarget =
        ∑ c ∈ f.support, ∑ j : Fin r,
          (Finsupp.single (Function.update c j (c j + 1)) ((c j + 1) • f c)) cTarget := by
      change (f.sum (fun c v => prismSingleInsert r c v)) cTarget = _
      rw [Finsupp.sum, Finsupp.finsetSum_apply]
      refine Finset.sum_congr rfl (fun c _ => ?_)
      dsimp only [prismSingleInsert]
      rw [Finsupp.finsetSum_apply]
    rw [hexpand] at hev0
    have hcollapse_outer :
        (∑ c ∈ f.support, ∑ j : Fin r,
          (Finsupp.single (Function.update c j (c j + 1)) ((c j + 1) • f c)) cTarget) =
        (cMax j₀ + 1) • f cMax := by
      rw [Finset.sum_eq_single cMax]
      · rw [Finset.sum_eq_single j₀]
        · simp [cTarget]
        · intro j _ hne_j
          rw [Finsupp.single_eq_of_ne]
          intro heq
          have hj0 := congrFun heq j₀
          simp only [cTarget, Function.update_self, Function.update_of_ne (Ne.symm hne_j)] at hj0
          omega
        · intro hnot
          exact absurd (Finset.mem_univ j₀) hnot
      · intro c hc_mem hc_ne
        refine Finset.sum_eq_zero (fun j _ => ?_)
        rw [Finsupp.single_eq_of_ne]
        intro heq
        by_cases hj : j = j₀
        · subst hj
          apply hc_ne
          ext i
          by_cases hi : i = j₀
          · subst hi
            have hi0 := congrFun heq j₀
            simp only [cTarget, Function.update_self] at hi0
            omega
          · have hii := congrFun heq i
            simp only [cTarget, Function.update_of_ne hi] at hii
            omega
        · have hj0 := congrFun heq j₀
          have hle := hcMax_ge c hc_mem
          simp only [cTarget, Function.update_self, Function.update_of_ne (Ne.symm hj)] at hj0
          omega
      · intro hnot
        exact absurd hcMax_mem hnot
    rw [hcollapse_outer] at hev0
    have hfc_zero : f cMax = 0 := htorsionFree (cMax j₀ + 1) (f cMax) (by omega) hev0
    exact (Finsupp.mem_support_iff.mp hcMax_mem) hfc_zero
  intro f₁ f₂ h12
  have h0 : prismInsertionOp r V (f₁ - f₂) = 0 := by rw [map_sub, h12, sub_self]
  exact sub_eq_zero.mp (hker (f₁ - f₂) h0)

/-- **Skeletal-Filtration Horizontal Elimination at the Four-Holed Page
(`X-sew.tex` Theorem `sew:page` & `X-positive.tex` Def. `def:positive-modules(2)`)**:
if `P` is exhausted by an increasing filtration `F 0 ≤ F 1 ≤ ...` (`∀ x, ∃ n, x ∈ F n`) with
vacuum subgroup `Xvac ≤ F 0` and derivative `dP : P →+ P` whose leading prism action is injective
on `F (n + 1) / F n` (`x ∈ F (n + 1) → dP x ∈ F (n + 1) → x ∈ F n`) and on `F 0 / Xvac`
(`x ∈ F 0 → dP x ∈ F 0 → x ∈ Xvac`), then **every horizontal element `x ∈ P` (`dP x = 0`) lies in
the length-zero vacuum subgroup `Xvac`**. -/
theorem skeletal_filtration_horizontal_in_vacuum {P : Type*} [AddCommGroup P]
    (F : ℕ → AddSubgroup P) (Xvac : AddSubgroup P) (dP : P →+ P)
    (hexh : ∀ x : P, ∃ n : ℕ, x ∈ F n)
    (hpos : ∀ (n : ℕ) (x : P), x ∈ F (n + 1) → dP x ∈ F (n + 1) → x ∈ F n)
    (hzero : ∀ x : P, x ∈ F 0 → dP x ∈ F 0 → x ∈ Xvac)
    {x : P} (hx_hor : dP x = 0) :
    x ∈ Xvac := by
  obtain ⟨n, hn⟩ := hexh x
  have hdesc : ∀ k : ℕ, x ∈ F k → x ∈ F 0 := by
    intro k
    induction k with
    | zero => exact id
    | succ k ih =>
      intro hxk
      refine ih (hpos k x hxk ?_)
      rw [hx_hor]
      exact (F (k + 1)).zero_mem
  have hx0 : x ∈ F 0 := hdesc n hn
  refine hzero x hx0 ?_
  rw [hx_hor]
  exact (F 0).zero_mem

/-- **Graded-Quotient Prism-Action Bridge to `skeletal_filtration_horizontal_in_vacuum`
(`X-sew.tex` Lemma `sew:elimination` + Theorem `sew:page`)**:
whenever each positive filtration step `F (n + 1) / F n` carries a graded-word projection
`πPos n : F (n + 1) →+ ((Fin (r n) → ℕ) →₀ V n)` (`1 ≤ r n`, `V n` torsion-free,
`ker (πPos n) = F n`) and a next-stage graded projection
`σPos n : P →+ ((Fin (r n) → ℕ) →₀ V n)` vanishing on `F (n + 1)` such that
`σPos n (dP x.1) = prismInsertionOp (r n) (V n) (πPos n x)` (and likewise at stage `0` with
`πZero : F 0 →+ ((Fin r₀ → ℕ) →₀ V₀)` having kernel `Xvac` and `σZero` vanishing on `F 0` with
`σZero (dP x.1) = prismInsertionOp r₀ V₀ (πZero x)`), `prismInsertionOp_injective` automatically
derives hypotheses `hpos` and `hzero`, forcing every horizontal element `dP x = 0` into `Xvac`. -/
theorem prism_graded_filtration_horizontal_in_vacuum
    {P : Type*} [AddCommGroup P]
    (F : ℕ → AddSubgroup P) (Xvac : AddSubgroup P) (dP : P →+ P)
    (hexh : ∀ x : P, ∃ n : ℕ, x ∈ F n)
    (r : ℕ → ℕ) (hr : ∀ n : ℕ, 1 ≤ r n)
    (V : ℕ → Type*) [∀ n : ℕ, AddCommGroup (V n)]
    (htf : ∀ (n k : ℕ) (v : V n), 1 ≤ k → k • v = 0 → v = 0)
    (πPos : ∀ n : ℕ, F (n + 1) →+ ((Fin (r n) → ℕ) →₀ V n))
    (σPos : ∀ n : ℕ, P →+ ((Fin (r n) → ℕ) →₀ V n))
    (hkerPos : ∀ (n : ℕ) (x : F (n + 1)), πPos n x = 0 → x.1 ∈ F n)
    (hvanPos : ∀ (n : ℕ) (y : P), y ∈ F (n + 1) → σPos n y = 0)
    (hleadPos : ∀ (n : ℕ) (x : F (n + 1)),
      σPos n (dP x.1) = prismInsertionOp (r n) (V n) (πPos n x))
    {r₀ : ℕ} (hr₀ : 1 ≤ r₀)
    {V₀ : Type*} [AddCommGroup V₀]
    (htf₀ : ∀ (k : ℕ) (v : V₀), 1 ≤ k → k • v = 0 → v = 0)
    (πZero : F 0 →+ ((Fin r₀ → ℕ) →₀ V₀))
    (σZero : P →+ ((Fin r₀ → ℕ) →₀ V₀))
    (hkerZero : ∀ x : F 0, πZero x = 0 → x.1 ∈ Xvac)
    (hvanZero : ∀ y : P, y ∈ F 0 → σZero y = 0)
    (hleadZero : ∀ x : F 0, σZero (dP x.1) = prismInsertionOp r₀ V₀ (πZero x))
    {x : P} (hx_hor : dP x = 0) :
    x ∈ Xvac := by
  refine skeletal_filtration_horizontal_in_vacuum F Xvac dP hexh ?_ ?_ hx_hor
  · intro n y hy hdy
    apply hkerPos n ⟨y, hy⟩
    apply prismInsertionOp_injective (hr n) (htf n)
    rw [← hleadPos n ⟨y, hy⟩, hvanPos n (dP y) hdy, map_zero]
  · intro y hy hdy
    apply hkerZero ⟨y, hy⟩
    apply prismInsertionOp_injective hr₀ htf₀
    rw [← hleadZero ⟨y, hy⟩, hvanZero (dP y) hdy, map_zero]

/-- **Normalized Bar-Layer Nonnegativity Under Strict Algebra Changes
(`X-close.tex` Theorem `sew:inj`)**:
when `M` has `δ`-lower-bound `bM ≥ 0`, `D = cofib(F' → R^χ)` has relative `δ`-bound `bD ≥ 1`, `K^χ`
has relative `δ`-bound `bK ≥ 0`, and simplicial shift `[n]` lowers `δ` by `n`, the `n`-th
normalized bar layer `(M ⊗_{F'} D^{⊗ n} ⊗_{F'} K^χ)[n]` has `δ`-lower-bound
`bM + n · bD + bK - n ≥ 0` for every bar length `n ∈ ℕ`. -/
theorem normalized_bar_layer_delta_nonneg {bM bD bK : ℤ}
    (hM : 0 ≤ bM) (hD : 1 ≤ bD) (hK : 0 ≤ bK) (n : ℕ) :
    0 ≤ bM + (n : ℤ) * bD + bK - (n : ℤ) := by
  have hn : (n : ℤ) ≤ (n : ℤ) * bD := by
    have h0 : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
    nlinarith
  linarith

/-- **Closed Bar-Filtration Horizontal Survival (`X-close.tex` Lemma `sew:step` & Thm `X:profile`)**:
for a `∂`-preserved bar filtration `G 0 ≤ G 1 ≤ ... ≤ G N` (`dW (G k) ⊆ G k`, where `G 0` is the
length-zero vacuum summand and every positive-length quotient `G (k + 1) / G k` is positive in
`q ≤ 0`, hence has zero horizontal classes: `x ∈ G (k + 1) → dW x ∈ G k → x ∈ G k`), every
horizontal class `x ∈ G N` (`dW x = 0`) lies in the length-zero summand `G 0`. -/
theorem filtered_positive_layers_horizontal_in_vacuum {W : Type*} [AddCommGroup W]
    (G : ℕ → AddSubgroup W) (dW : W →+ W)
    (hpos_layers : ∀ (k : ℕ) (x : W), x ∈ G (k + 1) → dW x ∈ G k → x ∈ G k)
    (N : ℕ) {x : W} (hx : x ∈ G N) (hhor : dW x = 0) :
    x ∈ G 0 := by
  induction N with
  | zero => exact hx
  | succ k ih =>
    refine ih (hpos_layers k x hx ?_)
    rw [hhor]
    exact (G k).zero_mem

end SpatialDiskAndPrismFiltration

end TruthMines.SmoothPoincare4D

end
