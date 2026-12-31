module

public import TruthMines.Results.VacuumBlackLensNonexistence.PolarBounds
public import TruthMines.Results.WeylBlackLens.RotationPole
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Myers–Perry Calibration of the Degenerate-Horizon Collar

This module calibrates the `ResolvedDegenerateCollar` interface of
`TruthMines.Results.VacuumBlackLensNonexistence.PolarBounds` on the full
two-parameter family of 5D extremal rotating Myers–Perry black holes with
arbitrary unequal spins `(a, b) = (ε₁ A, ε₂ B)` (`A, B > 0`, `ε₁² = ε₂² = 1`),
and verifies exact agreement of the equal-spin specialization (`A = B = 1`,
`ε₁ = ε₂ = -1`) with the merged `TruthMines.Results.WeylBlackLens.ExtremeMP`
witness (`Rotating.lean` / `RotationPole.lean`).

Main results:
- `MPParams.collar`: explicit construction of `ResolvedDegenerateCollar` for
  arbitrary unequal spins `A > 0, B > 0, ε₁² = ε₂² = 1` on any collar radius `R₀ > 0`.
- `MPParams.gram_eq_stationaryGram`: exact agreement of the Schur-decomposed
  collar Gram matrix with the Boyer–Lindquist Gram matrix of extremal Myers–Perry.
- `MPParams.profile_formula` & `MPParams.profile_integral`: closed-form angular
  polar profile `K(t)` and exact Komar-flux integral
  `∫_{-1}^1 K(t) dt = ![L², -ε₁ A L², -ε₂ B L²]` (`L = A + B`).
- `equalSpinMP_generator`, `equalSpinMP_profile`, `equalSpinMP_gram`,
  `equalSpinMP_Ucollar`, `equalSpinMP_Vcollar`, and `equalSpinMP_polarBounds`:
  exact calibration against `WeylBlackLens.ExtremeMP` reproducing
  `ExtremeMP.field.PolarBounds ExtremeMP.generator ExtremeMP.profile` via
  `ResolvedDegenerateCollar.polarBounds_of_collar`.
-/

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

open Set Filter Topology
open scoped Matrix Matrix.Norms.Frobenius
open Matrix
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumLens

/-! ## Part I: Two-parameter unequal-spin extremal Myers–Perry family -/

/-- Spin magnitudes `A, B > 0` and orientation signs `e₁, e₂ ∈ {-1, 1}` for a
5D extremal Myers–Perry black hole with angular momenta proportional to `(e₁ A, e₂ B)`. -/
structure MPParams where
  A : ℝ
  B : ℝ
  e₁ : ℝ
  e₂ : ℝ
  hA : 0 < A
  hB : 0 < B
  he₁ : e₁ ^ 2 = 1
  he₂ : e₂ ^ 2 = 1

namespace MPParams

variable (p : MPParams)

/-- Combined spin scale `L = A + B > 0`. -/
def L : ℝ := p.A + p.B

/-- Angular conformal weight `W(t) = A(1 + t) + B(1 - t) > 0` on `[-1, 1]`. -/
def W (t : ℝ) : ℝ := p.A * (1 + t) + p.B * (1 - t)

/-- Horizon value `Σ₀(t) = L W(t) / 2`. -/
def Sig0 (t : ℝ) : ℝ := p.L * p.W t / 2

/-- Radial-angular metric function `Σ(R, t) = R + L W(t) / 2`. -/
def Sig (R t : ℝ) : ℝ := R + p.Sig0 t

/-- Constant horizon denominator `P₀ = A B L⁴`. -/
def P0 : ℝ := p.A * p.B * p.L ^ 4

/-- Auxiliary positive polynomial `P(R, t)` governing `det f = (1 - t²) P / (4 Σ)`. -/
def P (R t : ℝ) : ℝ :=
  (R + p.A * p.L) * (R + p.B * p.L) * p.Sig R t +
    (p.L ^ 2 / 2) * (p.A ^ 2 * (1 - t) * (R + p.B * p.L) + p.B ^ 2 * (1 + t) * (R + p.A * p.L))

/-- Exact radial quotient `(P(R, t) - P₀) / R`. -/
def P1 (R t : ℝ) : ℝ :=
  (R + p.L ^ 2) * p.Sig R t + p.A * p.B * p.L ^ 2 +
    (p.L ^ 2 / 2) * (p.A ^ 2 * (1 - t) + p.B ^ 2 * (1 + t))

/-- Exact partial derivative `∂_R P(R, t)`. -/
def PR (R t : ℝ) : ℝ :=
  (2 * R + p.L ^ 2) * p.Sig R t + (R + p.A * p.L) * (R + p.B * p.L) +
    (p.L ^ 2 / 2) * (p.A ^ 2 * (1 - t) + p.B ^ 2 * (1 + t))

/-- Exact partial derivative `∂_t P(R, t)`. -/
def Pt (R _t : ℝ) : ℝ :=
  (R + p.A * p.L) * (R + p.B * p.L) * (p.L * (p.A - p.B) / 2) +
    (p.L ^ 2 / 2) * (-p.A ^ 2 * (R + p.B * p.L) + p.B ^ 2 * (R + p.A * p.L))

/-- Lapse coefficient `d(R, t) = Σ(R, t) / P(R, t) > 0`. -/
def d (R t : ℝ) : ℝ := p.Sig R t / p.P R t

/-- Exact partial derivative `∂_R d(R, t)`. -/
def dR (R t : ℝ) : ℝ := (p.P R t - p.Sig R t * p.PR R t) / p.P R t ^ 2

/-- Exact partial derivative `∂_t d(R, t)`. -/
def dt (R t : ℝ) : ℝ :=
  ((p.L * (p.A - p.B) / 2) * p.P R t - p.Sig R t * p.Pt R t) / p.P R t ^ 2

/-- Horizon angular velocities `Ω = (e₁ / L, e₂ / L)`. -/
def Ω : Fin 2 → ℝ := ![p.e₁ / p.L, p.e₂ / p.L]

/-- Constant leading shift vector `b = (e₁ / (A L²), e₂ / (B L²))`. -/
def b : Fin 2 → ℝ := ![p.e₁ / (p.A * p.L ^ 2), p.e₂ / (p.B * p.L ^ 2)]

/-- Axial `2 × 2` metric block `f(R, t)`. -/
def f (R t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(1 - t) / 2 * (R + p.A * p.L) + p.A ^ 2 * p.L ^ 2 * (1 - t) ^ 2 / (4 * p.Sig R t),
     p.e₁ * p.e₂ * p.A * p.B * p.L ^ 2 * (1 - t ^ 2) / (4 * p.Sig R t);
     p.e₁ * p.e₂ * p.A * p.B * p.L ^ 2 * (1 - t ^ 2) / (4 * p.Sig R t),
     (1 + t) / 2 * (R + p.B * p.L) + p.B ^ 2 * p.L ^ 2 * (1 + t) ^ 2 / (4 * p.Sig R t)]

/-- Exact radial derivative `∂_R f(R, t)`. -/
def fR (R t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let s := p.Sig R t
  let fR00 := (1 - t) / 2 - p.A ^ 2 * p.L ^ 2 * (1 - t) ^ 2 / (4 * s ^ 2)
  let fR11 := (1 + t) / 2 - p.B ^ 2 * p.L ^ 2 * (1 + t) ^ 2 / (4 * s ^ 2)
  let fR01 := -p.e₁ * p.e₂ * p.A * p.B * p.L ^ 2 * (1 - t ^ 2) / (4 * s ^ 2)
  !![fR00, fR01; fR01, fR11]

/-- Exact angular derivative `∂_t f(R, t)`. -/
def ft (R t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let s := p.Sig R t
  let st := p.L * (p.A - p.B) / 2
  let ft00 := -(R + p.A * p.L) / 2 -
    p.A ^ 2 * p.L ^ 2 * (1 - t) * (2 * s + (1 - t) * st) / (4 * s ^ 2)
  let ft11 := (R + p.B * p.L) / 2 +
    p.B ^ 2 * p.L ^ 2 * (1 + t) * (2 * s - (1 + t) * st) / (4 * s ^ 2)
  let ft01 := p.e₁ * p.e₂ * p.A * p.B * p.L ^ 2 *
    (-2 * t * s - (1 - t ^ 2) * st) / (4 * s ^ 2)
  !![ft00, ft01; ft01, ft11]

/-- Smooth radial axial log-derivative `R (∂_R f) f⁻¹`. -/
def fLogR (R t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let s := p.Sig R t
  let u0 := 1 / 2 - p.A ^ 2 * p.L ^ 2 * (1 - t) / (4 * s ^ 2)
  let u1 := 1 / 2 - p.B ^ 2 * p.L ^ 2 * (1 + t) / (4 * s ^ 2)
  let u2 := -p.e₁ * p.e₂ * p.A * p.B * p.L ^ 2 / (4 * s ^ 2)
  let v0 := (R + p.A * p.L) / 2 + p.A ^ 2 * p.L ^ 2 * (1 - t) / (4 * s)
  let v1 := (R + p.B * p.L) / 2 + p.B ^ 2 * p.L ^ 2 * (1 + t) / (4 * s)
  let v2 := p.e₁ * p.e₂ * p.A * p.B * p.L ^ 2 / (4 * s)
  (R * (4 * s / p.P R t)) •
    !![u0 * v1 - (1 - t ^ 2) * u2 * v2, (1 - t) * (u2 * v0 - u0 * v2);
       (1 + t) * (u2 * v1 - u1 * v2), u1 * v0 - (1 - t ^ 2) * u2 * v2]

/-- Smooth angular axial log-derivative `(1 - t²) (∂_t f) f⁻¹`. -/
def fLogt (R t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let F := p.f R t
  let adjF : Matrix (Fin 2) (Fin 2) ℝ := !![F 1 1, -F 0 1; -F 0 1, F 0 0]
  (4 * p.Sig R t / p.P R t) • (p.ft R t * adjF)

/-- Numerators of the subleading shift vector `c(R, t)`. -/
def cNum0 (R t : ℝ) : ℝ := -(R + p.B * p.L) * p.Sig R t + (p.A - p.B) * p.L ^ 3 * (t + 1) / 2
def cNum1 (R t : ℝ) : ℝ := -(R + p.A * p.L) * p.Sig R t + (p.A - p.B) * p.L ^ 3 * (t - 1) / 2

/-- Subleading shift vector `c(R, t)` with `q = R b + R² c`. -/
def c (R t : ℝ) : Fin 2 → ℝ :=
  ![p.e₁ * p.cNum0 R t / (p.A * p.L ^ 2 * p.P R t),
    p.e₂ * p.cNum1 R t / (p.B * p.L ^ 2 * p.P R t)]

/-- Exact radial derivative `∂_R c(R, t)`. -/
def cR (R t : ℝ) : Fin 2 → ℝ :=
  let c0R := -(p.Sig R t + (R + p.B * p.L))
  let c1R := -(p.Sig R t + (R + p.A * p.L))
  ![p.e₁ * (c0R * p.P R t - p.cNum0 R t * p.PR R t) / (p.A * p.L ^ 2 * p.P R t ^ 2),
    p.e₂ * (c1R * p.P R t - p.cNum1 R t * p.PR R t) / (p.B * p.L ^ 2 * p.P R t ^ 2)]

/-- Exact angular derivative `∂_t c(R, t)`. -/
def ct (R t : ℝ) : Fin 2 → ℝ :=
  let st := p.L * (p.A - p.B) / 2
  let c0t := -(R + p.B * p.L) * st + (p.A - p.B) * p.L ^ 3 / 2
  let c1t := -(R + p.A * p.L) * st + (p.A - p.B) * p.L ^ 3 / 2
  ![p.e₁ * (c0t * p.P R t - p.cNum0 R t * p.Pt R t) / (p.A * p.L ^ 2 * p.P R t ^ 2),
    p.e₂ * (c1t * p.P R t - p.cNum1 R t * p.Pt R t) / (p.B * p.L ^ 2 * p.P R t ^ 2)]

/-- Factored decomposition `Σ (f b)_k = Sfb_0 + R Sfb_1`. -/
def Sfb0_0 (t : ℝ) : ℝ :=
  p.e₁ * (1 - t) / (2 * p.A * p.L ^ 2) * (p.A * p.L * p.Sig0 t + p.A ^ 2 * p.L ^ 2)
def Sfb0_1 (R t : ℝ) : ℝ :=
  p.e₁ * (1 - t) / (2 * p.A * p.L ^ 2) * (p.Sig R t + p.A * p.L)
def Sfb1_0 (t : ℝ) : ℝ :=
  p.e₂ * (1 + t) / (2 * p.B * p.L ^ 2) * (p.B * p.L * p.Sig0 t + p.B ^ 2 * p.L ^ 2)
def Sfb1_1 (R t : ℝ) : ℝ :=
  p.e₂ * (1 + t) / (2 * p.B * p.L ^ 2) * (p.Sig R t + p.B * p.L)

/-- Continuous radial difference quotient `((f b)/d - (f₀ b)/d₀) / R`. -/
def ratioSlope (R t : ℝ) : Fin 2 → ℝ :=
  let s := p.Sig R t
  let s0 := p.Sig0 t
  let p0 := p.P0
  let p1 := p.P1 R t
  let num0 := (p0 * p.Sfb0_1 R t + p1 * p.Sfb0_0 t + R * p1 * p.Sfb0_1 R t) * s0 ^ 2 -
    p0 * p.Sfb0_0 t * (s + s0)
  let num1 := (p0 * p.Sfb1_1 R t + p1 * p.Sfb1_0 t + R * p1 * p.Sfb1_1 R t) * s0 ^ 2 -
    p0 * p.Sfb1_0 t * (s + s0)
  ![num0 / (s ^ 2 * s0 ^ 2), num1 / (s ^ 2 * s0 ^ 2)]

/-- Direct Boyer–Lindquist `3 × 3` Gram matrix of 5D extremal Myers–Perry. -/
def gramBL (R t : ℝ) : Mat :=
  let s := p.Sig R t
  let F := p.f R t
  !![-1 + p.L ^ 2 / s,
     -p.e₁ * p.A * p.L ^ 2 * (1 - t) / (2 * s),
     -p.e₂ * p.B * p.L ^ 2 * (1 + t) / (2 * s);
     -p.e₁ * p.A * p.L ^ 2 * (1 - t) / (2 * s), F 0 0, F 0 1;
     -p.e₂ * p.B * p.L ^ 2 * (1 + t) / (2 * s), F 0 1, F 1 1]

/-! ### Positivity and algebraic identities -/

theorem L_pos : 0 < p.L := add_pos p.hA p.hB

theorem W_pos {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : 0 < p.W t := by
  unfold W
  have h1 : 0 ≤ 1 + t := by linarith [ht.1]
  have h2 : 0 ≤ 1 - t := by linarith [ht.2]
  have hA := p.hA
  have hB := p.hB
  by_cases h0 : t ≤ 0
  · have h2p : 0 < 1 - t := by linarith
    nlinarith
  · have h1p : 0 < 1 + t := by linarith
    nlinarith

theorem Sig0_pos {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : 0 < p.Sig0 t := by
  unfold Sig0
  have hL := p.L_pos
  have hW := p.W_pos ht
  positivity

theorem Sig_pos {R t : ℝ} (hR : 0 ≤ R) (ht : t ∈ Icc (-1 : ℝ) 1) : 0 < p.Sig R t := by
  unfold Sig
  linarith [p.Sig0_pos ht]

theorem P_pos {R t : ℝ} (hR : 0 ≤ R) (ht : t ∈ Icc (-1 : ℝ) 1) : 0 < p.P R t := by
  unfold P
  have hA := p.hA
  have hB := p.hB
  have hL := p.L_pos
  have hS := p.Sig_pos hR ht
  have h1 : 0 ≤ 1 - t := by linarith [ht.2]
  have h2 : 0 ≤ 1 + t := by linarith [ht.1]
  positivity

theorem d_pos {R t : ℝ} (hR : 0 ≤ R) (ht : t ∈ Icc (-1 : ℝ) 1) : 0 < p.d R t :=
  div_pos (p.Sig_pos hR ht) (p.P_pos hR ht)

theorem P_eq_P0_add (R t : ℝ) : p.P R t = p.P0 + R * p.P1 R t := by
  unfold P P0 P1 Sig Sig0 W L
  ring

theorem P_zero (t : ℝ) : p.P 0 t = p.P0 := by
  rw [p.P_eq_P0_add, zero_mul, add_zero]

theorem area_id {R t : ℝ} (hR : 0 ≤ R) (ht : t ∈ Icc (-1 : ℝ) 1) :
    4 * p.d R t * (p.f R t).det = 1 - t ^ 2 := by
  have hS : p.Sig R t ≠ 0 := (p.Sig_pos hR ht).ne'
  have hP : p.P R t ≠ 0 := (p.P_pos hR ht).ne'
  have he1 : p.e₁ ^ 2 = 1 := p.he₁
  have he2 : p.e₂ ^ 2 = 1 := p.he₂
  simp only [d, f, Matrix.det_fin_two, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  field_simp [hS, hP]
  unfold P
  linear_combination
    -4 * p.A ^ 2 * p.B ^ 2 * p.L ^ 4 * (1 - t ^ 2) ^ 2 * p.e₁ ^ 2 * he2 -
      4 * p.A ^ 2 * p.B ^ 2 * p.L ^ 4 * (1 - t ^ 2) ^ 2 * he1

theorem Sfb0_eq {R t : ℝ} (hR : 0 ≤ R) (ht : t ∈ Icc (-1 : ℝ) 1) :
    p.Sig R t * (p.f R t *ᵥ p.b) 0 = p.Sfb0_0 t + R * p.Sfb0_1 R t := by
  have hS : p.Sig R t ≠ 0 := (p.Sig_pos hR ht).ne'
  have hA : p.A ≠ 0 := p.hA.ne'
  have hB : p.B ≠ 0 := p.hB.ne'
  have hL : p.L ≠ 0 := p.L_pos.ne'
  have he2 : p.e₂ ^ 2 = 1 := p.he₂
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, f, b, Matrix.of_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Sfb0_0, Sfb0_1]
  field_simp [hS, hA, hB, hL]
  unfold Sig
  ring_nf
  simp only [he2, mul_one]
  ring

theorem Sfb1_eq {R t : ℝ} (hR : 0 ≤ R) (ht : t ∈ Icc (-1 : ℝ) 1) :
    p.Sig R t * (p.f R t *ᵥ p.b) 1 = p.Sfb1_0 t + R * p.Sfb1_1 R t := by
  have hS : p.Sig R t ≠ 0 := (p.Sig_pos hR ht).ne'
  have hA : p.A ≠ 0 := p.hA.ne'
  have hB : p.B ≠ 0 := p.hB.ne'
  have hL : p.L ≠ 0 := p.L_pos.ne'
  have he1 : p.e₁ ^ 2 = 1 := p.he₁
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, f, b, Matrix.of_apply,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Sfb1_0, Sfb1_1]
  field_simp [hS, hA, hB, hL]
  unfold Sig
  ring_nf
  simp only [he1, mul_one]
  ring

theorem ratioSlope_eq {R t : ℝ} (hR : 0 ≤ R) (ht : t ∈ Icc (-1 : ℝ) 1) (i : Fin 2) :
    (p.f R t *ᵥ p.b) i / p.d R t - (p.f 0 t *ᵥ p.b) i / p.d 0 t = R * p.ratioSlope R t i := by
  have hS : p.Sig R t ≠ 0 := (p.Sig_pos hR ht).ne'
  have hS0 : p.Sig0 t ≠ 0 := (p.Sig0_pos ht).ne'
  have hP : p.P R t ≠ 0 := (p.P_pos hR ht).ne'
  have hSig_zero : p.Sig 0 t = p.Sig0 t := by simp [Sig]
  have hP_split : p.P R t = p.P0 + R * p.P1 R t := p.P_eq_P0_add R t
  have hP_z : p.P 0 t = p.P0 := p.P_zero t
  have hSig_split : p.Sig R t = R + p.Sig0 t := rfl
  fin_cases i
  · change (p.f R t *ᵥ p.b) 0 / p.d R t - (p.f 0 t *ᵥ p.b) 0 / p.d 0 t = R * p.ratioSlope R t 0
    have hfb := p.Sfb0_eq hR ht
    have hfb0 := p.Sfb0_eq le_rfl ht
    rw [hSig_zero, zero_mul, add_zero] at hfb0
    have h1 : (p.f R t *ᵥ p.b) 0 / p.d R t = p.P R t * (p.Sfb0_0 t + R * p.Sfb0_1 R t) / p.Sig R t ^ 2 := by
      unfold d
      rw [div_div_eq_mul_div, ← hfb]
      field_simp [hS, hP]
    have h0 : (p.f 0 t *ᵥ p.b) 0 / p.d 0 t = p.P0 * p.Sfb0_0 t / p.Sig0 t ^ 2 := by
      unfold d
      rw [hP_z, hSig_zero, div_div_eq_mul_div, ← hfb0]
      field_simp [hS0]
    rw [h1, h0, hP_split]
    simp only [ratioSlope, Fin.isValue, Matrix.cons_val_zero]
    field_simp [hS, hS0]
    rw [hSig_split]; ring
  · change (p.f R t *ᵥ p.b) 1 / p.d R t - (p.f 0 t *ᵥ p.b) 1 / p.d 0 t = R * p.ratioSlope R t 1
    have hfb := p.Sfb1_eq hR ht
    have hfb0 := p.Sfb1_eq le_rfl ht
    rw [hSig_zero, zero_mul, add_zero] at hfb0
    have h1 : (p.f R t *ᵥ p.b) 1 / p.d R t = p.P R t * (p.Sfb1_0 t + R * p.Sfb1_1 R t) / p.Sig R t ^ 2 := by
      unfold d
      rw [div_div_eq_mul_div, ← hfb]
      field_simp [hS, hP]
    have h0 : (p.f 0 t *ᵥ p.b) 1 / p.d 0 t = p.P0 * p.Sfb1_0 t / p.Sig0 t ^ 2 := by
      unfold d
      rw [hP_z, hSig_zero, div_div_eq_mul_div, ← hfb0]
      field_simp [hS0]
    rw [h1, h0, hP_split]
    simp only [ratioSlope, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hS, hS0]
    rw [hSig_split]; ring

/-- Exact agreement between the Schur-decomposed `stationaryGram` and the
Boyer–Lindquist Gram matrix `gramBL` for arbitrary unequal spins `(A, B, e₁, e₂)`. -/
theorem gram_eq_stationaryGram {R t : ℝ} (hR : 0 ≤ R) (ht : t ∈ Icc (-1 : ℝ) 1) :
    stationaryGram p.Ω (R ^ 2 * p.d R t) (fun i => R * p.b i + R ^ 2 * p.c R t i) (p.f R t) =
      p.gramBL R t := by
  have hS : p.Sig R t ≠ 0 := (p.Sig_pos hR ht).ne'
  have hP : p.P R t ≠ 0 := (p.P_pos hR ht).ne'
  have hA : p.A ≠ 0 := p.hA.ne'
  have hB : p.B ≠ 0 := p.hB.ne'
  have hL : p.L ≠ 0 := p.L_pos.ne'
  have he1 : p.e₁ ^ 2 = 1 := p.he₁
  have he2 : p.e₂ ^ 2 = 1 := p.he₂
  let q0 : ℝ := R * p.b 0 + R ^ 2 * p.c R t 0 - p.Ω 0
  let q1 : ℝ := R * p.b 1 + R ^ 2 * p.c R t 1 - p.Ω 1
  -- Compact exact expressions for `q_k - Ω_k`:
  have hq0 : q0 = -p.e₁ * p.A * p.L ^ 2 * (R + p.B * p.L) / p.P R t := by
    dsimp only [q0]
    simp only [b, c, Ω, Fin.isValue, Matrix.cons_val_zero]
    field_simp [hP, hA, hL]
    unfold P cNum0 Sig Sig0 W L; ring
  have hq1 : q1 = -p.e₂ * p.B * p.L ^ 2 * (R + p.A * p.L) / p.P R t := by
    dsimp only [q1]
    simp only [b, c, Ω, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hP, hB, hL]
    unfold P cNum1 Sig Sig0 W L; ring
  have hG01 : p.f R t 0 0 * q0 + p.f R t 0 1 * q1 =
      -p.e₁ * p.A * p.L ^ 2 * (1 - t) / (2 * p.Sig R t) := by
    rw [hq0, hq1]
    simp only [f, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hS, hP]
    unfold P
    ring_nf
    simp only [he2, mul_one]
  have hG02 : p.f R t 0 1 * q0 + p.f R t 1 1 * q1 =
      -p.e₂ * p.B * p.L ^ 2 * (1 + t) / (2 * p.Sig R t) := by
    rw [hq0, hq1]
    simp only [f, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hS, hP]
    unfold P
    ring_nf
    simp only [he1, mul_one]
    ring
  have hG00 : -(R ^ 2 * p.d R t) +
      q0 * (-p.e₁ * p.A * p.L ^ 2 * (1 - t) / (2 * p.Sig R t)) +
      q1 * (-p.e₂ * p.B * p.L ^ 2 * (1 + t) / (2 * p.Sig R t)) = -1 + p.L ^ 2 / p.Sig R t := by
    rw [hq0, hq1]
    unfold d
    field_simp [hS, hP]
    unfold P Sig Sig0 W L
    ring_nf
    simp only [he1, he2, mul_one]
    ring
  have hstat : ∀ i j : Fin 3,
      stationaryGram p.Ω (R ^ 2 * p.d R t) (fun k => R * p.b k + R ^ 2 * p.c R t k) (p.f R t) i j =
      (!![-(R ^ 2 * p.d R t) + q0 * (p.f R t 0 0 * q0 + p.f R t 0 1 * q1) +
            q1 * (p.f R t 0 1 * q0 + p.f R t 1 1 * q1),
          p.f R t 0 0 * q0 + p.f R t 0 1 * q1,
          p.f R t 0 1 * q0 + p.f R t 1 1 * q1;
          p.f R t 0 0 * q0 + p.f R t 0 1 * q1, p.f R t 0 0, p.f R t 0 1;
          p.f R t 0 1 * q0 + p.f R t 1 1 * q1, p.f R t 0 1, p.f R t 1 1] : Mat) i j := by
    intro i j
    have hf10 : p.f R t 1 0 = p.f R t 0 1 := rfl
    fin_cases i <;> fin_cases j <;>
      simp only [stationaryGram, corotBasisInv, ghat, blockDiag3, Nmat, Matrix.mul_apply,
        Matrix.transpose_apply, Fin.sum_univ_three, Matrix.of_apply, Fin.reduceFinMk,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, hf10, q0, q1] <;> ring
  ext i j
  rw [hstat i j, hG01, hG02, hG00]
  fin_cases i <;> fin_cases j <;> rfl

/-! ### Construction of `ResolvedDegenerateCollar` for arbitrary unequal spins -/

theorem cont_Sig (R₀ : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => p.Sig q.1 q.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1) := by
  unfold Sig Sig0 W
  fun_prop

theorem cont_Sig0 (R₀ : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => p.Sig0 q.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1) := by
  unfold Sig0 W
  fun_prop

theorem cont_P (R₀ : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => p.P q.1 q.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1) := by
  unfold P Sig Sig0 W
  fun_prop

theorem cont_PR (R₀ : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => p.PR q.1 q.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1) := by
  unfold PR Sig Sig0 W
  fun_prop

theorem cont_Pt (R₀ : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => p.Pt q.1 q.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1) := by
  unfold Pt
  fun_prop

theorem cont_P1 (R₀ : ℝ) :
    ContinuousOn (fun q : ℝ × ℝ => p.P1 q.1 q.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1) := by
  unfold P1 Sig Sig0 W
  fun_prop

/-! ### Exact derivative compatibility for arbitrary unequal spins -/

theorem Sig_hasDeriv_R (R t : ℝ) : HasDerivAt (fun u => p.Sig u t) 1 R := by
  unfold Sig; simpa using (hasDerivAt_id R).add_const (p.Sig0 t)

theorem Sig_hasDeriv_t (R t : ℝ) :
    HasDerivAt (fun u => p.Sig R u) (p.L * (p.A - p.B) / 2) t := by
  unfold Sig Sig0 W
  have h1 : HasDerivAt (fun u : ℝ => p.A * (1 + u)) p.A t := by
    simpa using ((hasDerivAt_id t).const_add 1).const_mul p.A
  have h2 : HasDerivAt (fun u : ℝ => p.B * (1 - u)) (-p.B) t := by
    simpa using ((hasDerivAt_id t).const_sub 1).const_mul p.B
  have hW : HasDerivAt (fun u : ℝ => p.A * (1 + u) + p.B * (1 - u)) (p.A - p.B) t := by
    simpa [sub_eq_add_neg] using h1.fun_add h2
  convert ((hW.const_mul p.L).div_const 2).const_add R using 1

theorem P_hasDeriv_R (R t : ℝ) : HasDerivAt (fun u => p.P u t) (p.PR R t) R := by
  unfold P
  have hA : HasDerivAt (fun u : ℝ => u + p.A * p.L) 1 R :=
    (hasDerivAt_id R).add_const (p.A * p.L)
  have hB : HasDerivAt (fun u : ℝ => u + p.B * p.L) 1 R :=
    (hasDerivAt_id R).add_const (p.B * p.L)
  have h1 := (hA.fun_mul hB).fun_mul (p.Sig_hasDeriv_R R t)
  have h2 := ((hB.const_mul (p.A ^ 2 * (1 - t))).fun_add
    (hA.const_mul (p.B ^ 2 * (1 + t)))).const_mul (p.L ^ 2 / 2)
  convert h1.fun_add h2 using 1
  unfold PR L; ring

theorem P_hasDeriv_t (R t : ℝ) : HasDerivAt (fun u => p.P R u) (p.Pt R t) t := by
  unfold P
  have h1 := (p.Sig_hasDeriv_t R t).const_mul ((R + p.A * p.L) * (R + p.B * p.L))
  have h2a : HasDerivAt (fun u : ℝ => p.A ^ 2 * (1 - u) * (R + p.B * p.L))
      (-p.A ^ 2 * (R + p.B * p.L)) t := by
    have h := (((hasDerivAt_id' t).const_sub 1).const_mul (p.A ^ 2)).mul_const (R + p.B * p.L)
    convert h using 1; ring
  have h2b : HasDerivAt (fun u : ℝ => p.B ^ 2 * (1 + u) * (R + p.A * p.L))
      (p.B ^ 2 * (R + p.A * p.L)) t := by
    have h := (((hasDerivAt_id' t).const_add 1).const_mul (p.B ^ 2)).mul_const (R + p.A * p.L)
    convert h using 1; ring
  have h2 := (h2a.fun_add h2b).const_mul (p.L ^ 2 / 2)
  convert h1.fun_add h2 using 1
  unfold Pt; ring

theorem d_hasDeriv_R {R t : ℝ} (hR : 0 ≤ R) (ht : t ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt (fun u => p.d u t) (p.dR R t) R := by
  unfold d dR
  convert (p.Sig_hasDeriv_R R t).fun_div (p.P_hasDeriv_R R t) (p.P_pos hR ht).ne' using 1
  ring

theorem d_hasDeriv_t {R t : ℝ} (hR : 0 ≤ R) (ht : t ∈ Icc (-1 : ℝ) 1) :
    HasDerivAt (fun u => p.d R u) (p.dt R t) t := by
  unfold d dt
  exact (p.Sig_hasDeriv_t R t).fun_div (p.P_hasDeriv_t R t) (p.P_pos hR ht).ne'

theorem c_hasDeriv_R {R t : ℝ} (hR : 0 ≤ R) (ht : t ∈ Icc (-1 : ℝ) 1) (i : Fin 2) :
    HasDerivAt (fun u => p.c u t i) (p.cR R t i) R := by
  have hP := (p.P_pos hR ht).ne'
  have hA := p.hA.ne'
  have hB := p.hB.ne'
  have hL := p.L_pos.ne'
  fin_cases i
  · change HasDerivAt (fun u => p.e₁ * p.cNum0 u t / (p.A * p.L ^ 2 * p.P u t))
      (p.cR R t 0) R
    have hnum : HasDerivAt (fun u => p.cNum0 u t) (-(p.Sig R t + (R + p.B * p.L))) R := by
      unfold cNum0
      have h1 := (((hasDerivAt_id' R).add_const (p.B * p.L)).neg).fun_mul (p.Sig_hasDeriv_R R t)
      convert h1.add_const ((p.A - p.B) * p.L ^ 3 * (t + 1) / 2) using 1
      simp only [Pi.neg_apply]; ring
    have hdiv := (hnum.const_mul p.e₁).fun_div ((p.P_hasDeriv_R R t).const_mul (p.A * p.L ^ 2))
      (mul_ne_zero (mul_ne_zero hA (pow_ne_zero 2 hL)) hP)
    convert hdiv using 1
    simp only [cR, Fin.isValue, Matrix.cons_val_zero]
    field_simp [hA, hL, hP]
  · change HasDerivAt (fun u => p.e₂ * p.cNum1 u t / (p.B * p.L ^ 2 * p.P u t))
      (p.cR R t 1) R
    have hnum : HasDerivAt (fun u => p.cNum1 u t) (-(p.Sig R t + (R + p.A * p.L))) R := by
      unfold cNum1
      have h1 := (((hasDerivAt_id' R).add_const (p.A * p.L)).neg).fun_mul (p.Sig_hasDeriv_R R t)
      convert h1.add_const ((p.A - p.B) * p.L ^ 3 * (t - 1) / 2) using 1
      simp only [Pi.neg_apply]; ring
    have hdiv := (hnum.const_mul p.e₂).fun_div ((p.P_hasDeriv_R R t).const_mul (p.B * p.L ^ 2))
      (mul_ne_zero (mul_ne_zero hB (pow_ne_zero 2 hL)) hP)
    convert hdiv using 1
    simp only [cR, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hB, hL, hP]

theorem c_hasDeriv_t {R t : ℝ} (hR : 0 ≤ R) (ht : t ∈ Icc (-1 : ℝ) 1) (i : Fin 2) :
    HasDerivAt (fun u => p.c R u i) (p.ct R t i) t := by
  have hP := (p.P_pos hR ht).ne'
  have hA := p.hA.ne'
  have hB := p.hB.ne'
  have hL := p.L_pos.ne'
  fin_cases i
  · change HasDerivAt (fun u => p.e₁ * p.cNum0 R u / (p.A * p.L ^ 2 * p.P R u))
      (p.ct R t 0) t
    have hnum : HasDerivAt (fun u => p.cNum0 R u)
        (-(R + p.B * p.L) * (p.L * (p.A - p.B) / 2) + (p.A - p.B) * p.L ^ 3 / 2) t := by
      unfold cNum0
      have h1 := (p.Sig_hasDeriv_t R t).const_mul (-(R + p.B * p.L))
      have h2 := (((hasDerivAt_id' t).add_const 1).const_mul ((p.A - p.B) * p.L ^ 3)).div_const 2
      convert h1.fun_add h2 using 1; ring
    have hdiv := (hnum.const_mul p.e₁).fun_div ((p.P_hasDeriv_t R t).const_mul (p.A * p.L ^ 2))
      (mul_ne_zero (mul_ne_zero hA (pow_ne_zero 2 hL)) hP)
    convert hdiv using 1
    simp only [ct, Fin.isValue, Matrix.cons_val_zero]
    field_simp [hA, hL, hP]
  · change HasDerivAt (fun u => p.e₂ * p.cNum1 R u / (p.B * p.L ^ 2 * p.P R u))
      (p.ct R t 1) t
    have hnum : HasDerivAt (fun u => p.cNum1 R u)
        (-(R + p.A * p.L) * (p.L * (p.A - p.B) / 2) + (p.A - p.B) * p.L ^ 3 / 2) t := by
      unfold cNum1
      have h1 := (p.Sig_hasDeriv_t R t).const_mul (-(R + p.A * p.L))
      have h2 := (((hasDerivAt_id' t).sub_const 1).const_mul ((p.A - p.B) * p.L ^ 3)).div_const 2
      convert h1.fun_add h2 using 1; ring
    have hdiv := (hnum.const_mul p.e₂).fun_div ((p.P_hasDeriv_t R t).const_mul (p.B * p.L ^ 2))
      (mul_ne_zero (mul_ne_zero hB (pow_ne_zero 2 hL)) hP)
    convert hdiv using 1
    simp only [ct, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hB, hL, hP]

theorem f_hasDeriv_R {R t : ℝ} (hR : 0 ≤ R) (ht : t ∈ Icc (-1 : ℝ) 1) (i j : Fin 2) :
    HasDerivAt (fun u => p.f u t i j) (p.fR R t i j) R := by
  have hS := (p.Sig_pos hR ht).ne'
  have h4S : 4 * p.Sig R t ≠ 0 := mul_ne_zero (by norm_num) hS
  have hden := (p.Sig_hasDeriv_R R t).const_mul 4
  fin_cases i <;> fin_cases j
  · change HasDerivAt (fun u => (1 - t) / 2 * (u + p.A * p.L) +
        p.A ^ 2 * p.L ^ 2 * (1 - t) ^ 2 / (4 * p.Sig u t)) (p.fR R t 0 0) R
    have h1 := ((hasDerivAt_id' R).add_const (p.A * p.L)).const_mul ((1 - t) / 2)
    have h2 := (hasDerivAt_const R (p.A ^ 2 * p.L ^ 2 * (1 - t) ^ 2)).fun_div hden h4S
    convert h1.fun_add h2 using 1
    simp only [fR, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero]
    field_simp [hS]; ring
  · change HasDerivAt (fun u =>
        p.e₁ * p.e₂ * p.A * p.B * p.L ^ 2 * (1 - t ^ 2) / (4 * p.Sig u t)) (p.fR R t 0 1) R
    have h2 := (hasDerivAt_const R (p.e₁ * p.e₂ * p.A * p.B * p.L ^ 2 * (1 - t ^ 2))).fun_div hden h4S
    convert h2 using 1
    simp only [fR, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hS]; ring
  · change HasDerivAt (fun u =>
        p.e₁ * p.e₂ * p.A * p.B * p.L ^ 2 * (1 - t ^ 2) / (4 * p.Sig u t)) (p.fR R t 1 0) R
    have h2 := (hasDerivAt_const R (p.e₁ * p.e₂ * p.A * p.B * p.L ^ 2 * (1 - t ^ 2))).fun_div hden h4S
    convert h2 using 1
    simp only [fR, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hS]; ring
  · change HasDerivAt (fun u => (1 + t) / 2 * (u + p.B * p.L) +
        p.B ^ 2 * p.L ^ 2 * (1 + t) ^ 2 / (4 * p.Sig u t)) (p.fR R t 1 1) R
    have h1 := ((hasDerivAt_id' R).add_const (p.B * p.L)).const_mul ((1 + t) / 2)
    have h2 := (hasDerivAt_const R (p.B ^ 2 * p.L ^ 2 * (1 + t) ^ 2)).fun_div hden h4S
    convert h1.fun_add h2 using 1
    simp only [fR, Matrix.of_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hS]; ring

theorem f_hasDeriv_t {R t : ℝ} (hR : 0 ≤ R) (ht : t ∈ Icc (-1 : ℝ) 1) (i j : Fin 2) :
    HasDerivAt (fun u => p.f R u i j) (p.ft R t i j) t := by
  have hS := (p.Sig_pos hR ht).ne'
  have h4S : 4 * p.Sig R t ≠ 0 := mul_ne_zero (by norm_num) hS
  have hden := (p.Sig_hasDeriv_t R t).const_mul 4
  fin_cases i <;> fin_cases j
  · change HasDerivAt (fun u => (1 - u) / 2 * (R + p.A * p.L) +
        p.A ^ 2 * p.L ^ 2 * (1 - u) ^ 2 / (4 * p.Sig R u)) (p.ft R t 0 0) t
    have h1 := (((hasDerivAt_id' t).const_sub 1).div_const 2).mul_const (R + p.A * p.L)
    have hsq : HasDerivAt (fun u : ℝ => (1 - u) ^ 2) (-2 * (1 - t)) t := by
      convert (((hasDerivAt_id' t).const_sub 1).fun_pow 2) using 1
      ring
    have h2 := (hsq.const_mul (p.A ^ 2 * p.L ^ 2)).fun_div hden h4S
    convert h1.fun_add h2 using 1
    simp only [ft, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero]
    field_simp [hS]; ring
  · change HasDerivAt (fun u =>
        p.e₁ * p.e₂ * p.A * p.B * p.L ^ 2 * (1 - u ^ 2) / (4 * p.Sig R u)) (p.ft R t 0 1) t
    have h1t : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-2 * t) t := by
      convert ((hasDerivAt_pow 2 t).const_sub 1) using 1; ring
    have h2 := (h1t.const_mul (p.e₁ * p.e₂ * p.A * p.B * p.L ^ 2)).fun_div hden h4S
    convert h2 using 1
    simp only [ft, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hS]
  · change HasDerivAt (fun u =>
        p.e₁ * p.e₂ * p.A * p.B * p.L ^ 2 * (1 - u ^ 2) / (4 * p.Sig R u)) (p.ft R t 1 0) t
    have h1t : HasDerivAt (fun u : ℝ => 1 - u ^ 2) (-2 * t) t := by
      convert ((hasDerivAt_pow 2 t).const_sub 1) using 1; ring
    have h2 := (h1t.const_mul (p.e₁ * p.e₂ * p.A * p.B * p.L ^ 2)).fun_div hden h4S
    convert h2 using 1
    simp only [ft, Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    field_simp [hS]
  · change HasDerivAt (fun u => (1 + u) / 2 * (R + p.B * p.L) +
        p.B ^ 2 * p.L ^ 2 * (1 + u) ^ 2 / (4 * p.Sig R u)) (p.ft R t 1 1) t
    have h1 := (((hasDerivAt_id' t).const_add 1).div_const 2).mul_const (R + p.B * p.L)
    have hsq : HasDerivAt (fun u : ℝ => (1 + u) ^ 2) (2 * (1 + t)) t := by
      convert (((hasDerivAt_id' t).const_add 1).fun_pow 2) using 1
      ring
    have h2 := (hsq.const_mul (p.B ^ 2 * p.L ^ 2)).fun_div hden h4S
    convert h1.fun_add h2 using 1
    simp only [ft, Matrix.of_apply, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    field_simp [hS]

theorem fLogR_mul {R t : ℝ} (hR : 0 ≤ R) (ht : t ∈ Icc (-1 : ℝ) 1) :
    p.fLogR R t * p.f R t = R • p.fR R t := by
  have hS := (p.Sig_pos hR ht).ne'
  have hP := (p.P_pos hR ht).ne'
  have he1 := p.he₁
  have he2 := p.he₂
  let s := p.Sig R t
  let u0 := 1 / 2 - p.A ^ 2 * p.L ^ 2 * (1 - t) / (4 * s ^ 2)
  let u1 := 1 / 2 - p.B ^ 2 * p.L ^ 2 * (1 + t) / (4 * s ^ 2)
  let u2 := -p.e₁ * p.e₂ * p.A * p.B * p.L ^ 2 / (4 * s ^ 2)
  let v0 := (R + p.A * p.L) / 2 + p.A ^ 2 * p.L ^ 2 * (1 - t) / (4 * s)
  let v1 := (R + p.B * p.L) / 2 + p.B ^ 2 * p.L ^ 2 * (1 + t) / (4 * s)
  let v2 := p.e₁ * p.e₂ * p.A * p.B * p.L ^ 2 / (4 * s)
  have hdet_v : 4 * s * (v0 * v1 - (1 - t ^ 2) * v2 ^ 2) = p.P R t := by
    dsimp only [v0, v1, v2, s]
    field_simp [hS]
    unfold P
    have he12 : p.e₁ ^ 2 * p.e₂ ^ 2 = 1 := by rw [he1, he2, mul_one]
    linear_combination -4 * p.A ^ 2 * p.B ^ 2 * p.L ^ 4 * (1 - t ^ 2) * he12
  have hfac : (4 * s / p.P R t) * (v0 * v1 - (1 - t ^ 2) * v2 ^ 2) = 1 := by
    rw [div_mul_eq_mul_div, hdet_v, div_self hP]
  have hf_eq : p.f R t = !![(1 - t) * v0, (1 - t ^ 2) * v2; (1 - t ^ 2) * v2, (1 + t) * v1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [f, v0, v1, v2, s, Matrix.of_apply, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have hfR_eq : p.fR R t = !![(1 - t) * u0, (1 - t ^ 2) * u2; (1 - t ^ 2) * u2, (1 + t) * u1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [fR, u0, u1, u2, s, Matrix.of_apply, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;> ring
  have hM : !![u0 * v1 - (1 - t ^ 2) * u2 * v2, (1 - t) * (u2 * v0 - u0 * v2);
      (1 + t) * (u2 * v1 - u1 * v2), u1 * v0 - (1 - t ^ 2) * u2 * v2] *
      !![(1 - t) * v0, (1 - t ^ 2) * v2; (1 - t ^ 2) * v2, (1 + t) * v1] =
      (v0 * v1 - (1 - t ^ 2) * v2 ^ 2) •
        !![(1 - t) * u0, (1 - t ^ 2) * u2; (1 - t ^ 2) * u2, (1 + t) * u1] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_two,
        Matrix.of_apply, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
        ring
  rw [hf_eq, hfR_eq]
  change (R * (4 * s / p.P R t)) •
      !![u0 * v1 - (1 - t ^ 2) * u2 * v2, (1 - t) * (u2 * v0 - u0 * v2);
         (1 + t) * (u2 * v1 - u1 * v2), u1 * v0 - (1 - t ^ 2) * u2 * v2] * _ = _
  rw [Matrix.smul_mul, hM, smul_smul, mul_assoc, hfac, mul_one]

theorem fLogt_mul {R t : ℝ} (hR : 0 ≤ R) (ht : t ∈ Icc (-1 : ℝ) 1) :
    p.fLogt R t * p.f R t = (1 - t ^ 2) • p.ft R t := by
  have hP := (p.P_pos hR ht).ne'
  have hdet : (4 * p.Sig R t / p.P R t) * (p.f R t).det = 1 - t ^ 2 := by
    have ha := p.area_id hR ht
    unfold d at ha
    field_simp [hP] at ha ⊢
    linarith
  let F := p.f R t
  let adjF : Matrix (Fin 2) (Fin 2) ℝ := !![F 1 1, -F 0 1; -F 0 1, F 0 0]
  have hadj : adjF * F = F.det • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have h10 : F 1 0 = F 0 1 := rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [adjF, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two, h10] <;> ring
  unfold fLogt
  rw [Matrix.smul_mul, Matrix.mul_assoc]
  change (4 * p.Sig R t / p.P R t) • (p.ft R t * (adjF * F)) = (1 - t ^ 2) • p.ft R t
  rw [hadj, Matrix.mul_smul, Matrix.mul_one, smul_smul, hdet]

/-- Explicit `ResolvedDegenerateCollar` for any 5D extremal Myers–Perry black hole
with spin parameters `p : MPParams` on collar radius `R₀ > 0`. -/
def collar (R₀ : ℝ) (hR₀ : 0 < R₀) : ResolvedDegenerateCollar where
  R₀ := R₀
  R₀_pos := hR₀
  Ω := p.Ω
  b := p.b
  f := p.f
  fR := p.fR
  ft := p.ft
  fLogR := p.fLogR
  fLogt := p.fLogt
  d := p.d
  dR := p.dR
  dt := p.dt
  c := p.c
  cR := p.cR
  ct := p.ct
  ratioSlope := p.ratioSlope
  f_symm := fun _ _ => rfl
  d_pos := fun _ hR _ ht => p.d_pos hR.1 ht
  area_id := fun _ hR _ ht => p.area_id hR.1 ht
  ratioSlope_eq := fun _ hR _ ht i => p.ratioSlope_eq hR.1 ht i
  f_cont := by
    have hSig_c := p.cont_Sig R₀
    have hS : ∀ q ∈ Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1, 4 * p.Sig q.1 q.2 ≠ 0 := fun q hq =>
      mul_ne_zero (by norm_num) (p.Sig_pos hq.1.1 hq.2).ne'
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [f, Matrix.of_apply] <;>
      fun_prop (disch := first | norm_num | (intro q hq; exact hS q hq))
  fR_cont := by
    have hSig_c := p.cont_Sig R₀
    have hS2 : ∀ q ∈ Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1, 4 * p.Sig q.1 q.2 ^ 2 ≠ 0 := fun q hq =>
      mul_ne_zero (by norm_num) (pow_ne_zero 2 (p.Sig_pos hq.1.1 hq.2).ne')
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [fR, Matrix.of_apply] <;>
      fun_prop (disch := first | norm_num | (intro q hq; exact hS2 q hq))
  ft_cont := by
    have hSig_c := p.cont_Sig R₀
    have hS2 : ∀ q ∈ Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1, 4 * p.Sig q.1 q.2 ^ 2 ≠ 0 := fun q hq =>
      mul_ne_zero (by norm_num) (pow_ne_zero 2 (p.Sig_pos hq.1.1 hq.2).ne')
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [ft, Matrix.of_apply] <;>
      fun_prop (disch := first | norm_num | (intro q hq; exact hS2 q hq))
  fLogR_cont := by
    have hSig_c := p.cont_Sig R₀
    have hP_c := p.cont_P R₀
    have hS : ∀ q ∈ Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1, 4 * p.Sig q.1 q.2 ≠ 0 := fun q hq =>
      mul_ne_zero (by norm_num) (p.Sig_pos hq.1.1 hq.2).ne'
    have hS2 : ∀ q ∈ Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1, 4 * p.Sig q.1 q.2 ^ 2 ≠ 0 := fun q hq =>
      mul_ne_zero (by norm_num) (pow_ne_zero 2 (p.Sig_pos hq.1.1 hq.2).ne')
    have hP : ∀ q ∈ Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1, p.P q.1 q.2 ≠ 0 := fun q hq =>
      (p.P_pos hq.1.1 hq.2).ne'
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [fLogR, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] <;>
      fun_prop (disch := first | norm_num | (intro q hq; first | exact hP q hq | exact hS q hq | exact hS2 q hq))
  fLogt_cont := by
    have hSig_c := p.cont_Sig R₀
    have hP_c := p.cont_P R₀
    have hS : ∀ q ∈ Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1, 4 * p.Sig q.1 q.2 ≠ 0 := fun q hq =>
      mul_ne_zero (by norm_num) (p.Sig_pos hq.1.1 hq.2).ne'
    have hS2 : ∀ q ∈ Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1, 4 * p.Sig q.1 q.2 ^ 2 ≠ 0 := fun q hq =>
      mul_ne_zero (by norm_num) (pow_ne_zero 2 (p.Sig_pos hq.1.1 hq.2).ne')
    have hP : ∀ q ∈ Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1, p.P q.1 q.2 ≠ 0 := fun q hq =>
      (p.P_pos hq.1.1 hq.2).ne'
    refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
    fin_cases i <;> fin_cases j <;>
      simp only [fLogt, ft, f, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.of_apply] <;>
      fun_prop (disch := first | norm_num | (intro q hq; first | exact hP q hq | exact hS q hq | exact hS2 q hq))
  d_cont := (p.cont_Sig R₀).div (p.cont_P R₀) (fun q hq => (p.P_pos hq.1.1 hq.2).ne')
  dR_cont := by
    have hSig_c := p.cont_Sig R₀
    have hP_c := p.cont_P R₀
    have hPR_c := p.cont_PR R₀
    unfold dR
    exact (hP_c.sub (hSig_c.mul hPR_c)).div (hP_c.pow 2)
      (fun q hq => pow_ne_zero 2 (p.P_pos hq.1.1 hq.2).ne')
  dt_cont := by
    have hSig_c := p.cont_Sig R₀
    have hP_c := p.cont_P R₀
    have hPt_c := p.cont_Pt R₀
    unfold dt
    exact ((continuousOn_const.mul hP_c).sub (hSig_c.mul hPt_c)).div (hP_c.pow 2)
      (fun q hq => pow_ne_zero 2 (p.P_pos hq.1.1 hq.2).ne')
  c_cont := by
    intro i
    have hP_c := p.cont_P R₀
    have hSig_c := p.cont_Sig R₀
    have hdenA : ∀ q ∈ Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1, p.A * p.L ^ 2 * p.P q.1 q.2 ≠ 0 :=
      fun q hq => mul_ne_zero (mul_ne_zero p.hA.ne' (pow_ne_zero 2 p.L_pos.ne'))
        (p.P_pos hq.1.1 hq.2).ne'
    have hdenB : ∀ q ∈ Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1, p.B * p.L ^ 2 * p.P q.1 q.2 ≠ 0 :=
      fun q hq => mul_ne_zero (mul_ne_zero p.hB.ne' (pow_ne_zero 2 p.L_pos.ne'))
        (p.P_pos hq.1.1 hq.2).ne'
    fin_cases i <;>
      simp only [c, cNum0, cNum1] <;>
      fun_prop (disch := first | norm_num | (intro q hq; first | exact hdenA q hq | exact hdenB q hq))
  cR_cont := by
    intro i
    have hP_c := p.cont_P R₀
    have hPR_c := p.cont_PR R₀
    have hSig_c := p.cont_Sig R₀
    have hdenA : ∀ q ∈ Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1, p.A * p.L ^ 2 * p.P q.1 q.2 ^ 2 ≠ 0 :=
      fun q hq => mul_ne_zero (mul_ne_zero p.hA.ne' (pow_ne_zero 2 p.L_pos.ne'))
        (pow_ne_zero 2 (p.P_pos hq.1.1 hq.2).ne')
    have hdenB : ∀ q ∈ Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1, p.B * p.L ^ 2 * p.P q.1 q.2 ^ 2 ≠ 0 :=
      fun q hq => mul_ne_zero (mul_ne_zero p.hB.ne' (pow_ne_zero 2 p.L_pos.ne'))
        (pow_ne_zero 2 (p.P_pos hq.1.1 hq.2).ne')
    fin_cases i <;>
      simp only [cR, cNum0, cNum1] <;>
      fun_prop (disch := first | norm_num | (intro q hq; first | exact hdenA q hq | exact hdenB q hq))
  ct_cont := by
    intro i
    have hP_c := p.cont_P R₀
    have hPt_c := p.cont_Pt R₀
    have hSig_c := p.cont_Sig R₀
    have hdenA : ∀ q ∈ Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1, p.A * p.L ^ 2 * p.P q.1 q.2 ^ 2 ≠ 0 :=
      fun q hq => mul_ne_zero (mul_ne_zero p.hA.ne' (pow_ne_zero 2 p.L_pos.ne'))
        (pow_ne_zero 2 (p.P_pos hq.1.1 hq.2).ne')
    have hdenB : ∀ q ∈ Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1, p.B * p.L ^ 2 * p.P q.1 q.2 ^ 2 ≠ 0 :=
      fun q hq => mul_ne_zero (mul_ne_zero p.hB.ne' (pow_ne_zero 2 p.L_pos.ne'))
        (pow_ne_zero 2 (p.P_pos hq.1.1 hq.2).ne')
    fin_cases i <;>
      simp only [ct, cNum0, cNum1] <;>
      fun_prop (disch := first | norm_num | (intro q hq; first | exact hdenA q hq | exact hdenB q hq))
  ratioSlope_cont := by
    intro i
    have hSig_c := p.cont_Sig R₀
    have hSig0_c := p.cont_Sig0 R₀
    have hP1_c := p.cont_P1 R₀
    have hden : ∀ q ∈ Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1, p.Sig q.1 q.2 ^ 2 * p.Sig0 q.2 ^ 2 ≠ 0 :=
      fun q hq => mul_ne_zero (pow_ne_zero 2 (p.Sig_pos hq.1.1 hq.2).ne')
        (pow_ne_zero 2 (p.Sig0_pos hq.2).ne')
    have hA_den : 2 * p.A * p.L ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero p.hA.ne') (pow_ne_zero 2 p.L_pos.ne')
    have hB_den : 2 * p.B * p.L ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero p.hB.ne') (pow_ne_zero 2 p.L_pos.ne')
    fin_cases i <;>
      simp only [ratioSlope, Sfb0_0, Sfb0_1, Sfb1_0, Sfb1_1] <;>
      fun_prop (disch := first | exact hA_den | exact hB_den | (intro q hq; exact hden q hq))
  d_hasDeriv_R := fun _ hR _ ht => p.d_hasDeriv_R hR.1.le (Ioo_subset_Icc_self ht)
  d_hasDeriv_t := fun _ hR _ ht => p.d_hasDeriv_t hR.1.le (Ioo_subset_Icc_self ht)
  c_hasDeriv_R := fun _ hR _ ht i => p.c_hasDeriv_R hR.1.le (Ioo_subset_Icc_self ht) i
  c_hasDeriv_t := fun _ hR _ ht i => p.c_hasDeriv_t hR.1.le (Ioo_subset_Icc_self ht) i
  f_hasDeriv_R := fun _ hR _ ht i j => p.f_hasDeriv_R hR.1.le (Ioo_subset_Icc_self ht) i j
  f_hasDeriv_t := fun _ hR _ ht i j => p.f_hasDeriv_t hR.1.le (Ioo_subset_Icc_self ht) i j
  fLogR_mul := fun _ hR _ ht => p.fLogR_mul hR.1.le (Ioo_subset_Icc_self ht)
  fLogt_mul := fun _ hR _ ht => p.fLogt_mul hR.1.le (Ioo_subset_Icc_self ht)

/-! ### Closed-form polar profile and exact Komar-flux integral -/

/-- Exact closed-form angular polar profile `K(t)` for arbitrary unequal spins `(A, B, e₁, e₂)`. -/
theorem profile_formula (R₀ : ℝ) (hR₀ : 0 < R₀) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (p.collar R₀ hR₀).profile t =
      ![2 * p.A * p.B * p.L ^ 2 / p.W t ^ 2,
        p.e₁ * p.A * p.B * p.L ^ 2 * (t - 1) * (p.W t + 2 * p.A) / (2 * p.W t ^ 2),
        -p.e₂ * p.A * p.B * p.L ^ 2 * (t + 1) * (p.W t + 2 * p.B) / (2 * p.W t ^ 2)] := by
  rw [(p.collar R₀ hR₀).profile_eq_on ht]
  have hW : p.W t ≠ 0 := (p.W_pos ht).ne'
  have hS0 : p.Sig0 t ≠ 0 := (p.Sig0_pos ht).ne'
  have hA : p.A ≠ 0 := p.hA.ne'
  have hB : p.B ≠ 0 := p.hB.ne'
  have hL : p.L ≠ 0 := p.L_pos.ne'
  have he1 : p.e₁ ^ 2 = 1 := p.he₁
  have he2 : p.e₂ ^ 2 = 1 := p.he₂
  have hfb0 := p.Sfb0_eq le_rfl ht
  have hfb1 := p.Sfb1_eq le_rfl ht
  have hSz : p.Sig 0 t = p.Sig0 t := by simp [Sig]
  rw [hSz, zero_mul, add_zero] at hfb0 hfb1
  have hw0 : -(p.f 0 t *ᵥ p.b) 0 / (2 * p.d 0 t) =
      p.e₁ * p.A * p.B * p.L ^ 2 * (t - 1) * (p.W t + 2 * p.A) / (2 * p.W t ^ 2) := by
    have hmul : (p.f 0 t *ᵥ p.b) 0 = p.Sfb0_0 t / p.Sig0 t := eq_div_of_mul_eq hS0 (by linarith)
    rw [hmul, d, p.P_zero, hSz]
    unfold P0 Sfb0_0 Sig0
    field_simp [hW, hA, hL]
    ring
  have hw1 : -(p.f 0 t *ᵥ p.b) 1 / (2 * p.d 0 t) =
      -p.e₂ * p.A * p.B * p.L ^ 2 * (t + 1) * (p.W t + 2 * p.B) / (2 * p.W t ^ 2) := by
    have hmul : (p.f 0 t *ᵥ p.b) 1 = p.Sfb1_0 t / p.Sig0 t := eq_div_of_mul_eq hS0 (by linarith)
    rw [hmul, d, p.P_zero, hSz]
    unfold P0 Sfb1_0 Sig0
    field_simp [hW, hB, hL]
    ring
  ext i
  fin_cases i
  · simp only [collar, embedL, Ω, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [hw0, hw1]
    field_simp [hW, hL]
    unfold W L
    ring_nf
    simp only [he1, he2, mul_one, one_mul]
    ring
  · simp only [collar, embedL, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_one]
    exact hw0
  · simp only [collar, embedL, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_two]
    exact hw1

/-- Exact Komar-flux integral of the polar profile over `[-1, 1]` for arbitrary
unequal spins `(A, B, e₁, e₂)`:
`∫_{-1}^1 K(t) dt = ![L², -e₁ A L², -e₂ B L²]`. -/
theorem profile_integral (R₀ : ℝ) (hR₀ : 0 < R₀) :
    (∫ t in (-1 : ℝ)..1, (p.collar R₀ hR₀).profile t 0) = p.L ^ 2 ∧
    (∫ t in (-1 : ℝ)..1, (p.collar R₀ hR₀).profile t 1) = -p.e₁ * p.A * p.L ^ 2 ∧
    (∫ t in (-1 : ℝ)..1, (p.collar R₀ hR₀).profile t 2) = -p.e₂ * p.B * p.L ^ 2 := by
  have hcont := (p.collar R₀ hR₀).profile_continuous
  have hW_deriv : ∀ t : ℝ, HasDerivAt p.W (p.A - p.B) t := by
    intro t
    unfold W
    have h1 : HasDerivAt (fun x : ℝ => p.A * (1 + x)) p.A t := by
      simpa using ((hasDerivAt_id t).const_add 1).const_mul p.A
    have h2 : HasDerivAt (fun x : ℝ => p.B * (1 - x)) (-p.B) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).const_mul p.B
    simpa [sub_eq_add_neg] using h1.fun_add h2
  have hW_m1 : p.W (-1) = 2 * p.B := by unfold W; ring
  have hW_p1 : p.W 1 = 2 * p.A := by unfold W; ring
  have hA_ne : p.A ≠ 0 := p.hA.ne'
  have hB_ne : p.B ≠ 0 := p.hB.ne'
  refine ⟨?_, ?_, ?_⟩
  · -- Component 0: antiderivative `Φ₀(t) = L² (A(1+t) - B(1-t)) / (2 W(t))`
    let Φ₀ : ℝ → ℝ := fun t => p.L ^ 2 * (p.A * (1 + t) - p.B * (1 - t)) / (2 * p.W t)
    have hderiv : ∀ t ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt Φ₀ ((p.collar R₀ hR₀).profile t 0) t := by
      intro t ht
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      rw [p.profile_formula R₀ hR₀ ht]
      simp only [Fin.isValue, Matrix.cons_val_zero]
      have hW_ne : p.W t ≠ 0 := (p.W_pos ht).ne'
      have hnum : HasDerivAt (fun x : ℝ => p.L ^ 2 * (p.A * (1 + x) - p.B * (1 - x)))
          (p.L ^ 2 * (p.A + p.B)) t := by
        have h1 : HasDerivAt (fun x : ℝ => p.A * (1 + x)) p.A t := by
          simpa using ((hasDerivAt_id t).const_add 1).const_mul p.A
        have h2 : HasDerivAt (fun x : ℝ => p.B * (1 - x)) (-p.B) t := by
          simpa using ((hasDerivAt_id t).const_sub 1).const_mul p.B
        simpa [sub_neg_eq_add] using (h1.fun_sub h2).const_mul (p.L ^ 2)
      have hden : HasDerivAt (fun x : ℝ => 2 * p.W x) (2 * (p.A - p.B)) t :=
        (hW_deriv t).const_mul 2
      convert hnum.fun_div hden (mul_ne_zero two_ne_zero hW_ne) using 1
      field_simp [hW_ne]
      unfold W L; ring
    have hint : IntervalIntegrable (fun t => (p.collar R₀ hR₀).profile t 0) MeasureTheory.volume (-1) 1 :=
      ((continuous_apply 0).comp hcont).intervalIntegrable (-1) 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [Φ₀]
    rw [hW_p1, hW_m1]
    field_simp [hA_ne, hB_ne]; ring
  · -- Component 1: antiderivative `Φ₁(t) = e₁ A B L² (t - 1)² / (2 W(t))`
    let Φ₁ : ℝ → ℝ := fun t => p.e₁ * p.A * p.B * p.L ^ 2 * (t - 1) ^ 2 / (2 * p.W t)
    have hderiv : ∀ t ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt Φ₁ ((p.collar R₀ hR₀).profile t 1) t := by
      intro t ht
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      rw [p.profile_formula R₀ hR₀ ht]
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
      have hW_ne : p.W t ≠ 0 := (p.W_pos ht).ne'
      have hnum : HasDerivAt (fun x : ℝ => p.e₁ * p.A * p.B * p.L ^ 2 * (x - 1) ^ 2)
          (p.e₁ * p.A * p.B * p.L ^ 2 * (2 * (t - 1))) t := by
        have hsq : HasDerivAt (fun x : ℝ => (x - 1) ^ 2) (2 * (t - 1)) t := by
          convert ((hasDerivAt_id t).sub_const 1).fun_pow 2 using 1
          simp only [id_eq]; norm_num
        exact hsq.const_mul (p.e₁ * p.A * p.B * p.L ^ 2)
      have hden : HasDerivAt (fun x : ℝ => 2 * p.W x) (2 * (p.A - p.B)) t :=
        (hW_deriv t).const_mul 2
      convert hnum.fun_div hden (mul_ne_zero two_ne_zero hW_ne) using 1
      field_simp [hW_ne]
      unfold W; ring
    have hint : IntervalIntegrable (fun t => (p.collar R₀ hR₀).profile t 1) MeasureTheory.volume (-1) 1 :=
      ((continuous_apply 1).comp hcont).intervalIntegrable (-1) 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [Φ₁]
    rw [hW_p1, hW_m1]
    field_simp [hA_ne, hB_ne]; ring
  · -- Component 2: antiderivative `Φ₂(t) = -e₂ A B L² (t + 1)² / (2 W(t))`
    let Φ₂ : ℝ → ℝ := fun t => -p.e₂ * p.A * p.B * p.L ^ 2 * (t + 1) ^ 2 / (2 * p.W t)
    have hderiv : ∀ t ∈ uIcc (-1 : ℝ) 1,
        HasDerivAt Φ₂ ((p.collar R₀ hR₀).profile t 2) t := by
      intro t ht
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
      rw [p.profile_formula R₀ hR₀ ht]
      simp only [Fin.isValue, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hW_ne : p.W t ≠ 0 := (p.W_pos ht).ne'
      have hnum : HasDerivAt (fun x : ℝ => -p.e₂ * p.A * p.B * p.L ^ 2 * (x + 1) ^ 2)
          (-p.e₂ * p.A * p.B * p.L ^ 2 * (2 * (t + 1))) t := by
        have hsq : HasDerivAt (fun x : ℝ => (x + 1) ^ 2) (2 * (t + 1)) t := by
          convert ((hasDerivAt_id t).add_const 1).fun_pow 2 using 1
          simp only [id_eq]; norm_num
        exact hsq.const_mul (-p.e₂ * p.A * p.B * p.L ^ 2)
      have hden : HasDerivAt (fun x : ℝ => 2 * p.W x) (2 * (p.A - p.B)) t :=
        (hW_deriv t).const_mul 2
      convert hnum.fun_div hden (mul_ne_zero two_ne_zero hW_ne) using 1
      field_simp [hW_ne]
      unfold W; ring
    have hint : IntervalIntegrable (fun t => (p.collar R₀ hR₀).profile t 2) MeasureTheory.volume (-1) 1 :=
      ((continuous_apply 2).comp hcont).intervalIntegrable (-1) 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    dsimp only [Φ₂]
    rw [hW_p1, hW_m1]
    field_simp [hA_ne, hB_ne]; ring

/-- Finite one-sided horizon-corner Gram limits `(P2)` at the two polar axes `t = -1` and `t = 1`. -/
theorem horizon_corner_grams :
    p.gramBL 0 (-1) =
      !![-1 + p.L / p.B, -p.e₁ * p.A * p.L / p.B, 0;
         -p.e₁ * p.A * p.L / p.B, p.A * p.L * (1 + p.A / p.B), 0;
         0, 0, 0] ∧
    p.gramBL 0 1 =
      !![-1 + p.L / p.A, 0, -p.e₂ * p.B * p.L / p.A;
         0, 0, 0;
         -p.e₂ * p.B * p.L / p.A, 0, p.B * p.L * (1 + p.B / p.A)] := by
  have hA : p.A ≠ 0 := p.hA.ne'
  have hB : p.B ≠ 0 := p.hB.ne'
  have hL : p.L ≠ 0 := p.L_pos.ne'
  have hSm1 : p.Sig 0 (-1) = p.L * p.B := by unfold Sig Sig0 W; ring
  have hSp1 : p.Sig 0 1 = p.L * p.A := by unfold Sig Sig0 W; ring
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp only [gramBL, f, hSm1, hSp1, Matrix.of_apply, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;>
    (field_simp [hA, hB, hL]; try ring)

end MPParams

/-! ## Part II: Exact calibration against merged `WeylBlackLens.ExtremeMP` -/

/-- The equal-spin specialization `A = B = 1`, `e₁ = e₂ = -1` (`L = 2`),
matching `TruthMines.Results.WeylBlackLens.ExtremeMP` (`μ = 4, a = b = 1`). -/
def equalSpinMP : MPParams where
  A := 1
  B := 1
  e₁ := -1
  e₂ := -1
  hA := one_pos
  hB := one_pos
  he₁ := by norm_num
  he₂ := by norm_num

theorem equalSpinMP_generator (R₀ : ℝ) (hR₀ : 0 < R₀) :
    (equalSpinMP.collar R₀ hR₀).generator = ExtremeMP.generator := by
  ext i
  fin_cases i <;>
    simp [ResolvedDegenerateCollar.generator, horizonGenerator, MPParams.collar,
      MPParams.Ω, MPParams.L, equalSpinMP, ExtremeMP.generator] <;>
    norm_num

theorem equalSpinMP_profile (R₀ : ℝ) (hR₀ : 0 < R₀) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    (equalSpinMP.collar R₀ hR₀).profile t = ExtremeMP.profile t := by
  rw [equalSpinMP.profile_formula R₀ hR₀ ht]
  ext i
  fin_cases i <;>
    simp [MPParams.W, MPParams.L, equalSpinMP, ExtremeMP.profile] <;>
    ring

theorem equalSpinMP_gram (R₀ : ℝ) (hR₀ : 0 < R₀) {R t : ℝ} (hR : 0 ≤ R) (ht : t ∈ Icc (-1 : ℝ) 1) :
    (equalSpinMP.collar R₀ hR₀).gram R t = ExtremeMP.G R t := by
  have h1 : (equalSpinMP.collar R₀ hR₀).gram R t = equalSpinMP.gramBL R t :=
    equalSpinMP.gram_eq_stationaryGram hR ht
  rw [h1, ExtremeMP.G_form]
  have hS : equalSpinMP.Sig R t = R + 2 := by
    unfold MPParams.Sig MPParams.Sig0 MPParams.W MPParams.L equalSpinMP; ring
  have hR2 : R + 2 ≠ 0 := by linarith
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [MPParams.gramBL, MPParams.f, hS, MPParams.L, ExtremeMP.H,
      Matrix.of_apply, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    simp only [equalSpinMP] <;>
    field_simp [hR2] <;> ring

private lemma equalSpinMP_fLog_eq (R t : ℝ) (hR : 0 < R) :
    let Q := R ^ 2 + 4 * R + 8
    equalSpinMP.f R t =
      !![(1 - t) / 2 * (R + 2) + (1 - t) ^ 2 / (R + 2), (1 - t ^ 2) / (R + 2);
         (1 - t ^ 2) / (R + 2), (1 + t) / 2 * (R + 2) + (1 + t) ^ 2 / (R + 2)] ∧
    equalSpinMP.fLogR R t =
      !![R * (R ^ 2 + 4 * R + 4 * t + 4) / ((R + 2) * Q),
         4 * R * (t - 1) / ((R + 2) * Q);
         -4 * R * (t + 1) / ((R + 2) * Q),
         R * (R ^ 2 + 4 * R - 4 * t + 4) / ((R + 2) * Q)] ∧
    equalSpinMP.fLogt R t =
      !![(t + 1) * (-R ^ 2 - 4 * R + 2 * t - 6) / (R + 2) ^ 2,
         2 * (t - 1) ^ 2 / (R + 2) ^ 2;
         -2 * (t + 1) ^ 2 / (R + 2) ^ 2,
         -(t - 1) * (R ^ 2 + 4 * R + 2 * t + 6) / (R + 2) ^ 2] := by
  have hR2 : R + 2 ≠ 0 := by linarith
  have hQ_pos : R ^ 2 + 4 * R + 8 ≠ 0 := by nlinarith
  have hSig : equalSpinMP.Sig R t = R + 2 := by
    unfold MPParams.Sig MPParams.Sig0 MPParams.W MPParams.L equalSpinMP; ring
  have hP_eq : equalSpinMP.P R t = (R + 2) * (R ^ 2 + 4 * R + 8) := by
    unfold MPParams.P MPParams.Sig MPParams.Sig0 MPParams.W MPParams.L equalSpinMP; ring
  refine ⟨?_, ?_, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [MPParams.f, hSig, Matrix.of_apply, Fin.reduceFinMk, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      (dsimp only [MPParams.L, equalSpinMP]; field_simp [hR2]; ring)
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [MPParams.fLogR, hSig, hP_eq, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
        Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      (dsimp only [MPParams.L, equalSpinMP]; field_simp [hR2, hQ_pos]; ring)
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [MPParams.fLogt, MPParams.ft, MPParams.f, hSig, hP_eq, Matrix.smul_apply,
        smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Fin.reduceFinMk,
        Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      (dsimp only [MPParams.L, equalSpinMP]; field_simp [hR2, hQ_pos]; ring)

private lemma equalSpinMP_hat_eq (R₀ : ℝ) (hR₀ : 0 < R₀) (ic jc R t : ℝ) (hR : 0 < R) :
    (equalSpinMP.collar R₀ hR₀).currentHatOp ic jc R t =
      !![0,
         R * (-R * ic + R * jc * t + R * jc - 2 * ic + 4 * jc * t + 4 * jc) / (2 * (R + 2) ^ 2),
         R * (-R * ic + R * jc * t - R * jc - 2 * ic + 4 * jc * t - 4 * jc) / (2 * (R + 2) ^ 2);
         -4 * ic * (t - 1) / R,
         (R ^ 2 * ic - R ^ 2 * jc * t - R ^ 2 * jc - 2 * R * ic * t + 4 * R * ic -
           4 * R * jc * t - 4 * R * jc - 4 * ic * t + 4 * ic + 2 * jc * t ^ 2 - 4 * jc * t - 6 * jc) /
           (R + 2) ^ 2,
         2 * (t - 1) * (-R * ic - 2 * ic + jc * t - jc) / (R + 2) ^ 2;
         4 * ic * (t + 1) / R,
         -2 * (t + 1) * (-R * ic - 2 * ic + jc * t + jc) / (R + 2) ^ 2,
         -(-R ^ 2 * ic + R ^ 2 * jc * t - R ^ 2 * jc - 2 * R * ic * t - 4 * R * ic +
           4 * R * jc * t - 4 * R * jc - 4 * ic * t - 4 * ic + 2 * jc * t ^ 2 + 4 * jc * t - 6 * jc) /
           (R + 2) ^ 2] := by
  have hR_ne : R ≠ 0 := hR.ne'
  have hR2 : R + 2 ≠ 0 := by linarith
  have hQ_pos : R ^ 2 + 4 * R + 8 ≠ 0 := by nlinarith
  have hSig : equalSpinMP.Sig R t = R + 2 := by
    unfold MPParams.Sig MPParams.Sig0 MPParams.W MPParams.L equalSpinMP; ring
  have hP_eq : equalSpinMP.P R t = (R + 2) * (R ^ 2 + 4 * R + 8) := by
    unfold MPParams.P MPParams.Sig MPParams.Sig0 MPParams.W MPParams.L equalSpinMP; ring
  have hPR_eq : equalSpinMP.PR R t = 3 * R ^ 2 + 12 * R + 16 := by
    unfold MPParams.PR MPParams.Sig MPParams.Sig0 MPParams.W MPParams.L equalSpinMP; ring
  have hPt_eq : equalSpinMP.Pt R t = 0 := by
    unfold MPParams.Pt MPParams.L equalSpinMP; ring
  have hd_eq : equalSpinMP.d R t = 1 / (R ^ 2 + 4 * R + 8) := by
    unfold MPParams.d; rw [hSig, hP_eq]; field_simp [hR2, hQ_pos]
  have hdR_eq : equalSpinMP.dR R t = -(2 * R + 4) / (R ^ 2 + 4 * R + 8) ^ 2 := by
    unfold MPParams.dR; rw [hSig, hP_eq, hPR_eq]; field_simp [hR2, hQ_pos]; ring
  have hdt_eq : equalSpinMP.dt R t = 0 := by
    unfold MPParams.dt; rw [hPt_eq]; simp [equalSpinMP]
  have hcN0 : equalSpinMP.cNum0 R t = -(R + 2) ^ 2 := by
    unfold MPParams.cNum0; rw [hSig]; unfold MPParams.L equalSpinMP; ring
  have hcN1 : equalSpinMP.cNum1 R t = -(R + 2) ^ 2 := by
    unfold MPParams.cNum1; rw [hSig]; unfold MPParams.L equalSpinMP; ring
  have hc0_eq : equalSpinMP.c R t 0 = (R + 2) / (4 * (R ^ 2 + 4 * R + 8)) := by
    simp only [MPParams.c, hcN0, hP_eq, Fin.isValue, Matrix.cons_val_zero]
    unfold MPParams.L equalSpinMP; field_simp [hR2, hQ_pos]; ring
  have hc1_eq : equalSpinMP.c R t 1 = (R + 2) / (4 * (R ^ 2 + 4 * R + 8)) := by
    simp only [MPParams.c, hcN1, hP_eq, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    unfold MPParams.L equalSpinMP; field_simp [hR2, hQ_pos]; ring
  have hcR0_eq : equalSpinMP.cR R t 0 = (-R ^ 2 - 4 * R) / (4 * (R ^ 2 + 4 * R + 8) ^ 2) := by
    simp only [MPParams.cR, hcN0, hSig, hP_eq, hPR_eq, Fin.isValue, Matrix.cons_val_zero]
    unfold MPParams.L equalSpinMP; field_simp [hR2, hQ_pos]; ring
  have hcR1_eq : equalSpinMP.cR R t 1 = (-R ^ 2 - 4 * R) / (4 * (R ^ 2 + 4 * R + 8) ^ 2) := by
    simp only [MPParams.cR, hcN1, hSig, hP_eq, hPR_eq, Fin.isValue, Matrix.cons_val_one,
      Matrix.cons_val_zero]
    unfold MPParams.L equalSpinMP; field_simp [hR2, hQ_pos]; ring
  have hct0_eq : equalSpinMP.ct R t 0 = 0 := by
    simp only [MPParams.ct, hPt_eq, Fin.isValue, Matrix.cons_val_zero]
    unfold MPParams.L equalSpinMP; ring
  have hct1_eq : equalSpinMP.ct R t 1 = 0 := by
    simp only [MPParams.ct, hPt_eq, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    unfold MPParams.L equalSpinMP; ring
  let Q := R ^ 2 + 4 * R + 8
  obtain ⟨hf_eq, hfLogR_eq, hfLogt_eq⟩ := equalSpinMP_fLog_eq R t hR
  have hq0_eq : (equalSpinMP.collar R₀ hR₀).q R t 0 = -R * (R + 4) / (2 * Q) := by
    simp only [ResolvedDegenerateCollar.q, MPParams.collar, hc0_eq, MPParams.b,
      Fin.isValue, Matrix.cons_val_zero]
    unfold MPParams.L equalSpinMP Q; field_simp [hQ_pos]; ring
  have hq1_eq : (equalSpinMP.collar R₀ hR₀).q R t 1 = -R * (R + 4) / (2 * Q) := by
    simp only [ResolvedDegenerateCollar.q, MPParams.collar, hc1_eq, MPParams.b,
      Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    unfold MPParams.L equalSpinMP Q; field_simp [hQ_pos]; ring
  have hdLogL_eq : (equalSpinMP.collar R₀ hR₀).dLogLOp ic jc R t =
      4 * ic * (R + 4) / Q := by
    simp only [ResolvedDegenerateCollar.dLogLOp, MPParams.collar, hd_eq, hdR_eq, hdt_eq]
    dsimp only [Q]; field_simp [hQ_pos]; ring
  have hdq0_eq : (equalSpinMP.collar R₀ hR₀).dqOp ic jc R t 0 =
      -8 * R * ic * (R + 2) / Q ^ 2 := by
    simp only [ResolvedDegenerateCollar.dqOp, ResolvedDegenerateCollar.cOp, MPParams.collar,
      hc0_eq, hcR0_eq, hct0_eq, MPParams.b, Fin.isValue, Matrix.cons_val_zero]
    unfold MPParams.L equalSpinMP Q; field_simp [hQ_pos]; ring
  have hdq1_eq : (equalSpinMP.collar R₀ hR₀).dqOp ic jc R t 1 =
      -8 * R * ic * (R + 2) / Q ^ 2 := by
    simp only [ResolvedDegenerateCollar.dqOp, ResolvedDegenerateCollar.cOp, MPParams.collar,
      hc1_eq, hcR1_eq, hct1_eq, MPParams.b, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]
    unfold MPParams.L equalSpinMP Q; field_simp [hQ_pos]; ring
  have hLstar : (equalSpinMP.collar R₀ hR₀).Lstar R t = R ^ 2 / Q := by
    simp only [ResolvedDegenerateCollar.Lstar, MPParams.collar, hd_eq, Q]; ring
  have hN_eq : Nmat ((equalSpinMP.collar R₀ hR₀).q R t) =
      !![1, -R * (R + 4) / (2 * Q), -R * (R + 4) / (2 * Q); 0, 1, 0; 0, 0, 1] := by
    unfold Nmat; rw [hq0_eq, hq1_eq]
  have hNinv_eq : NmatInv ((equalSpinMP.collar R₀ hR₀).q R t) =
      !![1, R * (R + 4) / (2 * Q), R * (R + 4) / (2 * Q); 0, 1, 0; 0, 0, 1] := by
    unfold NmatInv; rw [hq0_eq, hq1_eq]; ring_nf
  have hcore_eq :
      currentCore ((equalSpinMP.collar R₀ hR₀).Lstar R t)
        ((equalSpinMP.collar R₀ hR₀).Lstar R t * (equalSpinMP.collar R₀ hR₀).dLogLOp ic jc R t)
        ((equalSpinMP.collar R₀ hR₀).dqOp ic jc R t)
        ((equalSpinMP.collar R₀ hR₀).f R t)
        ((equalSpinMP.collar R₀ hR₀).fLogOp ic jc R t) =
      !![4 * ic * (R + 4) / Q, -8 * R * ic * (R + 2) / Q ^ 2, -8 * R * ic * (R + 2) / Q ^ 2;
         -4 * ic * (t - 1) / R,
           ic * (R * (R ^ 2 + 4 * R + 4 * t + 4) / ((R + 2) * Q)) +
             jc * ((t + 1) * (-R ^ 2 - 4 * R + 2 * t - 6) / (R + 2) ^ 2),
           ic * (4 * R * (t - 1) / ((R + 2) * Q)) + jc * (2 * (t - 1) ^ 2 / (R + 2) ^ 2);
         4 * ic * (t + 1) / R,
           ic * (-4 * R * (t + 1) / ((R + 2) * Q)) + jc * (-2 * (t + 1) ^ 2 / (R + 2) ^ 2),
           ic * (R * (R ^ 2 + 4 * R - 4 * t + 4) / ((R + 2) * Q)) +
             jc * (-(t - 1) * (R ^ 2 + 4 * R + 2 * t + 6) / (R + 2) ^ 2)] := by
    have hdq_vec : (equalSpinMP.collar R₀ hR₀).dqOp ic jc R t =
        ![-8 * R * ic * (R + 2) / Q ^ 2, -8 * R * ic * (R + 2) / Q ^ 2] := by
      ext k; fin_cases k
      · exact hdq0_eq
      · exact hdq1_eq
    have hf_c : (equalSpinMP.collar R₀ hR₀).f R t = equalSpinMP.f R t := rfl
    have hfLog : (equalSpinMP.collar R₀ hR₀).fLogOp ic jc R t =
        ic • equalSpinMP.fLogR R t + jc • equalSpinMP.fLogt R t := rfl
    rw [hLstar, hdLogL_eq, hdq_vec, hf_c, hf_eq, hfLog, hfLogR_eq, hfLogt_eq]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [currentCore, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.of_apply, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
      (dsimp only [Q]; try field_simp [hR_ne, hR2, hQ_pos]; try ring)
  ext i j
  rw [ResolvedDegenerateCollar.currentHatOp, hN_eq, hNinv_eq, hcore_eq]
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_three, Matrix.of_apply, Fin.reduceFinMk,
      Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons] <;>
    (dsimp only [Q]; field_simp [hR_ne, hR2, hQ_pos]; ring)

private lemma equalSpinMP_currentOp_eq (R₀ : ℝ) (hR₀ : 0 < R₀) (ic jc R t : ℝ) (hR : 0 < R) :
    (equalSpinMP.collar R₀ hR₀).currentOp ic jc R t =
      (ic / R) • ExtremeMP.P R t + jc • ExtremeMP.Q R t := by
  have hR_ne : R ≠ 0 := hR.ne'
  have hR2 : R + 2 ≠ 0 := by linarith
  have hB_eq : corotBasis (equalSpinMP.collar R₀ hR₀).Ω =
      !![1, 0, 0; -(1 / 2 : ℝ), 1, 0; -(1 / 2 : ℝ), 0, 1] := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [corotBasis, MPParams.collar, MPParams.Ω, MPParams.L, equalSpinMP] <;> norm_num
  have hBinv_eq : corotBasisInv (equalSpinMP.collar R₀ hR₀).Ω =
      !![1, 0, 0; (1 / 2 : ℝ), 1, 0; (1 / 2 : ℝ), 0, 1] := by
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [corotBasisInv, MPParams.collar, MPParams.Ω, MPParams.L, equalSpinMP] <;> norm_num
  ext i j
  rw [ResolvedDegenerateCollar.currentOp, hB_eq, hBinv_eq,
      equalSpinMP_hat_eq R₀ hR₀ ic jc R t hR]
  fin_cases i <;> fin_cases j <;>
    simp only [ExtremeMP.P, ExtremeMP.Q, ExtremeMP.D, ExtremeMP.E, ExtremeMP.column,
      ExtremeMP.drag, ExtremeMP.Angular.val, ExtremeMP.Angular.slope, ExtremeMP.H,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.of_apply, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] <;>
    (field_simp [hR_ne, hR2]; ring)

theorem equalSpinMP_Ucollar (R₀ : ℝ) (hR₀ : 0 < R₀) {R t S : ℝ} (hR : 0 < R) :
    (equalSpinMP.collar R₀ hR₀).Ucollar R t S = ExtremeMP.U R t S := by
  rw [ResolvedDegenerateCollar.Ucollar, equalSpinMP_currentOp_eq R₀ hR₀ (S ^ 2) (-t) R t hR]
  unfold ExtremeMP.U
  simp [sub_eq_add_neg, neg_smul]

theorem equalSpinMP_Vcollar (R₀ : ℝ) (hR₀ : 0 < R₀) {R t S : ℝ} (hR : 0 < R) :
    (equalSpinMP.collar R₀ hR₀).Vcollar R t S = ExtremeMP.V R t S := by
  rw [ResolvedDegenerateCollar.Vcollar, equalSpinMP_currentOp_eq R₀ hR₀ t 1 R t hR]
  unfold ExtremeMP.V
  rw [smul_add, smul_smul, one_smul]
  congr 1
  ring_nf

/-- **End-to-end calibration theorem**: discharging
`TruthMines.Results.WeylBlackLens.ExtremeMP.field.PolarBounds ExtremeMP.generator ExtremeMP.profile`
via the general `ResolvedDegenerateCollar.polarBounds_of_collar` theorem applied to
`equalSpinMP.collar 1 one_pos`. -/
theorem equalSpinMP_polarBounds :
    ExtremeMP.field.PolarBounds ExtremeMP.generator ExtremeMP.profile := by
  let col := equalSpinMP.collar 1 one_pos
  have hu : Continuous ExtremeMP.remainderU := by
    unfold ExtremeMP.remainderU ExtremeMP.remainder ExtremeMP.cross
      ExtremeMP.Angular.slope ExtremeMP.Angular.val
    fun_prop
  have hv : Continuous ExtremeMP.remainderV := by
    unfold ExtremeMP.remainderV ExtremeMP.remainder ExtremeMP.cross
      ExtremeMP.Angular.slope ExtremeMP.Angular.val
    fun_prop
  have hPB : ExtremeMP.field.PolarBounds col.generator col.profile := by
    refine col.polarBounds_of_collar ExtremeMP.field ?_ ?_ ?_
    · intro p hp1 _
      have hrad : 0 < rad 0 p := rad_open 0 hp1
      exact ⟨(equalSpinMP_Ucollar 1 one_pos hrad).symm,
             (equalSpinMP_Vcollar 1 one_pos hrad).symm⟩
    · intro p _ hrad_pos _ _
      have hrad_cont : ContinuousAt (rad 0) p := by unfold rad; fun_prop
      have hcs_cont : ContinuousAt (cs 0) p :=
        (continuous_snd.sub continuous_const).continuousAt.div hrad_cont hrad_pos.ne'
      have hsn_cont : ContinuousAt (sn 0) p :=
        continuous_fst.continuousAt.div hrad_cont hrad_pos.ne'
      have hH_cont : ContinuousAt (fun q : Plane => ExtremeMP.H (rad 0 q)) p := by
        unfold ExtremeMP.H
        exact continuousAt_const.div (hrad_cont.fun_add continuousAt_const) (by linarith)
      have hparam_cont : ContinuousAt ExtremeMP.parameters p :=
        hH_cont.prodMk (hcs_cont.prodMk hsn_cont)
      have hP_cont : ContinuousAt
          (fun q : Plane => Matrix.vecMulVec (ExtremeMP.profile (cs 0 q)) ExtremeMP.generator) p := by
        have hprof_cont : Continuous ExtremeMP.profile := by
          unfold ExtremeMP.profile; fun_prop
        exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
          (((continuous_apply i).comp hprof_cont).continuousAt.comp hcs_cont).mul
            continuousAt_const
      have hU_eq : ExtremeMP.field.U = fun q =>
          ExtremeMP.remainderU (ExtremeMP.parameters q) +
            (2 * q.1 ^ 2 / rad 0 q ^ 3) •
              Matrix.vecMulVec (ExtremeMP.profile (cs 0 q)) ExtremeMP.generator :=
        funext fun q => by
          have h := (ExtremeMP.residual q).1
          exact eq_add_of_sub_eq h
      have hV_eq : ExtremeMP.field.V = fun q =>
          ExtremeMP.remainderV (ExtremeMP.parameters q) +
            (2 * q.2 * q.1 / rad 0 q ^ 3) •
              Matrix.vecMulVec (ExtremeMP.profile (cs 0 q)) ExtremeMP.generator :=
        funext fun q => by
          have h := (ExtremeMP.residual q).2
          exact eq_add_of_sub_eq h
      rw [hU_eq, hV_eq]
      exact ⟨(hu.continuousAt.comp hparam_cont).add
          (((continuousAt_const.mul (continuousAt_fst.pow 2)).div (hrad_cont.pow 3)
            (pow_ne_zero 3 hrad_pos.ne')).smul hP_cont),
        (hv.continuousAt.comp hparam_cont).add
          ((((continuousAt_const.mul continuousAt_snd).mul continuousAt_fst).div (hrad_cont.pow 3)
            (pow_ne_zero 3 hrad_pos.ne')).smul hP_cont)⟩
    · intro C
      let T := Icc (-1 : ℝ) 1
      have hc : IsCompact (Icc (0 : ℝ) 1 ×ˢ T ×ˢ T) :=
        isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      obtain ⟨MU, hMU⟩ := hc.exists_bound_of_continuousOn hu.continuousOn
      obtain ⟨MV, hMV⟩ := hc.exists_bound_of_continuousOn hv.continuousOn
      refine ⟨max MU MV, fun p _ _ _ _ => ?_⟩
      have hcs : cs 0 p ∈ Icc (-1 : ℝ) 1 := abs_le.mp (trig_bound 0 p).1
      have hprof : col.profile (cs 0 p) = ExtremeMP.profile (cs 0 p) :=
        equalSpinMP_profile 1 one_pos hcs
      have hgen : col.generator = ExtremeMP.generator := equalSpinMP_generator 1 one_pos
      have ha : ExtremeMP.parameters p ∈ Icc (0 : ℝ) 1 ×ˢ T ×ˢ T := by
        have hr0 : 0 ≤ rad 0 p := Real.sqrt_nonneg _
        refine ⟨?_, hcs, abs_le.mp (trig_bound 0 p).2⟩
        change ExtremeMP.H (rad 0 p) ∈ Icc (0 : ℝ) 1
        unfold ExtremeMP.H
        exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩
      dsimp only
      rw [hprof, hgen, (ExtremeMP.residual p).1, (ExtremeMP.residual p).2]
      exact ⟨(hMU _ ha).trans (le_max_left _ _), (hMV _ ha).trans (le_max_right _ _)⟩
  refine ⟨by unfold ExtremeMP.profile; fun_prop, fun t => ?_, fun C => ?_⟩
  · simp [ExtremeMP.profile, ExtremeMP.generator, dotProduct, Fin.sum_univ_succ]; ring
  · rcases hPB with ⟨_, _, hB⟩
    obtain ⟨M, hM⟩ := hB C
    refine ⟨M, fun p hp1 hp1C hp2C => ?_⟩
    have hcs : cs 0 p ∈ Icc (-1 : ℝ) 1 := abs_le.mp (trig_bound 0 p).1
    have hprof : col.profile (cs 0 p) = ExtremeMP.profile (cs 0 p) :=
      equalSpinMP_profile 1 one_pos hcs
    have hgen : col.generator = ExtremeMP.generator := equalSpinMP_generator 1 one_pos
    simpa [hprof, hgen] using hM p hp1 hp1C hp2C

end

end TruthMines.Results.VacuumBlackLensNonexistence
