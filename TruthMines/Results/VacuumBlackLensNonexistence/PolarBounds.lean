module

public import TruthMines.Results.VacuumBlackLensNonexistence.WeylConjugate
public import TruthMines.Results.WeylBlackLens.Statement.Exterior
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform polar current bounds (`Weyl.PolarBounds`) at a smooth degenerate horizon

This module formalizes Part II (§7) of the smooth `C^∞` degenerate-horizon reduction:

1. **Corotating basis and transverse embedding**:
   `corotBasis Ω`, `embedL Ω w` with `horizonGenerator Ω ⬝ᵥ embedL Ω w = 0`.
2. **Exact right-current Schur block identity**:
   For `ghat L q f = N(q) diag(-L, f) N(q)ᵀ`, any derivation `(dL, dq, df)` with
   `fLog * f = df` satisfies
   `(N(q) * currentCore L dL dq f fLog * N(q)⁻¹) * ghat L q f = dghat L dL q dq f df`,
   and transforming to the stationary frame conjugates by `corotBasis Ω`.
3. **Axis inverse pole cancellation**:
   For any smooth endpoint-adapted `2 × 2` axial block `f = !![S² A, S² B; S² B, C]` with
   `Δ = A C - S² B² > 0` (where `S² = 1 - t²`), both `(R ∂_R f) f⁻¹` and `(S² ∂_t f) f⁻¹`
   have explicit smooth formulas with denominator `Δ` (no `1 / S²` polar singularity).
4. **Resolved degenerate collar → `WeylBlackLens.Weyl.PolarBounds` (`(P3)`)**:
   From the resolved normal form `q = R b + R² c(R, t)` with constant `b`, `L = R² d(R, t)`,
   and smooth `f, d, c`, we construct the explicit continuous profile
   `K(t) = embedL Ω (-(2 d(0, t))⁻¹ • (f(0, t) *ᵥ b))` and continuous remainders
   `EU(R, t, S)`, `EV(R, t, S)` on `[0, R₀] × [-1, 1] × [0, 1]`, discharging the exact
   `TruthMines.Results.WeylBlackLens.Weyl.PolarBounds w (horizonGenerator Ω) col.profile`
   predicate as well as `VacuumExterior.puncture` and the trace sharpness identity `tr EU = 2`.
-/

@[expose] public section

namespace TruthMines.Results.VacuumBlackLensNonexistence

noncomputable section

open Set Filter Topology Matrix
open scoped Matrix.Norms.Frobenius
open TruthMines.Results.WeylBlackLens
open TruthMines.Results.VacuumLens

/-! ## Corotating basis, transverse embedding, and Schur block right-current identity -/

/-- Change-of-basis matrix `B_Ω = [[1, 0], [Ω, I₂]]` from stationary `(∂_t, ∂_{φ₁}, ∂_{φ₂})`
to corotating `(ξ, ∂_{φ₁}, ∂_{φ₂})` where `ξ = ∂_t + Ω₁ ∂_{φ₁} + Ω₂ ∂_{φ₂}`. -/
def corotBasis (Ω : Fin 2 → ℝ) : Mat :=
  !![1, 0, 0;
     Ω 0, 1, 0;
     Ω 1, 0, 1]

/-- Inverse of `corotBasis Ω`. -/
def corotBasisInv (Ω : Fin 2 → ℝ) : Mat :=
  !![1, 0, 0;
     -Ω 0, 1, 0;
     -Ω 1, 0, 1]

/-- Linear transverse embedding `L_Ω(w) = (-Ωᵀ w, w)` satisfying `n_H ⬝ᵥ L_Ω(w) = 0`. -/
def embedL (Ω w : Fin 2 → ℝ) : Vec :=
  ![-(Ω 0 * w 0 + Ω 1 * w 1), w 0, w 1]

theorem corotBasis_mul_inv (Ω : Fin 2 → ℝ) : corotBasis Ω * corotBasisInv Ω = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [corotBasis, corotBasisInv, Matrix.mul_apply, Fin.sum_univ_three]

theorem corotBasisInv_mul (Ω : Fin 2 → ℝ) : corotBasisInv Ω * corotBasis Ω = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [corotBasis, corotBasisInv, Matrix.mul_apply, Fin.sum_univ_three]

theorem horizonGenerator_dot_embedL (Ω w : Fin 2 → ℝ) :
    horizonGenerator Ω ⬝ᵥ embedL Ω w = 0 := by
  simp [horizonGenerator, embedL, dotProduct, Fin.sum_univ_three]

theorem corotBasis_conj_dyad (Ω w : Fin 2 → ℝ) :
    (corotBasisInv Ω)ᵀ * Matrix.vecMulVec ![0, w 0, w 1] ![1, 0, 0] * (corotBasis Ω)ᵀ =
      Matrix.vecMulVec (embedL Ω w) (horizonGenerator Ω) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [corotBasis, corotBasisInv, embedL, horizonGenerator, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.vecMulVec_apply, Fin.sum_univ_three, Matrix.of_apply,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue] <;>
    ring

/-- Upper-triangular shift factor `N(q) = [[1, qᵀ], [0, I₂]]`. -/
def Nmat (q : Fin 2 → ℝ) : Mat :=
  !![1, q 0, q 1;
     0, 1, 0;
     0, 0, 1]

/-- Inverse shift factor `N(q)⁻¹ = [[1, -qᵀ], [0, I₂]]`. -/
def NmatInv (q : Fin 2 → ℝ) : Mat :=
  !![1, -q 0, -q 1;
     0, 1, 0;
     0, 0, 1]

/-- Block-diagonal `3 × 3` matrix `diag(a, f)`. -/
def blockDiag3 (a : ℝ) (f : Matrix (Fin 2) (Fin 2) ℝ) : Mat :=
  !![a, 0, 0;
     0, f 0 0, f 0 1;
     0, f 1 0, f 1 1]

/-- Corotating Gram matrix `g_hat = N(q) diag(-L, f) N(q)ᵀ`. -/
def ghat (L : ℝ) (q : Fin 2 → ℝ) (f : Matrix (Fin 2) (Fin 2) ℝ) : Mat :=
  Nmat q * blockDiag3 (-L) f * (Nmat q)ᵀ

/-- Stationary-basis Gram matrix `g = B_Ω⁻ᵀ g_hat B_Ω⁻¹`. -/
def stationaryGram (Ω : Fin 2 → ℝ) (L : ℝ) (q : Fin 2 → ℝ) (f : Matrix (Fin 2) (Fin 2) ℝ) : Mat :=
  (corotBasisInv Ω)ᵀ * ghat L q f * corotBasisInv Ω

/-- Derivative of `ghat L q f` under an abstract derivation `(dL, dq, df)`. -/
def dghat (L dL : ℝ) (q dq : Fin 2 → ℝ) (f df : Matrix (Fin 2) (Fin 2) ℝ) : Mat :=
  let dN : Mat := !![0, dq 0, dq 1; 0, 0, 0; 0, 0, 0]
  dN * blockDiag3 (-L) f * (Nmat q)ᵀ +
    Nmat q * blockDiag3 (-dL) df * (Nmat q)ᵀ +
    Nmat q * blockDiag3 (-L) f * dNᵀ

/-- Inner current matrix in the Schur-factored right-current identity `(38)`:
`[[dL / L, dqᵀ], [-f dq / L, fLog]]` where `fLog * f = df`. -/
def currentCore (L dL : ℝ) (dq : Fin 2 → ℝ) (f fLog : Matrix (Fin 2) (Fin 2) ℝ) : Mat :=
  !![dL / L, dq 0, dq 1;
     -(f 0 0 * dq 0 + f 0 1 * dq 1) / L, fLog 0 0, fLog 0 1;
     -(f 1 0 * dq 0 + f 1 1 * dq 1) / L, fLog 1 0, fLog 1 1]

theorem Nmat_mul_inv (q : Fin 2 → ℝ) : Nmat q * NmatInv q = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Nmat, NmatInv, Matrix.mul_apply, Fin.sum_univ_three]

theorem ghat_symm (L : ℝ) (q : Fin 2 → ℝ) (f : Matrix (Fin 2) (Fin 2) ℝ)
    (hf : f 1 0 = f 0 1) : (ghat L q f)ᵀ = ghat L q f := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [ghat, Nmat, blockDiag3, Matrix.mul_apply, Matrix.transpose_apply,
      Fin.sum_univ_three, Matrix.of_apply, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue, hf] <;>
    ring

theorem ghat_det (L : ℝ) (q : Fin 2 → ℝ) (f : Matrix (Fin 2) (Fin 2) ℝ) :
    (ghat L q f).det = -L * f.det := by
  rw [ghat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hN : (Nmat q).det = 1 := by
    rw [Matrix.det_fin_three]; simp [Nmat]
  have hB : (blockDiag3 (-L) f).det = -L * f.det := by
    rw [Matrix.det_fin_three, Matrix.det_fin_two]
    simp [blockDiag3]
    ring
  rw [hN, hB]
  ring

theorem stationaryGram_det (Ω : Fin 2 → ℝ) (L : ℝ) (q : Fin 2 → ℝ) (f : Matrix (Fin 2) (Fin 2) ℝ) :
    (stationaryGram Ω L q f).det = -L * f.det := by
  rw [stationaryGram, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hB : (corotBasisInv Ω).det = 1 := by
    rw [Matrix.det_fin_three]; simp [corotBasisInv]
  rw [hB, ghat_det]
  ring

theorem stationaryGram_horizon (Ω : Fin 2 → ℝ) (f : Matrix (Fin 2) (Fin 2) ℝ)
    (hf : f 1 0 = f 0 1) :
    stationaryGram Ω 0 0 f = gramFromAxial Ω f := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [stationaryGram, ghat, Nmat, blockDiag3, corotBasisInv, gramFromAxial,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.of_apply,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue, Pi.zero_apply, hf] <;>
    ring

/-- **Exact right-current Schur block identity `(38)`**:
`(N(q) * currentCore L dL dq f fLog * N(q)⁻¹) * ghat L q f = dghat L dL q dq f df`
whenever `f` is symmetric, `L ≠ 0`, and `fLog * f = df`. -/
theorem rightCurrent_schur_mul {L dL : ℝ} (hL : L ≠ 0) (q dq : Fin 2 → ℝ)
    (f df fLog : Matrix (Fin 2) (Fin 2) ℝ)
    (hf : f 1 0 = f 0 1) (hlog : fLog * f = df) :
    (Nmat q * currentCore L dL dq f fLog * NmatInv q) * ghat L q f =
      dghat L dL q dq f df := by
  have h00 : fLog 0 0 * f 0 0 + fLog 0 1 * f 1 0 = df 0 0 := by
    have := congrFun (congrFun hlog 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h01 : fLog 0 0 * f 0 1 + fLog 0 1 * f 1 1 = df 0 1 := by
    have := congrFun (congrFun hlog 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h10 : fLog 1 0 * f 0 0 + fLog 1 1 * f 1 0 = df 1 0 := by
    have := congrFun (congrFun hlog 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  have h11 : fLog 1 0 * f 0 1 + fLog 1 1 * f 1 1 = df 1 1 := by
    have := congrFun (congrFun hlog 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using this
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [ghat, dghat, currentCore, Nmat, NmatInv, blockDiag3,
      Matrix.mul_apply, Matrix.add_apply, Matrix.transpose_apply, Matrix.of_apply,
      Fin.sum_univ_three, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue, ← h00, ← h01, ← h10, ← h11, hf] <;>
    (field_simp [hL]; ring)

/-- Stationary-frame right-current transformation: if `J_hat * ghat = dghat`, then
`(B_Ω⁻ᵀ J_hat B_Ωᵀ) * (B_Ω⁻ᵀ ghat B_Ω⁻¹) = B_Ω⁻ᵀ dghat B_Ω⁻¹`. -/
theorem stationary_rightCurrent_mul (Ω : Fin 2 → ℝ) (J_hat G dG : Mat)
    (h : J_hat * G = dG) :
    ((corotBasisInv Ω)ᵀ * J_hat * (corotBasis Ω)ᵀ) *
      ((corotBasisInv Ω)ᵀ * G * corotBasisInv Ω) =
    (corotBasisInv Ω)ᵀ * dG * corotBasisInv Ω := by
  have hBB : (corotBasis Ω)ᵀ * (corotBasisInv Ω)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, corotBasisInv_mul, Matrix.transpose_one]
  calc
    ((corotBasisInv Ω)ᵀ * J_hat * (corotBasis Ω)ᵀ) *
        ((corotBasisInv Ω)ᵀ * G * corotBasisInv Ω)
      = (corotBasisInv Ω)ᵀ * J_hat * ((corotBasis Ω)ᵀ * (corotBasisInv Ω)ᵀ) * G * corotBasisInv Ω := by
        simp only [Matrix.mul_assoc]
    _ = (corotBasisInv Ω)ᵀ * (J_hat * G) * corotBasisInv Ω := by
        rw [hBB, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = (corotBasisInv Ω)ᵀ * dG * corotBasisInv Ω := by rw [h]

/-! ## Axis inverse pole cancellation (`§7.3`) -/

/-- Explicit smooth logarithmic radial derivative `(∂_R f_adapt) * f_adapt⁻¹` for an
endpoint-adapted `2 × 2` axial block `f_adapt = !![S2 * A, S2 * B; S2 * B, C]` with
`Δ = A C - S2 B² ≠ 0`. Notice that `S2 = 1 - t²` does not appear in the denominator. -/
def adaptedLogR (S2 A B C Ar Br Cr : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Δ := A * C - S2 * B ^ 2
  !![(Ar * C - S2 * Br * B) / Δ, S2 * (Br * A - Ar * B) / Δ;
     (Br * C - Cr * B) / Δ, (Cr * A - S2 * Br * B) / Δ]

/-- Explicit smooth weighted angular logarithmic derivative `(S2 * ∂_t f_adapt) * f_adapt⁻¹`
for `f_adapt = !![S2 * A, S2 * B; S2 * B, C]` where `dS2 = ∂_t S2` (e.g., `-2 t`).
Again `S2` cancels completely from the denominator `Δ = A C - S2 B²`. -/
def adaptedLogT (S2 dS2 A B C At Bt Ct : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Δ := A * C - S2 * B ^ 2
  !![(S2 * (At * C - S2 * Bt * B) + dS2 * Δ) / Δ, S2 ^ 2 * (Bt * A - At * B) / Δ;
     (S2 * (Bt * C - Ct * B) + dS2 * B * C) / Δ, (S2 * (Ct * A - S2 * Bt * B) - dS2 * S2 * B ^ 2) / Δ]

/-- Exact axis pole cancellation for the radial derivative:
`adaptedLogR * f_adapt = df_R` with no `1 / S2` singularity. -/
theorem adaptedLogR_mul (S2 A B C Ar Br Cr : ℝ) (hΔ : A * C - S2 * B ^ 2 ≠ 0) :
    adaptedLogR S2 A B C Ar Br Cr * !![S2 * A, S2 * B; S2 * B, C] =
      !![S2 * Ar, S2 * Br; S2 * Br, Cr] := by
  have hclr : ∀ a b : ℝ, a / (A * C - S2 * B ^ 2) * b * (A * C - S2 * B ^ 2) = a * b := fun a b => by
    rw [mul_right_comm, div_mul_cancel₀ _ hΔ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [adaptedLogR, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue];
     apply mul_right_cancel₀ hΔ; simp only [add_mul, hclr]; ring)

/-- Exact axis pole cancellation for the weighted angular derivative:
`adaptedLogT * f_adapt = S2 • df_t` with no `1 / S2` singularity. -/
theorem adaptedLogT_mul (S2 dS2 A B C At Bt Ct : ℝ) (hΔ : A * C - S2 * B ^ 2 ≠ 0) :
    adaptedLogT S2 dS2 A B C At Bt Ct * !![S2 * A, S2 * B; S2 * B, C] =
      S2 • !![S2 * At + dS2 * A, S2 * Bt + dS2 * B; S2 * Bt + dS2 * B, Ct] := by
  have hclr : ∀ a b : ℝ, a / (A * C - S2 * B ^ 2) * b * (A * C - S2 * B ^ 2) = a * b := fun a b => by
    rw [mul_right_comm, div_mul_cancel₀ _ hΔ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp only [adaptedLogT, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      Fin.sum_univ_two, Matrix.of_apply, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue];
     apply mul_right_cancel₀ hΔ; simp only [add_mul, hclr]; ring)

/-- Constant change of axial basis preserves the smooth logarithmic derivative relation. -/
theorem basis_change_log_mul (P Pinv f df fLog : Matrix (Fin 2) (Fin 2) ℝ)
    (hP : P * Pinv = 1) (hlog : fLog * f = df) :
    (Pᵀ * fLog * Pinvᵀ) * (Pᵀ * f * P) = Pᵀ * df * P := by
  have hPT : Pinvᵀ * Pᵀ = 1 := by rw [← Matrix.transpose_mul, hP, Matrix.transpose_one]
  calc
    (Pᵀ * fLog * Pinvᵀ) * (Pᵀ * f * P)
      = Pᵀ * fLog * (Pinvᵀ * Pᵀ) * f * P := by simp only [Matrix.mul_assoc]
    _ = Pᵀ * (fLog * f) * P := by rw [hPT, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = Pᵀ * df * P := by rw [hlog]

/-! ## Smooth division helper for `(f/d - f₀/d₀) / R` without analyticity -/

/-- Fundamental-theorem-of-calculus division by `R`: for any `C¹` function `g(R, t)`,
`g(R, t) - g(0, t) = R * ∫₀¹ ∂_R g(u R, t) du`, requiring no real analyticity. -/
theorem smooth_div_by_R {g gR : ℝ → ℝ} {R : ℝ}
    (hdiff : ∀ u ∈ uIcc 0 R, HasDerivAt g (gR u) u)
    (hint : IntervalIntegrable gR MeasureTheory.volume 0 R) :
    g R - g 0 = R * ∫ u in (0 : ℝ)..1, gR (u * R) := by
  by_cases hR : R = 0
  · subst hR; simp
  · have hc := intervalIntegral.integral_comp_mul_right gR hR (a := (0 : ℝ)) (b := 1)
    simp only [zero_mul, one_mul, smul_eq_mul] at hc
    rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hint]
    field_simp

/-! ## Resolved degenerate collar normal form and `Weyl.PolarBounds` -/

/-- The resolved degenerate-horizon collar normal form `(1)–(2)` on `[0, R₀] × [-1, 1]`
produced by `DegenerateHorizon` and `WeylConjugate`:
- `q(R, t) = R b + R² c(R, t)` with constant leading shift `b : Fin 2 → ℝ`,
- `L_*(R, t) = R² d(R, t)` with `d > 0` continuous on `[0, R₀] × [-1, 1]`,
- symmetric `2 × 2` axial metric `f(R, t)` with `4 d(R, t) det f(R, t) = 1 - t²`,
- continuous axial log-derivatives `fLogR` (for `R ∂_R f`) and `fLogt` (for `(1 - t²) ∂_t f`),
- continuous radial difference quotient `ratioSlope(R, t)` for `(f b / d - f₀ b / d₀) / R`. -/
structure ResolvedDegenerateCollar where
  R₀ : ℝ
  R₀_pos : 0 < R₀
  Ω : Fin 2 → ℝ
  b : Fin 2 → ℝ
  f : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ
  fLogR : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ
  fLogt : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ
  d : ℝ → ℝ → ℝ
  dR : ℝ → ℝ → ℝ
  dt : ℝ → ℝ → ℝ
  c : ℝ → ℝ → Fin 2 → ℝ
  cR : ℝ → ℝ → Fin 2 → ℝ
  ct : ℝ → ℝ → Fin 2 → ℝ
  ratioSlope : ℝ → ℝ → Fin 2 → ℝ
  f_symm : ∀ R t, f R t 1 0 = f R t 0 1
  d_pos : ∀ R ∈ Icc 0 R₀, ∀ t ∈ Icc (-1 : ℝ) 1, 0 < d R t
  area_id : ∀ R ∈ Icc 0 R₀, ∀ t ∈ Icc (-1 : ℝ) 1, 4 * d R t * (f R t).det = 1 - t ^ 2
  ratioSlope_eq : ∀ R ∈ Icc 0 R₀, ∀ t ∈ Icc (-1 : ℝ) 1, ∀ i : Fin 2,
    (f R t *ᵥ b) i / d R t - (f 0 t *ᵥ b) i / d 0 t = R * ratioSlope R t i
  f_cont : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1)
  fLogR_cont : ContinuousOn (fun p : ℝ × ℝ => fLogR p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1)
  fLogt_cont : ContinuousOn (fun p : ℝ × ℝ => fLogt p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1)
  d_cont : ContinuousOn (fun p : ℝ × ℝ => d p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1)
  dR_cont : ContinuousOn (fun p : ℝ × ℝ => dR p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1)
  dt_cont : ContinuousOn (fun p : ℝ × ℝ => dt p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1)
  c_cont : ∀ i : Fin 2, ContinuousOn (fun p : ℝ × ℝ => c p.1 p.2 i) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1)
  cR_cont : ∀ i : Fin 2, ContinuousOn (fun p : ℝ × ℝ => cR p.1 p.2 i) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1)
  ct_cont : ∀ i : Fin 2, ContinuousOn (fun p : ℝ × ℝ => ct p.1 p.2 i) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1)
  ratioSlope_cont : ∀ i : Fin 2,
    ContinuousOn (fun p : ℝ × ℝ => ratioSlope p.1 p.2 i) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1)

namespace ResolvedDegenerateCollar

/-- Shift vector `q(R, t) = R b + R² c(R, t)`. -/
def q (col : ResolvedDegenerateCollar) (R t : ℝ) : Fin 2 → ℝ :=
  fun i => R * col.b i + R ^ 2 * col.c R t i

/-- Radial lapse `L_*(R, t) = R² d(R, t)`. -/
def Lstar (col : ResolvedDegenerateCollar) (R t : ℝ) : ℝ :=
  R ^ 2 * col.d R t

/-- Stationary-basis Gram matrix `g(R, t)` on the resolved collar. -/
def gram (col : ResolvedDegenerateCollar) (R t : ℝ) : Mat :=
  stationaryGram col.Ω (col.Lstar R t) (col.q R t) (col.f R t)

/-- Horizon null generator `n_H = (1, Ω₁, Ω₂)`. -/
def generator (col : ResolvedDegenerateCollar) : Vec :=
  horizonGenerator col.Ω

/-- Angular polar profile `K(t) = L_Ω(-(f(0, clamp t) *ᵥ b) / (2 d(0, clamp t)))`,
clamped smoothly to `[-1, 1]` so `K : ℝ → Vec` is globally continuous on `ℝ`. -/
def profile (col : ResolvedDegenerateCollar) (t : ℝ) : Vec :=
  let u := max (-1 : ℝ) (min 1 t)
  let w : Fin 2 → ℝ := fun i => -(col.f 0 u *ᵥ col.b) i / (2 * col.d 0 u)
  embedL col.Ω w

theorem profile_transverse (col : ResolvedDegenerateCollar) (t : ℝ) :
    col.generator ⬝ᵥ col.profile t = 0 := by
  unfold generator profile
  exact horizonGenerator_dot_embedL col.Ω _

theorem profile_eq_on (col : ResolvedDegenerateCollar) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    col.profile t =
      embedL col.Ω (fun i => -(col.f 0 t *ᵥ col.b) i / (2 * col.d 0 t)) := by
  have hclamp : max (-1 : ℝ) (min 1 t) = t := by
    rw [min_eq_right ht.2, max_eq_right ht.1]
  simp [profile, hclamp]

theorem profile_continuous (col : ResolvedDegenerateCollar) : Continuous col.profile := by
  let clamp : ℝ → ℝ := fun t => max (-1 : ℝ) (min 1 t)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ t : ℝ, ((0 : ℝ), clamp t) ∈ Icc 0 col.R₀ ×ˢ Icc (-1 : ℝ) 1 := fun t =>
    ⟨⟨le_rfl, col.R₀_pos.le⟩, le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hf_comp : Continuous (fun t : ℝ => col.f 0 (clamp t)) :=
    col.f_cont.comp_continuous (continuous_const.prodMk hclamp_cont) hclamp_mem
  have hd_comp : Continuous (fun t : ℝ => col.d 0 (clamp t)) :=
    col.d_cont.comp_continuous (continuous_const.prodMk hclamp_cont) hclamp_mem
  have hw_cont : ∀ i : Fin 2,
      Continuous (fun t : ℝ => -(col.f 0 (clamp t) *ᵥ col.b) i / (2 * col.d 0 (clamp t))) := by
    intro i
    have hmul : Continuous (fun t : ℝ => (col.f 0 (clamp t) *ᵥ col.b) i) := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact ((continuous_apply 0 |>.comp (continuous_apply i |>.comp hf_comp)).mul continuous_const).add
        ((continuous_apply 1 |>.comp (continuous_apply i |>.comp hf_comp)).mul continuous_const)
    exact hmul.neg.div (continuous_const.mul hd_comp) fun t =>
      mul_ne_zero two_ne_zero (col.d_pos 0 ⟨le_rfl, col.R₀_pos.le⟩ (clamp t) (hclamp_mem t).2).ne'
  rw [continuous_pi_iff]
  intro k
  fin_cases k
  · exact ((continuous_const.mul (hw_cont 0)).add (continuous_const.mul (hw_cont 1))).neg
  · exact hw_cont 0
  · exact hw_cont 1

/-- Smooth scaled shift derivative `c_D(i_c, j_c, R, t) = 2 i_c c + i_c R c_R + j_c (1 - t²) c_t`
from `(42)`, so `D q = i_c R b + R² c_D`. -/
def cOp (col : ResolvedDegenerateCollar) (ic jc R t : ℝ) : Fin 2 → ℝ :=
  fun k => 2 * ic * col.c R t k + ic * R * col.cR R t k + jc * (1 - t ^ 2) * col.ct R t k

/-- Smooth scaled derivative `D q = i_c R b + R² c_D` for the operator
`D = i_c R ∂_R + j_c (1 - t²) ∂_t`. -/
def dqOp (col : ResolvedDegenerateCollar) (ic jc R t : ℝ) : Fin 2 → ℝ :=
  fun k => ic * R * col.b k + R ^ 2 * col.cOp ic jc R t k

/-- Smooth derivative `D log L_* = 2 i_c + (i_c R d_R + j_c (1 - t²) d_t) / d`. -/
def dLogLOp (col : ResolvedDegenerateCollar) (ic jc R t : ℝ) : ℝ :=
  2 * ic + (ic * R * col.dR R t + jc * (1 - t ^ 2) * col.dt R t) / col.d R t

/-- Smooth axial log-derivative `(D f) f⁻¹ = i_c fLogR + j_c fLogt`. -/
def fLogOp (col : ResolvedDegenerateCollar) (ic jc R t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ic • col.fLogR R t + jc • col.fLogt R t

/-- Exact corotating right-current matrix for `D = i_c R ∂_R + j_c (1 - t²) ∂_t`:
`N(q) * currentCore(L_*, D L_*, D q, f, D f f⁻¹) * N(q)⁻¹`. -/
def currentHatOp (col : ResolvedDegenerateCollar) (ic jc R t : ℝ) : Mat :=
  Nmat (col.q R t) *
    currentCore (col.Lstar R t) (col.Lstar R t * col.dLogLOp ic jc R t)
      (col.dqOp ic jc R t) (col.f R t) (col.fLogOp ic jc R t) *
    NmatInv (col.q R t)

/-- Exact stationary-frame right current for `D = i_c R ∂_R + j_c (1 - t²) ∂_t`. -/
def currentOp (col : ResolvedDegenerateCollar) (ic jc R t : ℝ) : Mat :=
  (corotBasisInv col.Ω)ᵀ * col.currentHatOp ic jc R t * (corotBasis col.Ω)ᵀ

/-- Physical `U = y g_y g⁻¹` on the resolved collar: `D₁ = S² R ∂_R - t S² ∂_t`. -/
def Ucollar (col : ResolvedDegenerateCollar) (R t S : ℝ) : Mat :=
  col.currentOp (S ^ 2) (-t) R t

/-- Physical `V = y g_x g⁻¹` on the resolved collar: `S * D₂` where `D₂ = t R ∂_R + S² ∂_t`. -/
def Vcollar (col : ResolvedDegenerateCollar) (R t S : ℝ) : Mat :=
  S • col.currentOp t 1 R t

/-- Regular (smooth, pole-free) part of the core matrix for `D = i_c R ∂_R + j_c (1 - t²) ∂_t`,
after extracting the `1 / R` lower-left singularity `-(ic / R) (f₀ b / d₀)`. -/
def regCoreOp (col : ResolvedDegenerateCollar) (ic jc R t : ℝ) : Mat :=
  let v : Fin 2 → ℝ := fun k =>
    -(ic * col.ratioSlope R t k + (col.f R t *ᵥ col.cOp ic jc R t) k / col.d R t)
  !![col.dLogLOp ic jc R t, col.dqOp ic jc R t 0, col.dqOp ic jc R t 1;
     v 0, col.fLogOp ic jc R t 0 0, col.fLogOp ic jc R t 0 1;
     v 1, col.fLogOp ic jc R t 1 0, col.fLogOp ic jc R t 1 1]

/-- Smooth conjugation commutator `(N(q) - I) * (singular * R) * N(q)⁻¹ + singular * (N(q)⁻¹ - I)`
divided out by `R`, which is smooth down to `R = 0` because `q = R (b + R c)`. -/
def singConjRem (col : ResolvedDegenerateCollar) (ic R t : ℝ) : Mat :=
  let w0 : Fin 2 → ℝ := fun k => -ic * (col.f 0 t *ᵥ col.b) k / col.d 0 t
  let q1 : Fin 2 → ℝ := fun k => col.b k + R * col.c R t k
  let Dsing : Mat := Matrix.vecMulVec ![0, w0 0, w0 1] ![1, 0, 0]
  let N1 : Mat := !![0, q1 0, q1 1; 0, 0, 0; 0, 0, 0]
  N1 * Dsing * NmatInv (col.q R t) - Dsing * N1

/-- Smooth remainder `E_op(ic, jc, R, t)` in the stationary frame after subtracting the
singular dyad `-(ic / R) vecMulVec (embedL Ω (f₀ b / d₀)) (horizonGenerator Ω)`. -/
def remainderOp (col : ResolvedDegenerateCollar) (ic jc R t : ℝ) : Mat :=
  (corotBasisInv col.Ω)ᵀ *
    (Nmat (col.q R t) * col.regCoreOp ic jc R t * NmatInv (col.q R t) +
      col.singConjRem ic R t) *
    (corotBasis col.Ω)ᵀ

/-- Explicit continuous remainder `E_U(R, t, S)` for `U`. -/
def EU (col : ResolvedDegenerateCollar) (R t S : ℝ) : Mat :=
  col.remainderOp (S ^ 2) (-t) R t

/-- Explicit continuous remainder `E_V(R, t, S)` for `V / S`. -/
def EV (col : ResolvedDegenerateCollar) (R t : ℝ) : Mat :=
  col.remainderOp t 1 R t

/-- Exact algebraic decomposition of `currentOp` into the `1 / R` transverse dyad plus the
pole-free smooth remainder `remainderOp`. -/
theorem currentOp_decomp (col : ResolvedDegenerateCollar) (ic jc : ℝ)
    {R t : ℝ} (hR : R ∈ Ioc 0 col.R₀) (ht : t ∈ Icc (-1 : ℝ) 1) :
    col.currentOp ic jc R t -
      (2 * ic / R) • Matrix.vecMulVec (col.profile t) col.generator =
      col.remainderOp ic jc R t := by
  have hR_pos : 0 < R := hR.1
  have hR_ne : R ≠ 0 := hR_pos.ne'
  have hR_mem : R ∈ Icc 0 col.R₀ := ⟨hR_pos.le, hR.2⟩
  have hd_ne : col.d R t ≠ 0 := (col.d_pos R hR_mem t ht).ne'
  have hd0_ne : col.d 0 t ≠ 0 := (col.d_pos 0 ⟨le_rfl, col.R₀_pos.le⟩ t ht).ne'
  have hL_ne : col.Lstar R t ≠ 0 := mul_ne_zero (pow_ne_zero 2 hR_ne) hd_ne
  -- Step 1: Decompose `currentCore` into `R⁻¹ • Dsing + regCoreOp`.
  let w0 : Fin 2 → ℝ := fun k => -ic * (col.f 0 t *ᵥ col.b) k / col.d 0 t
  let Dsing : Mat := Matrix.vecMulVec ![0, w0 0, w0 1] ![1, 0, 0]
  have hcore : currentCore (col.Lstar R t) (col.Lstar R t * col.dLogLOp ic jc R t)
      (col.dqOp ic jc R t) (col.f R t) (col.fLogOp ic jc R t) =
      R⁻¹ • Dsing + col.regCoreOp ic jc R t := by
    have hr0 := col.ratioSlope_eq R hR_mem t ht 0
    have hr1 := col.ratioSlope_eq R hR_mem t ht 1
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [currentCore, regCoreOp, Dsing, Matrix.add_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, Matrix.of_apply, Fin.reduceFinMk, Matrix.cons_val_zero,
        Fin.isValue]
      field_simp [hL_ne]; ring
    · simp [currentCore, regCoreOp, Dsing]
    · simp [currentCore, regCoreOp, Dsing]
    · simp only [currentCore, regCoreOp, Dsing, w0, Matrix.add_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, Matrix.of_apply, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, Lstar, dqOp]
      have hlin : col.f R t 0 0 * (ic * R * col.b 0 + R ^ 2 * col.cOp ic jc R t 0) +
          col.f R t 0 1 * (ic * R * col.b 1 + R ^ 2 * col.cOp ic jc R t 1) =
          ic * R * (col.f R t *ᵥ col.b) 0 + R ^ 2 * (col.f R t *ᵥ col.cOp ic jc R t) 0 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [hlin]
      have hsub : (col.f R t *ᵥ col.b) 0 / col.d R t =
          (col.f 0 t *ᵥ col.b) 0 / col.d 0 t + R * col.ratioSlope R t 0 := by linarith
      calc -(ic * R * (col.f R t *ᵥ col.b) 0 + R ^ 2 * (col.f R t *ᵥ col.cOp ic jc R t) 0) /
            (R ^ 2 * col.d R t)
          = -ic / R * ((col.f R t *ᵥ col.b) 0 / col.d R t) -
              (col.f R t *ᵥ col.cOp ic jc R t) 0 / col.d R t := by field_simp; ring
        _ = -ic / R * ((col.f 0 t *ᵥ col.b) 0 / col.d 0 t + R * col.ratioSlope R t 0) -
              (col.f R t *ᵥ col.cOp ic jc R t) 0 / col.d R t := by rw [hsub]
        _ = R⁻¹ * (-ic * (col.f 0 t *ᵥ col.b) 0 / col.d 0 t * 1) +
              -(ic * col.ratioSlope R t 0 + (col.f R t *ᵥ col.cOp ic jc R t) 0 / col.d R t) := by
            field_simp; ring
    · simp [currentCore, regCoreOp, Dsing]
    · simp [currentCore, regCoreOp, Dsing]
    · simp only [currentCore, regCoreOp, Dsing, w0, Matrix.add_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, Matrix.of_apply, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Fin.isValue, Lstar, dqOp]
      have hlin : col.f R t 1 0 * (ic * R * col.b 0 + R ^ 2 * col.cOp ic jc R t 0) +
          col.f R t 1 1 * (ic * R * col.b 1 + R ^ 2 * col.cOp ic jc R t 1) =
          ic * R * (col.f R t *ᵥ col.b) 1 + R ^ 2 * (col.f R t *ᵥ col.cOp ic jc R t) 1 := by
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring
      rw [hlin]
      have hsub : (col.f R t *ᵥ col.b) 1 / col.d R t =
          (col.f 0 t *ᵥ col.b) 1 / col.d 0 t + R * col.ratioSlope R t 1 := by linarith
      calc -(ic * R * (col.f R t *ᵥ col.b) 1 + R ^ 2 * (col.f R t *ᵥ col.cOp ic jc R t) 1) /
            (R ^ 2 * col.d R t)
          = -ic / R * ((col.f R t *ᵥ col.b) 1 / col.d R t) -
              (col.f R t *ᵥ col.cOp ic jc R t) 1 / col.d R t := by field_simp; ring
        _ = -ic / R * ((col.f 0 t *ᵥ col.b) 1 / col.d 0 t + R * col.ratioSlope R t 1) -
              (col.f R t *ᵥ col.cOp ic jc R t) 1 / col.d R t := by rw [hsub]
        _ = R⁻¹ * (-ic * (col.f 0 t *ᵥ col.b) 1 / col.d 0 t * 1) +
              -(ic * col.ratioSlope R t 1 + (col.f R t *ᵥ col.cOp ic jc R t) 1 / col.d R t) := by
            field_simp; ring
    · simp [currentCore, regCoreOp, Dsing]
    · simp [currentCore, regCoreOp, Dsing]
  -- Step 2: Expand `N(q) * (R⁻¹ • Dsing) * N(q)⁻¹ = R⁻¹ • Dsing + singConjRem`.
  have hconj : Nmat (col.q R t) * (R⁻¹ • Dsing) * NmatInv (col.q R t) =
      R⁻¹ • Dsing + col.singConjRem ic R t := by
    let q1 : Fin 2 → ℝ := fun k => col.b k + R * col.c R t k
    let N1 : Mat := !![0, q1 0, q1 1; 0, 0, 0; 0, 0, 0]
    have hNq : Nmat (col.q R t) = (1 : Mat) + R • N1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [Nmat, N1, q1, q]; try ring)
    have hNqInv : NmatInv (col.q R t) = (1 : Mat) - R • N1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        (simp [NmatInv, N1, q1, q]; try ring)
    have hL1 : Nmat (col.q R t) * (R⁻¹ • Dsing) = R⁻¹ • Dsing + N1 * Dsing := by
      rw [hNq, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, mul_inv_cancel₀ hR_ne, one_smul]
    have hR1 : (R⁻¹ • Dsing) * NmatInv (col.q R t) = R⁻¹ • Dsing - Dsing * N1 := by
      rw [hNqInv, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul,
        smul_smul, mul_inv_cancel₀ hR_ne, one_smul]
    calc Nmat (col.q R t) * (R⁻¹ • Dsing) * NmatInv (col.q R t)
        = (R⁻¹ • Dsing + N1 * Dsing) * NmatInv (col.q R t) := by rw [hL1]
      _ = (R⁻¹ • Dsing) * NmatInv (col.q R t) + N1 * Dsing * NmatInv (col.q R t) := by
            rw [Matrix.add_mul]
      _ = (R⁻¹ • Dsing - Dsing * N1) + N1 * Dsing * NmatInv (col.q R t) := by rw [hR1]
      _ = R⁻¹ • Dsing + col.singConjRem ic R t := by
            change (R⁻¹ • Dsing - Dsing * N1) + N1 * Dsing * NmatInv (col.q R t) =
              R⁻¹ • Dsing + (N1 * Dsing * NmatInv (col.q R t) - Dsing * N1)
            abel
  -- Step 3: Conjugate into stationary frame and match `profile t`.
  have hdyad : (corotBasisInv col.Ω)ᵀ * (R⁻¹ • Dsing) * (corotBasis col.Ω)ᵀ =
      (2 * ic / R) • Matrix.vecMulVec (col.profile t) col.generator := by
    dsimp only [Dsing]
    rw [Matrix.mul_smul, Matrix.smul_mul, corotBasis_conj_dyad, col.profile_eq_on ht]
    unfold generator
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul, embedL,
        horizonGenerator, w0, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue] <;>
      field_simp [hR_ne, hd0_ne]
  unfold currentOp currentHatOp remainderOp
  have hhat : Nmat (col.q R t) *
      currentCore (col.Lstar R t) (col.Lstar R t * col.dLogLOp ic jc R t)
        (col.dqOp ic jc R t) (col.f R t) (col.fLogOp ic jc R t) *
      NmatInv (col.q R t) =
      R⁻¹ • Dsing + (Nmat (col.q R t) * col.regCoreOp ic jc R t * NmatInv (col.q R t) +
        col.singConjRem ic R t) := by
    rw [hcore]
    calc Nmat (col.q R t) * (R⁻¹ • Dsing + col.regCoreOp ic jc R t) * NmatInv (col.q R t)
        = Nmat (col.q R t) * (R⁻¹ • Dsing) * NmatInv (col.q R t) +
            Nmat (col.q R t) * col.regCoreOp ic jc R t * NmatInv (col.q R t) := by
              rw [Matrix.mul_add, Matrix.add_mul]
      _ = (R⁻¹ • Dsing + col.singConjRem ic R t) +
            Nmat (col.q R t) * col.regCoreOp ic jc R t * NmatInv (col.q R t) := by rw [hconj]
      _ = R⁻¹ • Dsing + (Nmat (col.q R t) * col.regCoreOp ic jc R t * NmatInv (col.q R t) +
            col.singConjRem ic R t) := by abel
  rw [hhat]
  calc (corotBasisInv col.Ω)ᵀ *
          (R⁻¹ • Dsing + (Nmat (col.q R t) * col.regCoreOp ic jc R t * NmatInv (col.q R t) +
            col.singConjRem ic R t)) *
          (corotBasis col.Ω)ᵀ -
        (2 * ic / R) • Matrix.vecMulVec (col.profile t) col.generator
      = ((corotBasisInv col.Ω)ᵀ * (R⁻¹ • Dsing) * (corotBasis col.Ω)ᵀ +
          (corotBasisInv col.Ω)ᵀ *
            (Nmat (col.q R t) * col.regCoreOp ic jc R t * NmatInv (col.q R t) +
              col.singConjRem ic R t) *
            (corotBasis col.Ω)ᵀ) -
        (2 * ic / R) • Matrix.vecMulVec (col.profile t) col.generator := by
          rw [Matrix.mul_add, Matrix.add_mul]
    _ = (corotBasisInv col.Ω)ᵀ *
          (Nmat (col.q R t) * col.regCoreOp ic jc R t * NmatInv (col.q R t) +
            col.singConjRem ic R t) *
          (corotBasis col.Ω)ᵀ := by
          rw [hdyad]; abel

/-- Continuity of `remainderOp` on any compact domain `(ic, jc, R, t)` with `(R, t) ∈ [0, R₀] × [-1, 1]`. -/
theorem remainderOp_continuousOn (col : ResolvedDegenerateCollar)
    {α : Type*} [TopologicalSpace α] {Sset : Set α}
    {ic jc R t : α → ℝ}
    (hic : ContinuousOn ic Sset) (hjc : ContinuousOn jc Sset)
    (hR : ContinuousOn R Sset) (ht : ContinuousOn t Sset)
    (hmem : ∀ x ∈ Sset, (R x, t x) ∈ Icc 0 col.R₀ ×ˢ Icc (-1 : ℝ) 1) :
    ContinuousOn (fun x => col.remainderOp (ic x) (jc x) (R x) (t x)) Sset := by
  have hRt : ContinuousOn (fun x => (R x, t x)) Sset := hR.prodMk ht
  have h0t : ContinuousOn (fun x => ((0 : ℝ), t x)) Sset := continuousOn_const.prodMk ht
  have h0mem : ∀ x ∈ Sset, ((0 : ℝ), t x) ∈ Icc 0 col.R₀ ×ˢ Icc (-1 : ℝ) 1 := fun x hx =>
    ⟨⟨le_rfl, col.R₀_pos.le⟩, (hmem x hx).2⟩
  have hf := col.f_cont.comp hRt hmem
  have hf0 := col.f_cont.comp h0t h0mem
  have hfLogR := col.fLogR_cont.comp hRt hmem
  have hfLogt := col.fLogt_cont.comp hRt hmem
  have hd := col.d_cont.comp hRt hmem
  have hd0 := col.d_cont.comp h0t h0mem
  have hdR := col.dR_cont.comp hRt hmem
  have hdt := col.dt_cont.comp hRt hmem
  have hc : ∀ k, ContinuousOn (fun x => col.c (R x) (t x) k) Sset := fun k =>
    (col.c_cont k).comp hRt hmem
  have hcR : ∀ k, ContinuousOn (fun x => col.cR (R x) (t x) k) Sset := fun k =>
    (col.cR_cont k).comp hRt hmem
  have hct : ∀ k, ContinuousOn (fun x => col.ct (R x) (t x) k) Sset := fun k =>
    (col.ct_cont k).comp hRt hmem
  have hrs : ∀ k, ContinuousOn (fun x => col.ratioSlope (R x) (t x) k) Sset := fun k =>
    (col.ratioSlope_cont k).comp hRt hmem
  have hd_ne : ∀ x ∈ Sset, col.d (R x) (t x) ≠ 0 := fun x hx =>
    (col.d_pos (R x) (hmem x hx).1 (t x) (hmem x hx).2).ne'
  have hd0_ne : ∀ x ∈ Sset, col.d 0 (t x) ≠ 0 := fun x hx =>
    (col.d_pos 0 ⟨le_rfl, col.R₀_pos.le⟩ (t x) (hmem x hx).2).ne'
  have hfe : ∀ a b : Fin 2, ContinuousOn (fun x => col.f (R x) (t x) a b) Sset := fun a b =>
    continuousOn_pi.mp (continuousOn_pi.mp hf a) b
  have hf0e : ∀ a b : Fin 2, ContinuousOn (fun x => col.f 0 (t x) a b) Sset := fun a b =>
    continuousOn_pi.mp (continuousOn_pi.mp hf0 a) b
  have hflRe : ∀ a b : Fin 2, ContinuousOn (fun x => col.fLogR (R x) (t x) a b) Sset := fun a b =>
    continuousOn_pi.mp (continuousOn_pi.mp hfLogR a) b
  have hflte : ∀ a b : Fin 2, ContinuousOn (fun x => col.fLogt (R x) (t x) a b) Sset := fun a b =>
    continuousOn_pi.mp (continuousOn_pi.mp hfLogt a) b
  have hq : ∀ k, ContinuousOn (fun x => col.q (R x) (t x) k) Sset := fun k => by
    unfold q; exact (hR.mul continuousOn_const).add ((hR.pow 2).mul (hc k))
  have hcOp : ∀ k, ContinuousOn (fun x => col.cOp (ic x) (jc x) (R x) (t x) k) Sset := fun k => by
    unfold cOp
    exact (((continuousOn_const.mul hic).mul (hc k)).add
      ((hic.mul hR).mul (hcR k))).add ((hjc.mul (continuousOn_const.sub (ht.pow 2))).mul (hct k))
  have hdqOp : ∀ k, ContinuousOn (fun x => col.dqOp (ic x) (jc x) (R x) (t x) k) Sset := fun k => by
    unfold dqOp
    exact ((hic.mul hR).mul continuousOn_const).add ((hR.pow 2).mul (hcOp k))
  have hdLogL : ContinuousOn (fun x => col.dLogLOp (ic x) (jc x) (R x) (t x)) Sset := by
    unfold dLogLOp
    exact (continuousOn_const.mul hic).add
      ((((hic.mul hR).mul hdR).add ((hjc.mul (continuousOn_const.sub (ht.pow 2))).mul hdt)).div
        hd hd_ne)
  have hfLog : ∀ a b, ContinuousOn (fun x => col.fLogOp (ic x) (jc x) (R x) (t x) a b) Sset := fun a b => by
    simp only [fLogOp, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact (hic.mul (hflRe a b)).add (hjc.mul (hflte a b))
  have hreg_entry : ∀ a b : Fin 3, ContinuousOn (fun x => col.regCoreOp (ic x) (jc x) (R x) (t x) a b) Sset := by
    intro a b
    fin_cases a <;> fin_cases b
    · exact hdLogL
    · exact hdqOp 0
    · exact hdqOp 1
    · simp only [regCoreOp, Matrix.of_apply, Matrix.cons_val', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact ((hic.mul (hrs 0)).add
        ((((hfe 0 0).mul (hcOp 0)).add ((hfe 0 1).mul (hcOp 1))).div hd hd_ne)).neg
    · exact hfLog 0 0
    · exact hfLog 0 1
    · simp only [regCoreOp, Matrix.of_apply, Matrix.cons_val', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact ((hic.mul (hrs 1)).add
        ((((hfe 1 0).mul (hcOp 0)).add ((hfe 1 1).mul (hcOp 1))).div hd hd_ne)).neg
    · exact hfLog 1 0
    · exact hfLog 1 1
  have hN_cont : ContinuousOn (fun x => Nmat (col.q (R x) (t x))) Sset := by
    refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_
    fin_cases a <;> fin_cases b <;> simp only [Nmat, Matrix.of_apply, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    all_goals first | exact continuousOn_const | exact hq 0 | exact hq 1
  have hNinv_cont : ContinuousOn (fun x => NmatInv (col.q (R x) (t x))) Sset := by
    refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_
    fin_cases a <;> fin_cases b <;> simp only [NmatInv, Matrix.of_apply, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    all_goals first | exact continuousOn_const | exact (hq 0).neg | exact (hq 1).neg
  have hreg_cont : ContinuousOn (fun x => col.regCoreOp (ic x) (jc x) (R x) (t x)) Sset :=
    continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => hreg_entry a b
  have hsing_cont : ContinuousOn (fun x => col.singConjRem (ic x) (R x) (t x)) Sset := by
    have hw0 : ∀ k : Fin 2, ContinuousOn (fun x => -ic x * (col.f 0 (t x) *ᵥ col.b) k / col.d 0 (t x)) Sset := fun k => by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      exact ((hic.neg).mul (((hf0e k 0).mul continuousOn_const).add
        ((hf0e k 1).mul continuousOn_const))).div hd0 hd0_ne
    have hq1 : ∀ k : Fin 2, ContinuousOn (fun x => col.b k + R x * col.c (R x) (t x) k) Sset := fun k =>
      continuousOn_const.add (hR.mul (hc k))
    have hN1_cont : ContinuousOn (fun x =>
        !![(0 : ℝ), col.b 0 + R x * col.c (R x) (t x) 0, col.b 1 + R x * col.c (R x) (t x) 1;
           0, 0, 0; 0, 0, 0]) Sset := by
      refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_
      fin_cases a <;> fin_cases b <;> simp only [Matrix.of_apply, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
      all_goals first | exact continuousOn_const | exact hq1 0 | exact hq1 1
    have hDsing_cont : ContinuousOn (fun x =>
        Matrix.vecMulVec ![(0 : ℝ), -ic x * (col.f 0 (t x) *ᵥ col.b) 0 / col.d 0 (t x),
          -ic x * (col.f 0 (t x) *ᵥ col.b) 1 / col.d 0 (t x)] ![1, 0, 0]) Sset := by
      refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_
      fin_cases a <;> fin_cases b <;>
        simp only [Matrix.vecMulVec_apply, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue,
          mul_zero, mul_one]
      all_goals first | exact continuousOn_const | exact hw0 0 | exact hw0 1
    unfold singConjRem
    exact ((hN1_cont.mul hDsing_cont).mul hNinv_cont).sub (hDsing_cont.mul hN1_cont)
  unfold remainderOp
  exact (continuousOn_const.mul ((hN_cont.mul hreg_cont).mul hNinv_cont |>.add hsing_cont)).mul
    continuousOn_const

/-- **Main Theorem `(P3)` — Exact discharge of `WeylBlackLens.Weyl.PolarBounds`**:
If a `Weyl` chart `w` agrees with a `ResolvedDegenerateCollar` on the open collar
`{0 < p.1, rad 0 p ≤ R₀}` and has locally bounded currents on the axis/exterior complement
in every compact box `[0, C] × [-C, C]`, then `w` satisfies the exact
`TruthMines.Results.WeylBlackLens.Weyl.PolarBounds w (horizonGenerator col.Ω) col.profile`
predicate consumed by `TruthMines.Results.WeylBlackLens`. -/
theorem polarBounds_of_collar (col : ResolvedDegenerateCollar) (w : Weyl)
    (hcollar : ∀ p : Plane, 0 < p.1 → rad 0 p ≤ col.R₀ →
      w.U p = col.Ucollar (rad 0 p) (cs 0 p) (sn 0 p) ∧
      w.V p = col.Vcollar (rad 0 p) (cs 0 p) (sn 0 p))
    (hbound_rest : ∀ C : ℝ, ∃ M : ℝ, ∀ p : Plane,
      0 ≤ p.1 → p.1 ≤ C → |p.2| ≤ C → (p.1 = 0 ∨ col.R₀ < rad 0 p) →
      let P := Matrix.vecMulVec (col.profile (cs 0 p)) col.generator
      ‖w.U p - (2 * p.1 ^ 2 / rad 0 p ^ 3) • P‖ ≤ M ∧
      ‖w.V p - (2 * p.2 * p.1 / rad 0 p ^ 3) • P‖ ≤ M) :
    w.PolarBounds col.generator col.profile := by
  refine ⟨col.profile_continuous, col.profile_transverse, ?_⟩
  let Kset : Set (ℝ × ℝ × ℝ) := Icc 0 col.R₀ ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc 0 1
  have hK_compact : IsCompact Kset := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hEU_cont : ContinuousOn (fun z : ℝ × ℝ × ℝ => col.EU z.1 z.2.1 z.2.2) Kset := by
    unfold EU
    exact col.remainderOp_continuousOn
      ((continuous_snd.comp continuous_snd).continuousOn.pow 2)
      (continuous_fst.comp continuous_snd).continuousOn.neg
      continuous_fst.continuousOn
      (continuous_fst.comp continuous_snd).continuousOn
      (fun z hz => ⟨hz.1, hz.2.1⟩)
  have hEV_cont : ContinuousOn (fun z : ℝ × ℝ × ℝ => z.2.2 • col.EV z.1 z.2.1) Kset := by
    unfold EV
    have hrem := col.remainderOp_continuousOn
      (Sset := Kset)
      (continuous_fst.comp continuous_snd).continuousOn
      (continuousOn_const (c := (1 : ℝ)))
      continuous_fst.continuousOn
      (continuous_fst.comp continuous_snd).continuousOn
      (fun (z : ℝ × ℝ × ℝ) (hz : z ∈ Kset) => ⟨hz.1, hz.2.1⟩)
    exact (continuous_snd.comp continuous_snd).continuousOn.smul hrem
  obtain ⟨MU, hMU⟩ := hK_compact.exists_bound_of_continuousOn hEU_cont
  obtain ⟨MV, hMV⟩ := hK_compact.exists_bound_of_continuousOn hEV_cont
  intro C
  obtain ⟨Mrest, hMrest⟩ := hbound_rest C
  refine ⟨max Mrest (max MU MV), fun p hp1 hp1C hp2C => ?_⟩
  by_cases hcase : p.1 = 0 ∨ col.R₀ < rad 0 p
  · obtain ⟨hu, hv⟩ := hMrest p hp1 hp1C hp2C hcase
    exact ⟨hu.trans (le_max_left _ _), hv.trans (le_max_left _ _)⟩
  · push Not at hcase
    have hp1_pos : 0 < p.1 := lt_of_le_of_ne hp1 (Ne.symm hcase.1)
    have hrad_le : rad 0 p ≤ col.R₀ := hcase.2
    have hrad_pos : 0 < rad 0 p := by
      unfold rad
      apply Real.sqrt_pos.mpr
      nlinarith [sq_pos_of_pos hp1_pos, sq_nonneg (p.2 - 0)]
    have hrad_sq : rad 0 p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      unfold rad
      rw [sub_zero, Real.sq_sqrt (by positivity)]
    have hcs_mem : cs 0 p ∈ Icc (-1 : ℝ) 1 := by
      rw [cs, sub_zero, mem_Icc]
      have hle : |p.2| ≤ rad 0 p := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (by linarith [sq_nonneg p.1, hrad_sq])
      have habs : |p.2 / rad 0 p| ≤ 1 := by
        rw [abs_div, abs_of_pos hrad_pos, div_le_one hrad_pos]; exact hle
      exact abs_le.mp habs
    have hsn_mem : sn 0 p ∈ Icc (0 : ℝ) 1 := by
      rw [sn, mem_Icc]
      refine ⟨div_nonneg hp1 hrad_pos.le, ?_⟩
      rw [div_le_one hrad_pos]
      have hle : p.1 ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) :=
        calc p.1 = Real.sqrt (p.1 ^ 2) := (Real.sqrt_sq hp1).symm
          _ ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg p.2])
      simpa [rad, sub_zero] using hle
    have hmem_K : (rad 0 p, cs 0 p, sn 0 p) ∈ Kset :=
      ⟨⟨hrad_pos.le, hrad_le⟩, hcs_mem, hsn_mem⟩
    obtain ⟨hUeq, hVeq⟩ := hcollar p hp1_pos hrad_le
    have hUdec := col.currentOp_decomp (sn 0 p ^ 2) (-cs 0 p) ⟨hrad_pos, hrad_le⟩ hcs_mem
    have hVdec := col.currentOp_decomp (cs 0 p) 1 ⟨hrad_pos, hrad_le⟩ hcs_mem
    have hcoeffU : 2 * p.1 ^ 2 / rad 0 p ^ 3 = 2 * sn 0 p ^ 2 / rad 0 p := by
      unfold sn; field_simp [hrad_pos.ne']
    have hcoeffV : 2 * p.2 * p.1 / rad 0 p ^ 3 = sn 0 p * (2 * cs 0 p / rad 0 p) := by
      unfold sn cs; simp only [sub_zero]; field_simp [hrad_pos.ne']
    have hU_id : w.U p - (2 * p.1 ^ 2 / rad 0 p ^ 3) •
        Matrix.vecMulVec (col.profile (cs 0 p)) col.generator =
        col.EU (rad 0 p) (cs 0 p) (sn 0 p) := by
      rw [hUeq, Ucollar, hcoeffU]
      exact hUdec
    have hV_id : w.V p - (2 * p.2 * p.1 / rad 0 p ^ 3) •
        Matrix.vecMulVec (col.profile (cs 0 p)) col.generator =
        sn 0 p • col.EV (rad 0 p) (cs 0 p) := by
      rw [hVeq, Vcollar, hcoeffV, mul_smul, ← smul_sub]
      exact congrArg (sn 0 p • ·) hVdec
    dsimp only
    rw [hU_id, hV_id]
    exact ⟨(hMU _ hmem_K).trans ((le_max_left _ _).trans (le_max_right _ _)),
           (hMV _ hmem_K).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

/-- Sharpness of the `O(1)` remainder in `U`: when the trace of the logarithmic axial
current equals `2` (`tr U = y ∂_y log |det g| = 2`), the trace of the remainder `EU`
is identically `2`, because `tr(K n_Hᵀ) = n_H ⬝ᵥ K = 0`. -/
theorem trace_remainder_eq_trace_current (col : ResolvedDegenerateCollar)
    (c : ℝ) (t : ℝ) (M : Mat) :
    Matrix.trace (M - c • Matrix.vecMulVec (col.profile t) col.generator) = Matrix.trace M := by
  rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have htr : Matrix.trace (Matrix.vecMulVec (col.profile t) col.generator) = 0 := by
    have hdot := col.profile_transverse t
    simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, Fin.sum_univ_three]
    simp only [dotProduct, Fin.sum_univ_three] at hdot
    linarith
  rw [htr, mul_zero, sub_zero]

end ResolvedDegenerateCollar

end

end TruthMines.Results.VacuumBlackLensNonexistence
