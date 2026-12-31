module

public import TruthMines.Results.VacuumBlackLensNonexistence.WeylConjugate
public import TruthMines.Results.WeylBlackLens.Statement.Exterior
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Sqrt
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
3. **Two-chart axis inverse pole cancellation (`TwoChartAxialBlock`)**:
   For any endpoint-adapted `2 × 2` axial block `f = !![S2 * A, S2 * B; S2 * B, C]` with
   `Δ = A C - S2 B² ≠ 0`, both `(∂_R f) f⁻¹` and `(S2 ∂_t f) f⁻¹` have explicit smooth formulas
   with denominator `Δ` (no `1 / S2` polar singularity). A single global adapted basis with
   `S2 = 1 - t²` applies only when the same axial Killing vector vanishes at both horizon poles
   (black rings, `index = 0`). For general horizons with `index(v_L, v_R) ≥ 1` (spheres `S³` and
   black lenses `L(p, q)`), `TwoChartAxialBlock` applies `adaptedLogR`/`adaptedLogT` on `[-1, 0]`
   in a `v_L`-adapted basis (`S2 = 1 + t, dS2 = 1`) and on `[0, 1]` in a `v_R`-adapted basis
   (`S2 = 1 - t, dS2 = -1`), gluing continuously across `t = 0` via invertibility of `f(R, 0)`.
4. **Resolved degenerate collar, chain-rule current agreement, and `Weyl.PolarBounds` (`(P3)`)**:
   From the resolved normal form `q = R b + R² c(R, t)` with constant `b`, `L = R² d(R, t)`,
   and `C¹` functions `(f, d, c)` with actual derivative compatibility (`d_hasDeriv_R/t`,
   `c_hasDeriv_R/t`, `f_hasDeriv_R/t`, `fLogR_mul`, `fLogt_mul`), we:
   - derive `w.U = col.Ucollar` and `w.V = col.Vcollar` on `{0 < p.1, rad 0 p < R₀}` directly from
     `w.g = col.gram ∘ (rad 0, cs 0)` and `Weyl.Chart` (`collar_currents_eq_of_chart`),
   - pass the collar bound onto the near-puncture axis segments `p.1 = 0, 0 < |p.2| ≤ R₀` and
     the collar circle `rad 0 p = R₀` via `Weyl.Chart` continuity (handling `(0, 0)` directly), and
   - discharge `TruthMines.Results.WeylBlackLens.Weyl.PolarBounds w (horizonGenerator Ω) col.profile`
     needing `hbound_rest` only on the exterior `col.R₀ < rad 0 p` (`polarBounds_of_collar_chart`).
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

/-! ## Axis inverse pole cancellation and two-chart gluing (`§7.3`) -/

/-- Explicit smooth logarithmic radial derivative `(∂_R f_adapt) * f_adapt⁻¹` for an
endpoint-adapted `2 × 2` axial block `f_adapt = !![S2 * A, S2 * B; S2 * B, C]` with
`Δ = A C - S2 B² ≠ 0`, where `S2` is a local vanishing factor (e.g., `1 + t` near the left pole
`t = -1`, `1 - t` near the right pole `t = 1`, or `1 - t²` globally when the same axial Killing
vector vanishes at both poles). Notice that `S2` does not appear in the denominator. -/
def adaptedLogR (S2 A B C Ar Br Cr : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let Δ := A * C - S2 * B ^ 2
  !![(Ar * C - S2 * Br * B) / Δ, S2 * (Br * A - Ar * B) / Δ;
     (Br * C - Cr * B) / Δ, (Cr * A - S2 * Br * B) / Δ]

/-- Explicit smooth weighted angular logarithmic derivative `(S2 * ∂_t f_adapt) * f_adapt⁻¹`
for `f_adapt = !![S2 * A, S2 * B; S2 * B, C]` where `dS2 = ∂_t S2` (`1` for `S2 = 1 + t`, `-1` for
`S2 = 1 - t`, or `-2 t` for `S2 = 1 - t²`). Again `S2` cancels completely from the denominator
`Δ = A C - S2 B²`. -/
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

/-- Pasting lemma for `ContinuousOn` across two closed sets. -/
lemma continuousOn_union_of_isClosed {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {f : α → β} {s t : Set α}
    (hs : IsClosed s) (ht : IsClosed t)
    (hfs : ContinuousOn f s) (hft : ContinuousOn f t) :
    ContinuousOn f (s ∪ t) := by
  intro x hx
  by_cases hxs : x ∈ s
  · by_cases hxt : x ∈ t
    · exact (hfs x hxs).union (hft x hxt)
    · have hmem : tᶜ ∈ 𝓝 x := ht.isOpen_compl.mem_nhds hxt
      have heq : s ∪ t =ᶠ[𝓝 x] s := by
        filter_upwards [hmem] with y hy
        exact eq_iff_iff.mpr ⟨fun h => h.resolve_right hy, Or.inl⟩
      exact (hfs x hxs).congr_set heq.symm
  · have hxt : x ∈ t := hx.resolve_left hxs
    have hmem : sᶜ ∈ 𝓝 x := hs.isOpen_compl.mem_nhds hxs
    have heq : s ∪ t =ᶠ[𝓝 x] t := by
      filter_upwards [hmem] with y hy
      exact eq_iff_iff.mpr ⟨fun h => h.resolve_left hy, Or.inr⟩
    exact (hft x hxt).congr_set heq.symm

/-- Two-chart endpoint-adapted `2 × 2` axial block on `[0, R₀] × [-1, 1]` supporting arbitrary
horizon topologies (`index(v_L, v_R) ≥ 0`, including spheres `S³` and black lenses `L(p, q)`):
- on `[-1, 0]`, `f` is expressed in a `v_L`-adapted basis `PL` with vanishing factor `S2 = 1 + t`;
- on `[0, 1]`, `f` is expressed in a `v_R`-adapted basis `PR` with vanishing factor `S2 = 1 - t`.
Both charts overlap smoothly at `t = 0`, where `det f(R, 0) ≠ 0`, gluing `(R ∂_R f) f⁻¹` and
`((1 - t²) ∂_t f) f⁻¹` continuously across the entire collar `[0, R₀] × [-1, 1]`. -/
structure TwoChartAxialBlock where
  R₀ : ℝ
  R₀_pos : 0 < R₀
  f : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ
  fR : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ
  ft : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ
  PL : Matrix (Fin 2) (Fin 2) ℝ
  PLinv : Matrix (Fin 2) (Fin 2) ℝ
  PL_mul : PL * PLinv = 1
  PR : Matrix (Fin 2) (Fin 2) ℝ
  PRinv : Matrix (Fin 2) (Fin 2) ℝ
  PR_mul : PR * PRinv = 1
  AL : ℝ → ℝ → ℝ
  BL : ℝ → ℝ → ℝ
  CL : ℝ → ℝ → ℝ
  ALr : ℝ → ℝ → ℝ
  BLr : ℝ → ℝ → ℝ
  CLr : ℝ → ℝ → ℝ
  ALt : ℝ → ℝ → ℝ
  BLt : ℝ → ℝ → ℝ
  CLt : ℝ → ℝ → ℝ
  AR : ℝ → ℝ → ℝ
  BR : ℝ → ℝ → ℝ
  CR : ℝ → ℝ → ℝ
  ARr : ℝ → ℝ → ℝ
  BRr : ℝ → ℝ → ℝ
  CRr : ℝ → ℝ → ℝ
  ARt : ℝ → ℝ → ℝ
  BRt : ℝ → ℝ → ℝ
  CRt : ℝ → ℝ → ℝ
  AL_cont : ContinuousOn (fun p : ℝ × ℝ => AL p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 0)
  BL_cont : ContinuousOn (fun p : ℝ × ℝ => BL p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 0)
  CL_cont : ContinuousOn (fun p : ℝ × ℝ => CL p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 0)
  ALr_cont : ContinuousOn (fun p : ℝ × ℝ => ALr p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 0)
  BLr_cont : ContinuousOn (fun p : ℝ × ℝ => BLr p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 0)
  CLr_cont : ContinuousOn (fun p : ℝ × ℝ => CLr p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 0)
  ALt_cont : ContinuousOn (fun p : ℝ × ℝ => ALt p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 0)
  BLt_cont : ContinuousOn (fun p : ℝ × ℝ => BLt p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 0)
  CLt_cont : ContinuousOn (fun p : ℝ × ℝ => CLt p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 0)
  AR_cont : ContinuousOn (fun p : ℝ × ℝ => AR p.1 p.2) (Icc 0 R₀ ×ˢ Icc (0 : ℝ) 1)
  BR_cont : ContinuousOn (fun p : ℝ × ℝ => BR p.1 p.2) (Icc 0 R₀ ×ˢ Icc (0 : ℝ) 1)
  CR_cont : ContinuousOn (fun p : ℝ × ℝ => CR p.1 p.2) (Icc 0 R₀ ×ˢ Icc (0 : ℝ) 1)
  ARr_cont : ContinuousOn (fun p : ℝ × ℝ => ARr p.1 p.2) (Icc 0 R₀ ×ˢ Icc (0 : ℝ) 1)
  BRr_cont : ContinuousOn (fun p : ℝ × ℝ => BRr p.1 p.2) (Icc 0 R₀ ×ˢ Icc (0 : ℝ) 1)
  CRr_cont : ContinuousOn (fun p : ℝ × ℝ => CRr p.1 p.2) (Icc 0 R₀ ×ˢ Icc (0 : ℝ) 1)
  ARt_cont : ContinuousOn (fun p : ℝ × ℝ => ARt p.1 p.2) (Icc 0 R₀ ×ˢ Icc (0 : ℝ) 1)
  BRt_cont : ContinuousOn (fun p : ℝ × ℝ => BRt p.1 p.2) (Icc 0 R₀ ×ˢ Icc (0 : ℝ) 1)
  CRt_cont : ContinuousOn (fun p : ℝ × ℝ => CRt p.1 p.2) (Icc 0 R₀ ×ˢ Icc (0 : ℝ) 1)
  ΔL_ne : ∀ R ∈ Icc 0 R₀, ∀ t ∈ Icc (-1 : ℝ) 0, AL R t * CL R t - (1 + t) * BL R t ^ 2 ≠ 0
  ΔR_ne : ∀ R ∈ Icc 0 R₀, ∀ t ∈ Icc (0 : ℝ) 1, AR R t * CR R t - (1 - t) * BR R t ^ 2 ≠ 0
  f_eq_left : ∀ R ∈ Icc 0 R₀, ∀ t ∈ Icc (-1 : ℝ) 0,
    f R t = PLᵀ * !![(1 + t) * AL R t, (1 + t) * BL R t; (1 + t) * BL R t, CL R t] * PL
  fR_eq_left : ∀ R ∈ Icc 0 R₀, ∀ t ∈ Icc (-1 : ℝ) 0,
    fR R t = PLᵀ * !![(1 + t) * ALr R t, (1 + t) * BLr R t; (1 + t) * BLr R t, CLr R t] * PL
  ft_eq_left : ∀ R ∈ Icc 0 R₀, ∀ t ∈ Icc (-1 : ℝ) 0,
    ft R t = PLᵀ * !![(1 + t) * ALt R t + 1 * AL R t, (1 + t) * BLt R t + 1 * BL R t;
                      (1 + t) * BLt R t + 1 * BL R t, CLt R t] * PL
  f_eq_right : ∀ R ∈ Icc 0 R₀, ∀ t ∈ Icc (0 : ℝ) 1,
    f R t = PRᵀ * !![(1 - t) * AR R t, (1 - t) * BR R t; (1 - t) * BR R t, CR R t] * PR
  fR_eq_right : ∀ R ∈ Icc 0 R₀, ∀ t ∈ Icc (0 : ℝ) 1,
    fR R t = PRᵀ * !![(1 - t) * ARr R t, (1 - t) * BRr R t; (1 - t) * BRr R t, CRr R t] * PR
  ft_eq_right : ∀ R ∈ Icc 0 R₀, ∀ t ∈ Icc (0 : ℝ) 1,
    ft R t = PRᵀ * !![(1 - t) * ARt R t + (-1) * AR R t, (1 - t) * BRt R t + (-1) * BR R t;
                      (1 - t) * BRt R t + (-1) * BR R t, CRt R t] * PR

namespace TwoChartAxialBlock

/-- Left-chart smooth radial log-derivative `R (∂_R f) f⁻¹` on `[0, R₀] × [-1, 0]`. -/
def fLogRLeft (B : TwoChartAxialBlock) (R t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  R • (B.PLᵀ * adaptedLogR (1 + t) (B.AL R t) (B.BL R t) (B.CL R t)
    (B.ALr R t) (B.BLr R t) (B.CLr R t) * B.PLinvᵀ)

/-- Right-chart smooth radial log-derivative `R (∂_R f) f⁻¹` on `[0, R₀] × [0, 1]`. -/
def fLogRRight (B : TwoChartAxialBlock) (R t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  R • (B.PRᵀ * adaptedLogR (1 - t) (B.AR R t) (B.BR R t) (B.CR R t)
    (B.ARr R t) (B.BRr R t) (B.CRr R t) * B.PRinvᵀ)

/-- Left-chart smooth angular log-derivative `(1 - t²) (∂_t f) f⁻¹` on `[0, R₀] × [-1, 0]`. -/
def fLogtLeft (B : TwoChartAxialBlock) (R t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 - t) • (B.PLᵀ * adaptedLogT (1 + t) 1 (B.AL R t) (B.BL R t) (B.CL R t)
    (B.ALt R t) (B.BLt R t) (B.CLt R t) * B.PLinvᵀ)

/-- Right-chart smooth angular log-derivative `(1 - t²) (∂_t f) f⁻¹` on `[0, R₀] × [0, 1]`. -/
def fLogtRight (B : TwoChartAxialBlock) (R t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 + t) • (B.PRᵀ * adaptedLogT (1 - t) (-1) (B.AR R t) (B.BR R t) (B.CR R t)
    (B.ARt R t) (B.BRt R t) (B.CRt R t) * B.PRinvᵀ)

/-- Glued smooth radial log-derivative `R (∂_R f) f⁻¹` on all of `[0, R₀] × [-1, 1]`. -/
def fLogR (B : TwoChartAxialBlock) (R t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if t ≤ 0 then B.fLogRLeft R t else B.fLogRRight R t

/-- Glued smooth angular log-derivative `(1 - t²) (∂_t f) f⁻¹` on all of `[0, R₀] × [-1, 1]`. -/
def fLogt (B : TwoChartAxialBlock) (R t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if t ≤ 0 then B.fLogtLeft R t else B.fLogtRight R t

theorem fLogRLeft_mul (B : TwoChartAxialBlock) {R t : ℝ}
    (hR : R ∈ Icc 0 B.R₀) (ht : t ∈ Icc (-1 : ℝ) 0) :
    B.fLogRLeft R t * B.f R t = R • B.fR R t := by
  rw [fLogRLeft, B.f_eq_left R hR t ht, B.fR_eq_left R hR t ht, Matrix.smul_mul]
  congr 1
  exact basis_change_log_mul B.PL B.PLinv _ _ _ B.PL_mul
    (adaptedLogR_mul (1 + t) (B.AL R t) (B.BL R t) (B.CL R t)
      (B.ALr R t) (B.BLr R t) (B.CLr R t) (B.ΔL_ne R hR t ht))

theorem fLogRRight_mul (B : TwoChartAxialBlock) {R t : ℝ}
    (hR : R ∈ Icc 0 B.R₀) (ht : t ∈ Icc (0 : ℝ) 1) :
    B.fLogRRight R t * B.f R t = R • B.fR R t := by
  rw [fLogRRight, B.f_eq_right R hR t ht, B.fR_eq_right R hR t ht, Matrix.smul_mul]
  congr 1
  exact basis_change_log_mul B.PR B.PRinv _ _ _ B.PR_mul
    (adaptedLogR_mul (1 - t) (B.AR R t) (B.BR R t) (B.CR R t)
      (B.ARr R t) (B.BRr R t) (B.CRr R t) (B.ΔR_ne R hR t ht))

theorem fLogtLeft_mul (B : TwoChartAxialBlock) {R t : ℝ}
    (hR : R ∈ Icc 0 B.R₀) (ht : t ∈ Icc (-1 : ℝ) 0) :
    B.fLogtLeft R t * B.f R t = (1 - t ^ 2) • B.ft R t := by
  rw [fLogtLeft, B.f_eq_left R hR t ht, B.ft_eq_left R hR t ht, Matrix.smul_mul]
  have h1 := basis_change_log_mul B.PL B.PLinv _ _ _ B.PL_mul
    (adaptedLogT_mul (1 + t) 1 (B.AL R t) (B.BL R t) (B.CL R t)
      (B.ALt R t) (B.BLt R t) (B.CLt R t) (B.ΔL_ne R hR t ht))
  rw [h1, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1; ring

theorem fLogtRight_mul (B : TwoChartAxialBlock) {R t : ℝ}
    (hR : R ∈ Icc 0 B.R₀) (ht : t ∈ Icc (0 : ℝ) 1) :
    B.fLogtRight R t * B.f R t = (1 - t ^ 2) • B.ft R t := by
  rw [fLogtRight, B.f_eq_right R hR t ht, B.ft_eq_right R hR t ht, Matrix.smul_mul]
  have h1 := basis_change_log_mul B.PR B.PRinv _ _ _ B.PR_mul
    (adaptedLogT_mul (1 - t) (-1) (B.AR R t) (B.BR R t) (B.CR R t)
      (B.ARt R t) (B.BRt R t) (B.CRt R t) (B.ΔR_ne R hR t ht))
  rw [h1, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1; ring

theorem det_f_zero_ne (B : TwoChartAxialBlock) {R : ℝ} (hR : R ∈ Icc 0 B.R₀) :
    (B.f R 0).det ≠ 0 := by
  rw [B.f_eq_left R hR 0 ⟨by norm_num, le_rfl⟩, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  have hPL : B.PL.det ≠ 0 := by
    intro h0
    have h1 := congrArg Matrix.det B.PL_mul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1
    exact zero_ne_one h1
  have hmid : (!![(1 + (0 : ℝ)) * B.AL R 0, (1 + 0) * B.BL R 0;
      (1 + 0) * B.BL R 0, B.CL R 0] : Matrix (Fin 2) (Fin 2) ℝ).det =
      B.AL R 0 * B.CL R 0 - (1 + 0) * B.BL R 0 ^ 2 := by
    rw [Matrix.det_fin_two]; simp; ring
  rw [hmid]
  exact mul_ne_zero (mul_ne_zero hPL (B.ΔL_ne R hR 0 ⟨by norm_num, le_rfl⟩)) hPL

theorem fLogR_agree_zero (B : TwoChartAxialBlock) {R : ℝ} (hR : R ∈ Icc 0 B.R₀) :
    B.fLogRLeft R 0 = B.fLogRRight R 0 := by
  have hL := B.fLogRLeft_mul hR ⟨by norm_num, le_rfl⟩
  have hR' := B.fLogRRight_mul hR ⟨le_rfl, by norm_num⟩
  have heq : B.fLogRLeft R 0 * B.f R 0 = B.fLogRRight R 0 * B.f R 0 := hL.trans hR'.symm
  have hinv : B.f R 0 * (B.f R 0)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (B.det_f_zero_ne hR))
  calc B.fLogRLeft R 0 = B.fLogRLeft R 0 * (B.f R 0 * (B.f R 0)⁻¹) := by rw [hinv, Matrix.mul_one]
    _ = (B.fLogRLeft R 0 * B.f R 0) * (B.f R 0)⁻¹ := by rw [Matrix.mul_assoc]
    _ = (B.fLogRRight R 0 * B.f R 0) * (B.f R 0)⁻¹ := by rw [heq]
    _ = B.fLogRRight R 0 * (B.f R 0 * (B.f R 0)⁻¹) := by rw [Matrix.mul_assoc]
    _ = B.fLogRRight R 0 := by rw [hinv, Matrix.mul_one]

theorem fLogt_agree_zero (B : TwoChartAxialBlock) {R : ℝ} (hR : R ∈ Icc 0 B.R₀) :
    B.fLogtLeft R 0 = B.fLogtRight R 0 := by
  have hL := B.fLogtLeft_mul hR ⟨by norm_num, le_rfl⟩
  have hR' := B.fLogtRight_mul hR ⟨le_rfl, by norm_num⟩
  have heq : B.fLogtLeft R 0 * B.f R 0 = B.fLogtRight R 0 * B.f R 0 := hL.trans hR'.symm
  have hinv : B.f R 0 * (B.f R 0)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (B.det_f_zero_ne hR))
  calc B.fLogtLeft R 0 = B.fLogtLeft R 0 * (B.f R 0 * (B.f R 0)⁻¹) := by rw [hinv, Matrix.mul_one]
    _ = (B.fLogtLeft R 0 * B.f R 0) * (B.f R 0)⁻¹ := by rw [Matrix.mul_assoc]
    _ = (B.fLogtRight R 0 * B.f R 0) * (B.f R 0)⁻¹ := by rw [heq]
    _ = B.fLogtRight R 0 * (B.f R 0 * (B.f R 0)⁻¹) := by rw [Matrix.mul_assoc]
    _ = B.fLogtRight R 0 := by rw [hinv, Matrix.mul_one]

/-- Exact radial log-derivative identity across all of `[0, R₀] × [-1, 1]`. -/
theorem fLogR_mul (B : TwoChartAxialBlock) {R t : ℝ}
    (hR : R ∈ Icc 0 B.R₀) (ht : t ∈ Icc (-1 : ℝ) 1) :
    B.fLogR R t * B.f R t = R • B.fR R t := by
  unfold fLogR
  split_ifs with h
  · exact B.fLogRLeft_mul hR ⟨ht.1, h⟩
  · exact B.fLogRRight_mul hR ⟨le_of_not_ge h, ht.2⟩

/-- Exact weighted angular log-derivative identity across all of `[0, R₀] × [-1, 1]`. -/
theorem fLogt_mul (B : TwoChartAxialBlock) {R t : ℝ}
    (hR : R ∈ Icc 0 B.R₀) (ht : t ∈ Icc (-1 : ℝ) 1) :
    B.fLogt R t * B.f R t = (1 - t ^ 2) • B.ft R t := by
  unfold fLogt
  split_ifs with h
  · exact B.fLogtLeft_mul hR ⟨ht.1, h⟩
  · exact B.fLogtRight_mul hR ⟨le_of_not_ge h, ht.2⟩

private lemma adaptedLogR_continuousOn {S : Set (ℝ × ℝ)}
    {S2 A B C Ar Br Cr : ℝ × ℝ → ℝ}
    (hS2 : ContinuousOn S2 S) (hA : ContinuousOn A S) (hB : ContinuousOn B S)
    (hC : ContinuousOn C S) (hAr : ContinuousOn Ar S) (hBr : ContinuousOn Br S)
    (hCr : ContinuousOn Cr S)
    (hΔ : ∀ p ∈ S, A p * C p - S2 p * B p ^ 2 ≠ 0) :
    ContinuousOn (fun p => adaptedLogR (S2 p) (A p) (B p) (C p) (Ar p) (Br p) (Cr p)) S := by
  have hΔc : ContinuousOn (fun p => A p * C p - S2 p * B p ^ 2) S :=
    (hA.mul hC).sub (hS2.mul (hB.pow 2))
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [adaptedLogR, Matrix.of_apply, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]
  · exact ((hAr.mul hC).sub ((hS2.mul hBr).mul hB)).div hΔc hΔ
  · exact (hS2.mul ((hBr.mul hA).sub (hAr.mul hB))).div hΔc hΔ
  · exact ((hBr.mul hC).sub (hCr.mul hB)).div hΔc hΔ
  · exact ((hCr.mul hA).sub ((hS2.mul hBr).mul hB)).div hΔc hΔ

private lemma adaptedLogT_continuousOn {S : Set (ℝ × ℝ)}
    {S2 dS2 A B C At Bt Ct : ℝ × ℝ → ℝ}
    (hS2 : ContinuousOn S2 S) (hdS2 : ContinuousOn dS2 S)
    (hA : ContinuousOn A S) (hB : ContinuousOn B S) (hC : ContinuousOn C S)
    (hAt : ContinuousOn At S) (hBt : ContinuousOn Bt S) (hCt : ContinuousOn Ct S)
    (hΔ : ∀ p ∈ S, A p * C p - S2 p * B p ^ 2 ≠ 0) :
    ContinuousOn (fun p => adaptedLogT (S2 p) (dS2 p) (A p) (B p) (C p) (At p) (Bt p) (Ct p)) S := by
  have hΔc : ContinuousOn (fun p => A p * C p - S2 p * B p ^ 2) S :=
    (hA.mul hC).sub (hS2.mul (hB.pow 2))
  refine continuousOn_pi.mpr fun i => continuousOn_pi.mpr fun j => ?_
  fin_cases i <;> fin_cases j <;>
    simp only [adaptedLogT, Matrix.of_apply, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue]
  · exact ((hS2.mul ((hAt.mul hC).sub ((hS2.mul hBt).mul hB))).add (hdS2.mul hΔc)).div hΔc hΔ
  · exact ((hS2.pow 2).mul ((hBt.mul hA).sub (hAt.mul hB))).div hΔc hΔ
  · exact ((hS2.mul ((hBt.mul hC).sub (hCt.mul hB))).add ((hdS2.mul hB).mul hC)).div hΔc hΔ
  · exact ((hS2.mul ((hCt.mul hA).sub ((hS2.mul hBt).mul hB))).sub
      ((hdS2.mul hS2).mul (hB.pow 2))).div hΔc hΔ

/-- Global continuity of the glued radial log-derivative `fLogR` on `[0, R₀] × [-1, 1]`. -/
theorem fLogR_cont (B : TwoChartAxialBlock) :
    ContinuousOn (fun p : ℝ × ℝ => B.fLogR p.1 p.2) (Icc 0 B.R₀ ×ˢ Icc (-1 : ℝ) 1) := by
  have hunion : Icc 0 B.R₀ ×ˢ Icc (-1 : ℝ) 1 =
      (Icc 0 B.R₀ ×ˢ Icc (-1 : ℝ) 0) ∪ (Icc 0 B.R₀ ×ˢ Icc (0 : ℝ) 1) := by
    ext ⟨R, t⟩
    simp only [mem_prod, mem_Icc, mem_union]
    constructor
    · rintro ⟨hR, ht1, ht2⟩
      by_cases h0 : t ≤ 0
      · exact Or.inl ⟨hR, ht1, h0⟩
      · exact Or.inr ⟨hR, le_of_not_ge h0, ht2⟩
    · rintro (⟨hR, ht1, ht2⟩ | ⟨hR, ht1, ht2⟩) <;> exact ⟨hR, by linarith, by linarith⟩
  rw [hunion]
  refine continuousOn_union_of_isClosed (isClosed_Icc.prod isClosed_Icc)
    (isClosed_Icc.prod isClosed_Icc) ?_ ?_
  · have hL : ContinuousOn (fun p : ℝ × ℝ => B.fLogRLeft p.1 p.2) (Icc 0 B.R₀ ×ˢ Icc (-1 : ℝ) 0) := by
      unfold fLogRLeft
      exact continuousOn_fst.smul ((continuousOn_const.mul
        (adaptedLogR_continuousOn (continuousOn_const.add continuousOn_snd)
          B.AL_cont B.BL_cont B.CL_cont B.ALr_cont B.BLr_cont B.CLr_cont
          (fun p hp => B.ΔL_ne p.1 hp.1 p.2 hp.2))).mul continuousOn_const)
    exact hL.congr fun p hp => by simp [fLogR, hp.2.2]
  · have hR : ContinuousOn (fun p : ℝ × ℝ => B.fLogRRight p.1 p.2) (Icc 0 B.R₀ ×ˢ Icc (0 : ℝ) 1) := by
      unfold fLogRRight
      exact continuousOn_fst.smul ((continuousOn_const.mul
        (adaptedLogR_continuousOn (continuousOn_const.sub continuousOn_snd)
          B.AR_cont B.BR_cont B.CR_cont B.ARr_cont B.BRr_cont B.CRr_cont
          (fun p hp => B.ΔR_ne p.1 hp.1 p.2 hp.2))).mul continuousOn_const)
    exact hR.congr fun p hp => by
      unfold fLogR
      split_ifs with h0
      · have ht0 : p.2 = 0 := le_antisymm h0 hp.2.1
        dsimp only
        rw [ht0]; exact B.fLogR_agree_zero hp.1
      · rfl

/-- Global continuity of the glued angular log-derivative `fLogt` on `[0, R₀] × [-1, 1]`. -/
theorem fLogt_cont (B : TwoChartAxialBlock) :
    ContinuousOn (fun p : ℝ × ℝ => B.fLogt p.1 p.2) (Icc 0 B.R₀ ×ˢ Icc (-1 : ℝ) 1) := by
  have hunion : Icc 0 B.R₀ ×ˢ Icc (-1 : ℝ) 1 =
      (Icc 0 B.R₀ ×ˢ Icc (-1 : ℝ) 0) ∪ (Icc 0 B.R₀ ×ˢ Icc (0 : ℝ) 1) := by
    ext ⟨R, t⟩
    simp only [mem_prod, mem_Icc, mem_union]
    constructor
    · rintro ⟨hR, ht1, ht2⟩
      by_cases h0 : t ≤ 0
      · exact Or.inl ⟨hR, ht1, h0⟩
      · exact Or.inr ⟨hR, le_of_not_ge h0, ht2⟩
    · rintro (⟨hR, ht1, ht2⟩ | ⟨hR, ht1, ht2⟩) <;> exact ⟨hR, by linarith, by linarith⟩
  rw [hunion]
  refine continuousOn_union_of_isClosed (isClosed_Icc.prod isClosed_Icc)
    (isClosed_Icc.prod isClosed_Icc) ?_ ?_
  · have hL : ContinuousOn (fun p : ℝ × ℝ => B.fLogtLeft p.1 p.2) (Icc 0 B.R₀ ×ˢ Icc (-1 : ℝ) 0) := by
      unfold fLogtLeft
      exact (continuousOn_const.sub continuousOn_snd).smul ((continuousOn_const.mul
        (adaptedLogT_continuousOn (continuousOn_const.add continuousOn_snd) continuousOn_const
          B.AL_cont B.BL_cont B.CL_cont B.ALt_cont B.BLt_cont B.CLt_cont
          (fun p hp => B.ΔL_ne p.1 hp.1 p.2 hp.2))).mul continuousOn_const)
    exact hL.congr fun p hp => by simp [fLogt, hp.2.2]
  · have hR : ContinuousOn (fun p : ℝ × ℝ => B.fLogtRight p.1 p.2) (Icc 0 B.R₀ ×ˢ Icc (0 : ℝ) 1) := by
      unfold fLogtRight
      exact (continuousOn_const.add continuousOn_snd).smul ((continuousOn_const.mul
        (adaptedLogT_continuousOn (continuousOn_const.sub continuousOn_snd) continuousOn_const
          B.AR_cont B.BR_cont B.CR_cont B.ARt_cont B.BRt_cont B.CRt_cont
          (fun p hp => B.ΔR_ne p.1 hp.1 p.2 hp.2))).mul continuousOn_const)
    exact hR.congr fun p hp => by
      unfold fLogt
      split_ifs with h0
      · have ht0 : p.2 = 0 := le_antisymm h0 hp.2.1
        dsimp only
        rw [ht0]; exact B.fLogt_agree_zero hp.1
      · rfl

end TwoChartAxialBlock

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
  fR : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ
  ft : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ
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
  fR_cont : ContinuousOn (fun p : ℝ × ℝ => fR p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1)
  ft_cont : ContinuousOn (fun p : ℝ × ℝ => ft p.1 p.2) (Icc 0 R₀ ×ˢ Icc (-1 : ℝ) 1)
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
  d_hasDeriv_R : ∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo (-1 : ℝ) 1,
    HasDerivAt (fun u => d u t) (dR R t) R
  d_hasDeriv_t : ∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo (-1 : ℝ) 1,
    HasDerivAt (fun u => d R u) (dt R t) t
  c_hasDeriv_R : ∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ i : Fin 2,
    HasDerivAt (fun u => c u t i) (cR R t i) R
  c_hasDeriv_t : ∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ i : Fin 2,
    HasDerivAt (fun u => c R u i) (ct R t i) t
  f_hasDeriv_R : ∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ i j : Fin 2,
    HasDerivAt (fun u => f u t i j) (fR R t i j) R
  f_hasDeriv_t : ∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo (-1 : ℝ) 1, ∀ i j : Fin 2,
    HasDerivAt (fun u => f R u i j) (ft R t i j) t
  fLogR_mul : ∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo (-1 : ℝ) 1,
    fLogR R t * f R t = R • fR R t
  fLogt_mul : ∀ R ∈ Ioo 0 R₀, ∀ t ∈ Ioo (-1 : ℝ) 1,
    fLogt R t * f R t = (1 - t ^ 2) • ft R t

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

/-! ## Bridge 2(d): Chain-rule derivation of `w.U = Ucollar` and `w.V = Vcollar` from `Weyl.Chart` -/

/-- Two-variable Fréchet differentiability from continuous `x`-partial and existing `y`-partial. -/
theorem hasFDerivAt_of_partial_continuous {F Fx Fy : ℝ → ℝ → ℝ} {a b c d x₀ y₀ : ℝ}
    (hx₀ : x₀ ∈ Ioo a b) (hy₀ : y₀ ∈ Ioo c d)
    (hFx : ∀ x ∈ Ioo a b, ∀ y ∈ Ioo c d, HasDerivAt (fun u => F u y) (Fx x y) x)
    (hFy : HasDerivAt (fun v => F x₀ v) (Fy x₀ y₀) y₀)
    (hFx_cont : ContinuousAt (fun p : ℝ × ℝ => Fx p.1 p.2) (x₀, y₀)) :
    HasFDerivAt (fun p : ℝ × ℝ => F p.1 p.2)
      (Fx x₀ y₀ • ContinuousLinearMap.fst ℝ ℝ ℝ + Fy x₀ y₀ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (x₀, y₀) := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  have hFy_o := (hasDerivAt_iff_isLittleO_nhds_zero.mp hFy)
  rw [Asymptotics.isLittleO_iff] at hFy_o
  have hFy_ev := hFy_o (half_pos hε)
  rw [Metric.eventually_nhds_iff] at hFy_ev
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hFy_ev
  have hFx_ev := Metric.continuousAt_iff.mp hFx_cont (ε / 2) (half_pos hε)
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := hFx_ev
  have hbox : Ioo a b ×ˢ Ioo c d ∈ 𝓝 (x₀, y₀) :=
    (isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hx₀, hy₀⟩
  obtain ⟨δ₃, hδ₃_pos, hδ₃⟩ := Metric.mem_nhds_iff.mp hbox
  set δ := min δ₁ (min δ₂ δ₃)
  have hδ_pos : 0 < δ := lt_min hδ₁_pos (lt_min hδ₂_pos hδ₃_pos)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ, hδ_pos, fun v hv => ?_⟩
  rcases v with ⟨h, k⟩
  have hnorm : ‖(h, k)‖ < δ := by simpa [dist_zero_right] using hv
  have hh_le : |h| ≤ ‖(h, k)‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le (h, k)
  have hk_le : |k| ≤ ‖(h, k)‖ := by rw [← Real.norm_eq_abs]; exact norm_snd_le (h, k)
  have hh_lt_δ : |h| < δ := hh_le.trans_lt hnorm
  have hk_lt_δ : |k| < δ := hk_le.trans_lt hnorm
  have hδ_le1 : δ ≤ δ₁ := min_le_left _ _
  have hδ_le2 : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le3 : δ ≤ δ₃ := (min_le_right _ _).trans (min_le_right _ _)
  have hyk_mem : y₀ + k ∈ Ioo c d := by
    have hmem : (x₀, y₀ + k) ∈ Metric.ball (x₀, y₀) δ₃ := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, add_sub_cancel_left]
      exact max_lt hδ₃_pos (hk_lt_δ.trans_le hδ_le3)
    exact (hδ₃ hmem).2
  -- First piece: MVT in the first coordinate.
  have hterm1 : |F (x₀ + h) (y₀ + k) - F x₀ (y₀ + k) - Fx x₀ y₀ * h| ≤ (ε / 2) * |h| := by
    rcases lt_trichotomy h 0 with hh_neg | rfl | hh_pos
    · have hlt : x₀ + h < x₀ := by linarith
      have hsub : ∀ u ∈ Icc (x₀ + h) x₀, u ∈ Ioo a b := fun u hu => by
        have hmem : (u, y₀) ∈ Metric.ball (x₀, y₀) δ₃ := by
          rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
          have hub : |u - x₀| ≤ |h| := by
            rw [abs_le]
            have habs : |h| = -h := abs_of_neg hh_neg
            constructor <;> linarith [hu.1, hu.2]
          exact max_lt (hub.trans_lt (hh_lt_δ.trans_le hδ_le3)) hδ₃_pos
        exact (hδ₃ hmem).1
      have hcont : ContinuousOn (fun u => F u (y₀ + k)) (Icc (x₀ + h) x₀) :=
        fun u hu => (hFx u (hsub u hu) (y₀ + k) hyk_mem).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => F u (y₀ + k))
        (fun u => Fx u (y₀ + k)) hlt hcont
        (fun u hu => hFx u (hsub u (Ioo_subset_Icc_self hu)) (y₀ + k) hyk_mem)
      have hdiff_eq : F (x₀ + h) (y₀ + k) - F x₀ (y₀ + k) = Fx ξ (y₀ + k) * h := by
        have hne : x₀ - (x₀ + h) ≠ 0 := by linarith
        have h1 := (eq_div_iff hne).mp hslope
        linarith
      have hξ_dist : dist (ξ, y₀ + k) (x₀, y₀) < δ₂ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
        have hξ_abs : |ξ - x₀| < |h| := by
          rw [abs_lt]
          have habs : |h| = -h := abs_of_neg hh_neg
          constructor <;> linarith [hξ.1, hξ.2]
        exact max_lt (hξ_abs.trans (hh_lt_δ.trans_le hδ_le2)) (hk_lt_δ.trans_le hδ_le2)
      have hFx_le : |Fx ξ (y₀ + k) - Fx x₀ y₀| ≤ ε / 2 := by
        simpa [Real.dist_eq] using (hδ₂ hξ_dist).le
      rw [hdiff_eq, ← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right hFx_le (abs_nonneg h)
    · simp
    · have hlt : x₀ < x₀ + h := by linarith
      have hsub : ∀ u ∈ Icc x₀ (x₀ + h), u ∈ Ioo a b := fun u hu => by
        have hmem : (u, y₀) ∈ Metric.ball (x₀, y₀) δ₃ := by
          rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq]
          have hub : |u - x₀| ≤ |h| := by
            rw [abs_le]
            have habs : |h| = h := abs_of_pos hh_pos
            constructor <;> linarith [hu.1, hu.2]
          exact max_lt (hub.trans_lt (hh_lt_δ.trans_le hδ_le3)) hδ₃_pos
        exact (hδ₃ hmem).1
      have hcont : ContinuousOn (fun u => F u (y₀ + k)) (Icc x₀ (x₀ + h)) :=
        fun u hu => (hFx u (hsub u hu) (y₀ + k) hyk_mem).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun u => F u (y₀ + k))
        (fun u => Fx u (y₀ + k)) hlt hcont
        (fun u hu => hFx u (hsub u (Ioo_subset_Icc_self hu)) (y₀ + k) hyk_mem)
      have hdiff_eq : F (x₀ + h) (y₀ + k) - F x₀ (y₀ + k) = Fx ξ (y₀ + k) * h := by
        have hne : x₀ + h - x₀ ≠ 0 := by linarith
        have h1 := (eq_div_iff hne).mp hslope
        linarith
      have hξ_dist : dist (ξ, y₀ + k) (x₀, y₀) < δ₂ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, add_sub_cancel_left]
        have hξ_abs : |ξ - x₀| < |h| := by
          rw [abs_lt]
          have habs : |h| = h := abs_of_pos hh_pos
          constructor <;> linarith [hξ.1, hξ.2]
        exact max_lt (hξ_abs.trans (hh_lt_δ.trans_le hδ_le2)) (hk_lt_δ.trans_le hδ_le2)
      have hFx_le : |Fx ξ (y₀ + k) - Fx x₀ y₀| ≤ ε / 2 := by
        simpa [Real.dist_eq] using (hδ₂ hξ_dist).le
      rw [hdiff_eq, ← sub_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right hFx_le (abs_nonneg h)
  -- Second piece: differentiability in the second coordinate at `x₀`.
  have hterm2 : |F x₀ (y₀ + k) - F x₀ y₀ - Fy x₀ y₀ * k| ≤ (ε / 2) * |k| := by
    have hk_dist : dist k 0 < δ₁ := by
      rw [dist_zero_right, Real.norm_eq_abs]; exact hk_lt_δ.trans_le hδ_le1
    have h2 := hδ₁ hk_dist
    simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using h2
  -- Combine via triangle inequality.
  have hsplit : F (x₀ + h) (y₀ + k) - F x₀ y₀ - (Fx x₀ y₀ * h + Fy x₀ y₀ * k) =
      (F (x₀ + h) (y₀ + k) - F x₀ (y₀ + k) - Fx x₀ y₀ * h) +
      (F x₀ (y₀ + k) - F x₀ y₀ - Fy x₀ y₀ * k) := by ring
  change ‖F (x₀ + h) (y₀ + k) - F x₀ y₀ - (Fx x₀ y₀ * h + Fy x₀ y₀ * k)‖ ≤ ε * ‖(h, k)‖
  rw [Real.norm_eq_abs, hsplit]
  calc |F (x₀ + h) (y₀ + k) - F x₀ (y₀ + k) - Fx x₀ y₀ * h +
        (F x₀ (y₀ + k) - F x₀ y₀ - Fy x₀ y₀ * k)|
      ≤ |F (x₀ + h) (y₀ + k) - F x₀ (y₀ + k) - Fx x₀ y₀ * h| +
        |F x₀ (y₀ + k) - F x₀ y₀ - Fy x₀ y₀ * k| := abs_add_le _ _
    _ ≤ (ε / 2) * |h| + (ε / 2) * |k| := add_le_add hterm1 hterm2
    _ ≤ (ε / 2) * ‖(h, k)‖ + (ε / 2) * ‖(h, k)‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hh_le (half_pos hε).le)
                   (mul_le_mul_of_nonneg_left hk_le (half_pos hε).le)
    _ = ε * ‖(h, k)‖ := by ring

private lemma hasDerivAt_matrix_mul3 {A B A' B' : ℝ → Mat} {x : ℝ}
    (hA : ∀ i j : Fin 3, HasDerivAt (fun u => A u i j) (A' x i j) x)
    (hB : ∀ i j : Fin 3, HasDerivAt (fun u => B u i j) (B' x i j) x) :
    ∀ i j : Fin 3, HasDerivAt (fun u => (A u * B u) i j) ((A' x * B x + A x * B' x) i j) x := by
  intro i j
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hA i k).mul (hB k j)

private lemma hasDerivAt_stationaryGram {Ω : Fin 2 → ℝ}
    {L : ℝ → ℝ} {dL : ℝ} {q : ℝ → Fin 2 → ℝ} {dq : Fin 2 → ℝ}
    {f : ℝ → Matrix (Fin 2) (Fin 2) ℝ} {df : Matrix (Fin 2) (Fin 2) ℝ} {x : ℝ}
    (hL : HasDerivAt L dL x)
    (hq : ∀ k : Fin 2, HasDerivAt (fun u => q u k) (dq k) x)
    (hf : ∀ a b : Fin 2, HasDerivAt (fun u => f u a b) (df a b) x) :
    ∀ i j : Fin 3,
      HasDerivAt (fun u => stationaryGram Ω (L u) (q u) (f u) i j)
        (((corotBasisInv Ω)ᵀ * dghat (L x) dL (q x) dq (f x) df * corotBasisInv Ω) i j) x := by
  let dN : Mat := !![0, dq 0, dq 1; 0, 0, 0; 0, 0, 0]
  have hN : ∀ i j : Fin 3, HasDerivAt (fun u => Nmat (q u) i j) (dN i j) x := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Nmat, dN, Matrix.of_apply, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    all_goals first | exact hasDerivAt_const x _ | exact hq 0 | exact hq 1
  have hNT : ∀ i j : Fin 3, HasDerivAt (fun u => (Nmat (q u))ᵀ i j) (dNᵀ i j) x :=
    fun i j => hN j i
  have hD : ∀ i j : Fin 3,
      HasDerivAt (fun u => blockDiag3 (-L u) (f u) i j) (blockDiag3 (-dL) df i j) x := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [blockDiag3, Matrix.of_apply, Fin.reduceFinMk, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
    all_goals first | exact hasDerivAt_const x _ | exact hL.neg | exact hf _ _
  have hND : ∀ i j : Fin 3,
      HasDerivAt (fun u => (Nmat (q u) * blockDiag3 (-L u) (f u)) i j)
        ((dN * blockDiag3 (-L x) (f x) + Nmat (q x) * blockDiag3 (-dL) df) i j) x :=
    hasDerivAt_matrix_mul3 (A' := fun _ => dN) (B' := fun _ => blockDiag3 (-dL) df) hN hD
  have hghat : ∀ i j : Fin 3,
      HasDerivAt (fun u => ghat (L u) (q u) (f u) i j)
        (dghat (L x) dL (q x) dq (f x) df i j) x := by
    intro i j
    have h1 := hasDerivAt_matrix_mul3
      (A := fun u => Nmat (q u) * blockDiag3 (-L u) (f u))
      (B := fun u => (Nmat (q u))ᵀ)
      (A' := fun _ => dN * blockDiag3 (-L x) (f x) + Nmat (q x) * blockDiag3 (-dL) df)
      (B' := fun _ => dNᵀ) hND hNT i j
    have hderiv_eq :
        ((dN * blockDiag3 (-L x) (f x) + Nmat (q x) * blockDiag3 (-dL) df) * (Nmat (q x))ᵀ +
          Nmat (q x) * blockDiag3 (-L x) (f x) * dNᵀ) i j =
        dghat (L x) dL (q x) dq (f x) df i j := by
      unfold dghat
      dsimp only [dN]
      rw [Matrix.add_mul]
    exact hderiv_eq ▸ h1
  have hconst_L : ∀ i j : Fin 3,
      HasDerivAt (fun _ : ℝ => (corotBasisInv Ω)ᵀ i j) ((0 : Mat) i j) x :=
    fun _ _ => hasDerivAt_const x _
  have hconst_R : ∀ i j : Fin 3,
      HasDerivAt (fun _ : ℝ => corotBasisInv Ω i j) ((0 : Mat) i j) x :=
    fun _ _ => hasDerivAt_const x _
  have hleft := hasDerivAt_matrix_mul3
    (A := fun _ => (corotBasisInv Ω)ᵀ) (B := fun u => ghat (L u) (q u) (f u))
    (A' := fun _ => 0) (B' := fun _ => dghat (L x) dL (q x) dq (f x) df) hconst_L hghat
  intro i j
  have hright := hasDerivAt_matrix_mul3
    (A := fun u => (corotBasisInv Ω)ᵀ * ghat (L u) (q u) (f u))
    (B := fun _ => corotBasisInv Ω)
    (A' := fun _ => 0 * ghat (L x) (q x) (f x) +
      (corotBasisInv Ω)ᵀ * dghat (L x) dL (q x) dq (f x) df)
    (B' := fun _ => 0) hleft hconst_R i j
  have hderiv_eq :
      (((0 * ghat (L x) (q x) (f x) +
          (corotBasisInv Ω)ᵀ * dghat (L x) dL (q x) dq (f x) df) * corotBasisInv Ω +
        (corotBasisInv Ω)ᵀ * ghat (L x) (q x) (f x) * 0) i j) =
      (((corotBasisInv Ω)ᵀ * dghat (L x) dL (q x) dq (f x) df * corotBasisInv Ω) i j) := by
    simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero]
  exact hderiv_eq ▸ hright

private lemma dghat_linear (a b : ℝ) (L dL1 dL2 : ℝ) (q dq1 dq2 : Fin 2 → ℝ)
    (f df1 df2 : Matrix (Fin 2) (Fin 2) ℝ) :
    a • dghat L dL1 q dq1 f df1 + b • dghat L dL2 q dq2 f df2 =
      dghat L (a * dL1 + b * dL2) q (fun k => a * dq1 k + b * dq2 k) f (a • df1 + b • df2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [dghat, Nmat, blockDiag3, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_three, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue, smul_eq_mul] <;>
    ring

/-- Radial derivative `∂_R (col.gram)` on the resolved collar. -/
def dgramR (col : ResolvedDegenerateCollar) (R t : ℝ) : Mat :=
  (corotBasisInv col.Ω)ᵀ *
    dghat (col.Lstar R t) (2 * R * col.d R t + R ^ 2 * col.dR R t)
      (col.q R t) (fun k => col.b k + 2 * R * col.c R t k + R ^ 2 * col.cR R t k)
      (col.f R t) (col.fR R t) *
    corotBasisInv col.Ω

/-- Angular derivative `∂_t (col.gram)` on the resolved collar. -/
def dgramt (col : ResolvedDegenerateCollar) (R t : ℝ) : Mat :=
  (corotBasisInv col.Ω)ᵀ *
    dghat (col.Lstar R t) (R ^ 2 * col.dt R t)
      (col.q R t) (fun k => R ^ 2 * col.ct R t k)
      (col.f R t) (col.ft R t) *
    corotBasisInv col.Ω

theorem gram_hasDeriv_R (col : ResolvedDegenerateCollar)
    {R t : ℝ} (hR : R ∈ Ioo 0 col.R₀) (ht : t ∈ Ioo (-1 : ℝ) 1) (i j : Fin 3) :
    HasDerivAt (fun u => col.gram u t i j) (col.dgramR R t i j) R := by
  have hL : HasDerivAt (fun u => col.Lstar u t) (2 * R * col.d R t + R ^ 2 * col.dR R t) R := by
    unfold Lstar
    convert (hasDerivAt_pow 2 R).mul (col.d_hasDeriv_R R hR t ht) using 1
    ring
  have hq : ∀ k : Fin 2, HasDerivAt (fun u => col.q u t k)
      (col.b k + 2 * R * col.c R t k + R ^ 2 * col.cR R t k) R := fun k => by
    unfold q
    have h1 : HasDerivAt (fun u => u * col.b k) (col.b k) R := by
      simpa using (hasDerivAt_id R).mul_const (col.b k)
    have h2 : HasDerivAt (fun u => u ^ 2 * col.c u t k)
        (2 * R * col.c R t k + R ^ 2 * col.cR R t k) R := by
      convert (hasDerivAt_pow 2 R).mul (col.c_hasDeriv_R R hR t ht k) using 1
      ring
    convert h1.add h2 using 1; ring
  exact hasDerivAt_stationaryGram hL hq (col.f_hasDeriv_R R hR t ht) i j

theorem gram_hasDeriv_t (col : ResolvedDegenerateCollar)
    {R t : ℝ} (hR : R ∈ Ioo 0 col.R₀) (ht : t ∈ Ioo (-1 : ℝ) 1) (i j : Fin 3) :
    HasDerivAt (fun u => col.gram R u i j) (col.dgramt R t i j) t := by
  have hL : HasDerivAt (fun u => col.Lstar R u) (R ^ 2 * col.dt R t) t := by
    unfold Lstar
    exact (col.d_hasDeriv_t R hR t ht).const_mul (R ^ 2)
  have hq : ∀ k : Fin 2, HasDerivAt (fun u => col.q R u k) (R ^ 2 * col.ct R t k) t := fun k => by
    unfold q
    simpa using (hasDerivAt_const t (R * col.b k)).fun_add
      ((col.c_hasDeriv_t R hR t ht k).const_mul (R ^ 2))
  exact hasDerivAt_stationaryGram hL hq (col.f_hasDeriv_t R hR t ht) i j

theorem dgramR_cont (col : ResolvedDegenerateCollar) (i j : Fin 3) :
    ContinuousOn (fun p : ℝ × ℝ => col.dgramR p.1 p.2 i j) (Icc 0 col.R₀ ×ˢ Icc (-1 : ℝ) 1) := by
  let S := Icc 0 col.R₀ ×ˢ Icc (-1 : ℝ) 1
  have hd := col.d_cont
  have hdR := col.dR_cont
  have hL : ContinuousOn (fun p : ℝ × ℝ => col.Lstar p.1 p.2) S := (continuousOn_fst.pow 2).mul hd
  have hdL : ContinuousOn (fun p : ℝ × ℝ => 2 * p.1 * col.d p.1 p.2 + p.1 ^ 2 * col.dR p.1 p.2) S :=
    ((continuousOn_const.mul continuousOn_fst).mul hd).add ((continuousOn_fst.pow 2).mul hdR)
  have hq : ∀ k : Fin 2, ContinuousOn (fun p : ℝ × ℝ => col.q p.1 p.2 k) S := fun k =>
    (continuousOn_fst.mul continuousOn_const).add ((continuousOn_fst.pow 2).mul (col.c_cont k))
  have hdq : ∀ k : Fin 2,
      ContinuousOn (fun p : ℝ × ℝ => col.b k + 2 * p.1 * col.c p.1 p.2 k + p.1 ^ 2 * col.cR p.1 p.2 k) S :=
    fun k => (continuousOn_const.add ((continuousOn_const.mul continuousOn_fst).mul (col.c_cont k))).add
      ((continuousOn_fst.pow 2).mul (col.cR_cont k))
  have hf : ∀ a b : Fin 2, ContinuousOn (fun p : ℝ × ℝ => col.f p.1 p.2 a b) S := fun a b =>
    continuousOn_pi.mp (continuousOn_pi.mp col.f_cont a) b
  have hfR : ∀ a b : Fin 2, ContinuousOn (fun p : ℝ × ℝ => col.fR p.1 p.2 a b) S := fun a b =>
    continuousOn_pi.mp (continuousOn_pi.mp col.fR_cont a) b
  have hN : ContinuousOn (fun p : ℝ × ℝ => Nmat (col.q p.1 p.2)) S := by
    refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_
    fin_cases a <;> fin_cases b <;> simp only [Nmat, Matrix.of_apply, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue]
    all_goals first | exact continuousOn_const | exact hq 0 | exact hq 1
  have hdN : ContinuousOn (fun p : ℝ × ℝ =>
      (!![0, col.b 0 + 2 * p.1 * col.c p.1 p.2 0 + p.1 ^ 2 * col.cR p.1 p.2 0,
             col.b 1 + 2 * p.1 * col.c p.1 p.2 1 + p.1 ^ 2 * col.cR p.1 p.2 1;
          0, 0, 0; 0, 0, 0] : Mat)) S := by
    refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_
    fin_cases a <;> fin_cases b <;> simp only [Matrix.of_apply, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue]
    all_goals first | exact continuousOn_const | exact hdq 0 | exact hdq 1
  have hB : ContinuousOn (fun p : ℝ × ℝ => blockDiag3 (-col.Lstar p.1 p.2) (col.f p.1 p.2)) S := by
    refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_
    fin_cases a <;> fin_cases b <;> simp only [blockDiag3, Matrix.of_apply, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue]
    all_goals first | exact continuousOn_const | exact hL.neg | exact hf _ _
  have hdB : ContinuousOn (fun p : ℝ × ℝ =>
      blockDiag3 (-(2 * p.1 * col.d p.1 p.2 + p.1 ^ 2 * col.dR p.1 p.2)) (col.fR p.1 p.2)) S := by
    refine continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b => ?_
    fin_cases a <;> fin_cases b <;> simp only [blockDiag3, Matrix.of_apply, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue]
    all_goals first | exact continuousOn_const | exact hdL.neg | exact hfR _ _
  have hNT : ContinuousOn (fun p : ℝ × ℝ => (Nmat (col.q p.1 p.2))ᵀ) S :=
    continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b =>
      continuousOn_pi.mp (continuousOn_pi.mp hN b) a
  have hdNT : ContinuousOn (fun p : ℝ × ℝ =>
      (!![0, col.b 0 + 2 * p.1 * col.c p.1 p.2 0 + p.1 ^ 2 * col.cR p.1 p.2 0,
             col.b 1 + 2 * p.1 * col.c p.1 p.2 1 + p.1 ^ 2 * col.cR p.1 p.2 1;
          0, 0, 0; 0, 0, 0] : Mat)ᵀ) S :=
    continuousOn_pi.mpr fun a => continuousOn_pi.mpr fun b =>
      continuousOn_pi.mp (continuousOn_pi.mp hdN b) a
  have hdghat_cont : ContinuousOn (fun p : ℝ × ℝ =>
      dghat (col.Lstar p.1 p.2) (2 * p.1 * col.d p.1 p.2 + p.1 ^ 2 * col.dR p.1 p.2)
        (col.q p.1 p.2) (fun k => col.b k + 2 * p.1 * col.c p.1 p.2 k + p.1 ^ 2 * col.cR p.1 p.2 k)
        (col.f p.1 p.2) (col.fR p.1 p.2)) S := by
    unfold dghat
    exact (((hdN.mul hB).mul hNT).add ((hN.mul hdB).mul hNT)).add ((hN.mul hB).mul hdNT)
  have hmat : ContinuousOn (fun p : ℝ × ℝ => col.dgramR p.1 p.2) S :=
    (continuousOn_const.mul hdghat_cont).mul continuousOn_const
  exact continuousOn_pi.mp (continuousOn_pi.mp hmat i) j

theorem currentOp_mul_gram (col : ResolvedDegenerateCollar) (ic jc : ℝ)
    {R t : ℝ} (hR : R ∈ Ioo 0 col.R₀) (ht : t ∈ Ioo (-1 : ℝ) 1) :
    col.currentOp ic jc R t * col.gram R t =
      (ic * R) • col.dgramR R t + (jc * (1 - t ^ 2)) • col.dgramt R t := by
  have hd_ne : col.d R t ≠ 0 := (col.d_pos R (Ioo_subset_Icc_self hR) t (Ioo_subset_Icc_self ht)).ne'
  have hL_ne : col.Lstar R t ≠ 0 := mul_ne_zero (pow_ne_zero 2 hR.1.ne') hd_ne
  have hlog : col.fLogOp ic jc R t * col.f R t =
      (ic * R) • col.fR R t + (jc * (1 - t ^ 2)) • col.ft R t := by
    unfold fLogOp
    rw [Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
      col.fLogR_mul R hR t ht, col.fLogt_mul R hR t ht, smul_smul, smul_smul]
  have hschur := rightCurrent_schur_mul (dL := col.Lstar R t * col.dLogLOp ic jc R t)
    hL_ne (col.q R t) (col.dqOp ic jc R t)
    (col.f R t) ((ic * R) • col.fR R t + (jc * (1 - t ^ 2)) • col.ft R t)
    (col.fLogOp ic jc R t) (col.f_symm R t) hlog
  have hstat := stationary_rightCurrent_mul col.Ω _ _ _ hschur
  have hdL_eq : col.Lstar R t * col.dLogLOp ic jc R t =
      (ic * R) * (2 * R * col.d R t + R ^ 2 * col.dR R t) +
      (jc * (1 - t ^ 2)) * (R ^ 2 * col.dt R t) := by
    unfold Lstar dLogLOp
    field_simp [hd_ne]; ring
  have hdq_eq : col.dqOp ic jc R t = fun k =>
      (ic * R) * (col.b k + 2 * R * col.c R t k + R ^ 2 * col.cR R t k) +
      (jc * (1 - t ^ 2)) * (R ^ 2 * col.ct R t k) := by
    ext k; unfold dqOp cOp; ring
  have hlin := dghat_linear (ic * R) (jc * (1 - t ^ 2))
    (col.Lstar R t) (2 * R * col.d R t + R ^ 2 * col.dR R t) (R ^ 2 * col.dt R t)
    (col.q R t) (fun k => col.b k + 2 * R * col.c R t k + R ^ 2 * col.cR R t k)
    (fun k => R ^ 2 * col.ct R t k) (col.f R t) (col.fR R t) (col.ft R t)
  change col.currentOp ic jc R t * col.gram R t = _
  unfold currentOp currentHatOp gram stationaryGram
  rw [hstat, hdL_eq, hdq_eq, ← hlin]
  unfold dgramR dgramt
  rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul]

/-- Continuous linear functional projecting a `3 × 3` Frobenius-normed matrix to its `(i, j)` entry. -/
def entryCLM (i j : Fin 3) : Mat →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun A => by
      rw [one_mul, Matrix.frobenius_norm_def]
      have hnn : 0 ≤ ‖A i j‖ := norm_nonneg _
      have h1 : ‖A i j‖ ^ (2 : ℝ) ≤ ∑ b : Fin 3, ‖A i b‖ ^ (2 : ℝ) :=
        Finset.single_le_sum (fun b _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ j)
      have h2 : ∑ b : Fin 3, ‖A i b‖ ^ (2 : ℝ) ≤ ∑ a : Fin 3, ∑ b : Fin 3, ‖A a b‖ ^ (2 : ℝ) :=
        Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => Real.rpow_nonneg (norm_nonneg _) _)
          (Finset.mem_univ i)
      have hle : ‖A i j‖ ^ (2 : ℝ) ≤ ∑ a : Fin 3, ∑ b : Fin 3, ‖A a b‖ ^ (2 : ℝ) := h1.trans h2
      calc ‖A i j‖ = (‖A i j‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) := by
            rw [← Real.rpow_mul hnn]; norm_num
        _ ≤ (∑ a : Fin 3, ∑ b : Fin 3, ‖A a b‖ ^ (2 : ℝ)) ^ ((2 : ℝ)⁻¹) :=
            Real.rpow_le_rpow (Real.rpow_nonneg hnn _) hle (by positivity)
        _ = (∑ a : Fin 3, ∑ b : Fin 3, ‖A a b‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by norm_num)

lemma entryCLM_jet (i j : Fin 3) (A B : Mat) (v : Plane) :
    ((entryCLM i j).comp (jet A B)) v = (v.1 • A + v.2 • B) i j := rfl

/-- Fréchet derivative of `rad x₀` on the open half-plane `{p | 0 < p.1}`. -/
lemma hasFDerivAt_rad_at (x₀ : ℝ) {p : Plane} (hp : 0 < p.1) :
    HasFDerivAt (rad x₀)
      (sn x₀ p • ContinuousLinearMap.fst ℝ ℝ ℝ + cs x₀ p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hsum_pos : 0 < p.1 ^ 2 + (p.2 - x₀) ^ 2 := by positivity
  have hrad_pos : 0 < rad x₀ p := by
    unfold rad; exact Real.sqrt_pos.mpr hsum_pos
  have hinner : HasFDerivAt (fun q : Plane => q.1 ^ 2 + (q.2 - x₀) ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * (p.2 - x₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h1 : HasFDerivAt (fun q : Plane => q.1 ^ 2) ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      have h1' := (hasDerivAt_pow 2 p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
      have heq : (↑(2 : ℕ) * p.1 ^ (2 - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ =
          (2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ := by
        congr 1; push_cast; ring
      exact heq ▸ h1'
    have h2 : HasFDerivAt (fun q : Plane => (q.2 - x₀) ^ 2)
        ((2 * (p.2 - x₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have hsub : HasFDerivAt (fun q : Plane => q.2 - x₀) (ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
        Eq.ndrec ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).sub (hasFDerivAt_const x₀ p))
          (motive := fun L => HasFDerivAt (fun q : Plane => q.2 - x₀) L p) (sub_zero _)
      have h2' := (hasDerivAt_pow 2 (p.2 - x₀)).comp_hasFDerivAt p hsub
      have heq : (↑(2 : ℕ) * (p.2 - x₀) ^ (2 - 1)) • ContinuousLinearMap.snd ℝ ℝ ℝ =
          (2 * (p.2 - x₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
        congr 1; push_cast; ring
      exact heq ▸ h2'
    exact h1.add h2
  have hsqrt : HasFDerivAt (rad x₀)
      ((1 / (2 * Real.sqrt (p.1 ^ 2 + (p.2 - x₀) ^ 2))) •
        ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (2 * (p.2 - x₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
    (Real.hasDerivAt_sqrt hsum_pos.ne').comp_hasFDerivAt p hinner
  have heq : (1 / (2 * Real.sqrt (p.1 ^ 2 + (p.2 - x₀) ^ 2))) •
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * (p.2 - x₀)) • ContinuousLinearMap.snd ℝ ℝ ℝ) =
      sn x₀ p • ContinuousLinearMap.fst ℝ ℝ ℝ + cs x₀ p • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
    simp only [rad, sn, cs, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    have hrne : Real.sqrt (p.1 ^ 2 + (p.2 - x₀) ^ 2) ≠ 0 := by
      simpa [rad] using hrad_pos.ne'
    field_simp [hrne]
  exact heq ▸ hsqrt

private lemma hasFDerivAt_rad_zero {p : Plane} (hp : 0 < p.1) :
    HasFDerivAt (rad 0)
      (sn 0 p • ContinuousLinearMap.fst ℝ ℝ ℝ + cs 0 p • ContinuousLinearMap.snd ℝ ℝ ℝ) p :=
  hasFDerivAt_rad_at 0 hp

private lemma hasFDerivAt_cs_zero {p : Plane} (hp : 0 < p.1) :
    HasFDerivAt (cs 0)
      ((-(cs 0 p * sn 0 p / rad 0 p)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((1 - cs 0 p ^ 2) / rad 0 p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hrad_pos : 0 < rad 0 p := by
    unfold rad; rw [sub_zero]; exact Real.sqrt_pos.mpr (by positivity)
  have hrad_sq : rad 0 p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    unfold rad; rw [sub_zero, Real.sq_sqrt (by positivity)]
  have hnum : HasFDerivAt (fun q : Plane => q.2 - 0) (ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    simpa only [sub_zero] using (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p))
  have hdiv : HasFDerivAt (cs 0) _ p :=
    (hnum.mul ((hasDerivAt_inv hrad_pos.ne').comp_hasFDerivAt p (hasFDerivAt_rad_zero hp))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => by simp [cs, div_eq_mul_inv])
  refine Eq.ndrec hdiv (motive := fun L => HasFDerivAt (cs 0) L p) ?_
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
  simp only [cs, sn, sub_zero, Function.comp_apply, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  have hrne : rad 0 p ≠ 0 := hrad_pos.ne'
  field_simp [hrne]
  nlinarith [hrad_sq]

/-- **Bridge 2(d) — Chain-rule derivation of `w.U = Ucollar` and `w.V = Vcollar` from `Weyl.Chart`**:
whenever a `Weyl` field satisfies `w.gram` (from `Weyl.Chart`) and `w.g = col.gram ∘ (rad 0, cs 0)`
on the open collar `{0 < p.1, rad 0 p < col.R₀}`, its right currents `w.U` and `w.V` agree
identically with `col.Ucollar` and `col.Vcollar` there. -/
theorem collar_currents_eq_of_chart (col : ResolvedDegenerateCollar) (w : Weyl)
    (hgram : ∀ q : Plane, 0 < q.1 →
      HasFDerivAt w.g (jet (q.1⁻¹ • (w.U q * w.g q)) (q.1⁻¹ • (w.V q * w.g q))) q)
    (hg : ∀ q : Plane, 0 < q.1 → rad 0 q < col.R₀ →
      w.g q = col.gram (rad 0 q) (cs 0 q))
    {p : Plane} (hp1 : 0 < p.1) (hrad : rad 0 p < col.R₀) :
    w.U p = col.Ucollar (rad 0 p) (cs 0 p) (sn 0 p) ∧
    w.V p = col.Vcollar (rad 0 p) (cs 0 p) (sn 0 p) := by
  set R := rad 0 p
  set t := cs 0 p
  set S := sn 0 p
  have hR_pos : 0 < R := by
    unfold R rad; rw [sub_zero]; exact Real.sqrt_pos.mpr (by positivity)
  have hR_sq : R ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    unfold R rad; rw [sub_zero, Real.sq_sqrt (by positivity)]
  have hS_pos : 0 < S := div_pos hp1 hR_pos
  have hS_sq : S ^ 2 = 1 - t ^ 2 := by
    have hS_def : S = p.1 / R := rfl
    have ht_def : t = p.2 / R := by simp [t, cs, R]
    rw [hS_def, ht_def]
    field_simp [hR_pos.ne']
    linarith [hR_sq]
  have hR_mem : R ∈ Ioo 0 col.R₀ := ⟨hR_pos, hrad⟩
  have ht_mem : t ∈ Ioo (-1 : ℝ) 1 := by
    have ht2 : t ^ 2 < 1 := by nlinarith [sq_pos_of_pos hS_pos, hS_sq]
    exact abs_lt.mp (by nlinarith [sq_abs t])
  -- Open neighborhood of `p` where `w.g` agrees with `col.gram ∘ (rad 0, cs 0)`.
  have hU_open : IsOpen {q : Plane | 0 < q.1 ∧ rad 0 q < col.R₀} := by
    have hrad_cont : Continuous (rad 0) := by
      unfold rad; fun_prop
    exact (isOpen_lt continuous_const continuous_fst).inter
      (isOpen_lt hrad_cont continuous_const)
  have hev : w.g =ᶠ[𝓝 p] fun q => col.gram (rad 0 q) (cs 0 q) := by
    filter_upwards [hU_open.mem_nhds ⟨hp1, hrad⟩] with q hq
    exact hg q hq.1 hq.2
  -- Entrywise chain rule at `p`.
  have hderiv_entry : ∀ i j : Fin 3,
      (p.1⁻¹ • (w.U p * w.g p)) i j =
        S * col.dgramR R t i j + (-(t * S / R)) * col.dgramt R t i j ∧
      (p.1⁻¹ • (w.V p * w.g p)) i j =
        t * col.dgramR R t i j + ((1 - t ^ 2) / R) * col.dgramt R t i j := by
    intro i j
    have hF : HasFDerivAt (fun z : ℝ × ℝ => col.gram z.1 z.2 i j)
        (col.dgramR R t i j • ContinuousLinearMap.fst ℝ ℝ ℝ +
          col.dgramt R t i j • ContinuousLinearMap.snd ℝ ℝ ℝ) (R, t) :=
      hasFDerivAt_of_partial_continuous
        (Fy := fun u v => col.dgramt u v i j) hR_mem ht_mem
        (fun u hu v hv => col.gram_hasDeriv_R hu hv i j)
        (col.gram_hasDeriv_t hR_mem ht_mem i j)
        ((col.dgramR_cont i j).continuousAt
          (Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨hR_mem, ht_mem⟩)
            (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)))
    have hmap := (hasFDerivAt_rad_zero hp1).prodMk (hasFDerivAt_cs_zero hp1)
    have hcomp := hF.comp p hmap
    have hproj : HasFDerivAt (fun q : Plane => w.g q i j)
        ((entryCLM i j).comp
          (jet (p.1⁻¹ • (w.U p * w.g p)) (p.1⁻¹ • (w.V p * w.g p)))) p :=
      (entryCLM i j).hasFDerivAt.comp p (hgram p hp1)
    have hproj_eq : HasFDerivAt (fun q : Plane => col.gram (rad 0 q) (cs 0 q) i j)
        ((entryCLM i j).comp
          (jet (p.1⁻¹ • (w.U p * w.g p)) (p.1⁻¹ • (w.V p * w.g p)))) p :=
      hproj.congr_of_eventuallyEq (hev.mono fun q hq => by simp [hq])
    have huniq := hproj_eq.unique hcomp
    have h1 := congrArg (fun L => L (1, 0)) huniq
    have h2 := congrArg (fun L => L (0, 1)) huniq
    rw [entryCLM_jet] at h1 h2
    simp only [one_smul, zero_smul, add_zero, zero_add, ContinuousLinearMap.comp_apply,
      _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply, smul_eq_mul] at h1 h2
    refine ⟨?_, ?_⟩
    · rw [h1]; dsimp only [R, t, S]; ring
    · rw [h2]; dsimp only [R, t, S]; ring
  -- Assemble matrix equalities `w.U p * w.g p = col.Ucollar R t S * w.g p` and same for `V`.
  have hp1_eq : p.1 = R * S := by
    dsimp only [S, sn]
    exact (mul_div_cancel₀ p.1 hR_pos.ne').symm
  have hwg : w.g p = col.gram R t := hg p hp1 hrad
  have hdet_ne : (w.g p).det ≠ 0 := by
    rw [hwg, gram, stationaryGram_det, Lstar]
    have harea := col.area_id R (Ioo_subset_Icc_self hR_mem) t (Ioo_subset_Icc_self ht_mem)
    have h1t : 1 - t ^ 2 ≠ 0 := by linarith [sq_pos_of_pos hS_pos, hS_sq]
    intro h0
    have h4 : 4 * (-(R ^ 2 * col.d R t) * (col.f R t).det) = 0 := by rw [h0, mul_zero]
    have h4' : 4 * (-(R ^ 2 * col.d R t) * (col.f R t).det) = -R ^ 2 * (1 - t ^ 2) := by
      calc 4 * (-(R ^ 2 * col.d R t) * (col.f R t).det)
          = -R ^ 2 * (4 * col.d R t * (col.f R t).det) := by ring
        _ = -R ^ 2 * (1 - t ^ 2) := by rw [harea]
    rw [h4'] at h4
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hR_pos.ne')) h1t h4
  have hU_mul : w.U p * w.g p = col.Ucollar R t S * w.g p := by
    rw [hwg, Ucollar, col.currentOp_mul_gram (S ^ 2) (-t) hR_mem ht_mem]
    ext i j
    have h1 := (hderiv_entry i j).1
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at h1 ⊢
    have hmul : (w.U p * col.gram R t) i j =
        p.1 * (S * col.dgramR R t i j + -(t * S / R) * col.dgramt R t i j) := by
      rw [← hwg, ← h1, ← mul_assoc, mul_inv_cancel₀ hp1.ne', one_mul]
    rw [hmul, hp1_eq]
    have hRne : R ≠ 0 := hR_pos.ne'
    calc R * S * (S * col.dgramR R t i j + -(t * S / R) * col.dgramt R t i j)
        = S ^ 2 * R * col.dgramR R t i j + -t * S ^ 2 * col.dgramt R t i j := by
          field_simp [hRne]
      _ = S ^ 2 * R * col.dgramR R t i j + -t * (1 - t ^ 2) * col.dgramt R t i j := by
          rw [hS_sq]
  have hV_mul : w.V p * w.g p = col.Vcollar R t S * w.g p := by
    rw [hwg, Vcollar, Matrix.smul_mul, col.currentOp_mul_gram t 1 hR_mem ht_mem]
    ext i j
    have h2 := (hderiv_entry i j).2
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul] at h2 ⊢
    have hmul : (w.V p * col.gram R t) i j =
        p.1 * (t * col.dgramR R t i j + (1 - t ^ 2) / R * col.dgramt R t i j) := by
      rw [← hwg, ← h2, ← mul_assoc, mul_inv_cancel₀ hp1.ne', one_mul]
    rw [hmul, hp1_eq]
    have hRne : R ≠ 0 := hR_pos.ne'
    field_simp [hRne]
  have hinv : w.g p * (w.g p)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne)
  constructor
  · calc w.U p = w.U p * (w.g p * (w.g p)⁻¹) := by rw [hinv, Matrix.mul_one]
      _ = (w.U p * w.g p) * (w.g p)⁻¹ := by rw [Matrix.mul_assoc]
      _ = (col.Ucollar R t S * w.g p) * (w.g p)⁻¹ := by rw [hU_mul]
      _ = col.Ucollar R t S * (w.g p * (w.g p)⁻¹) := by rw [Matrix.mul_assoc]
      _ = col.Ucollar R t S := by rw [hinv, Matrix.mul_one]
  · calc w.V p = w.V p * (w.g p * (w.g p)⁻¹) := by rw [hinv, Matrix.mul_one]
      _ = (w.V p * w.g p) * (w.g p)⁻¹ := by rw [Matrix.mul_assoc]
      _ = (col.Vcollar R t S * w.g p) * (w.g p)⁻¹ := by rw [hV_mul]
      _ = col.Vcollar R t S * (w.g p * (w.g p)⁻¹) := by rw [Matrix.mul_assoc]
      _ = col.Vcollar R t S := by rw [hinv, Matrix.mul_one]

/-- **Main Theorem `(P3)` — Tightened discharge of `WeylBlackLens.Weyl.PolarBounds`**:
If a `Weyl` field `w` agrees with a `ResolvedDegenerateCollar` on the open collar
`{0 < p.1, rad 0 p < col.R₀}`, has continuous currents `(w.U, w.V)` along the smooth collar
boundary `{0 ≤ p.1, 0 < rad 0 p ≤ col.R₀, p.1 = 0 ∨ rad 0 p = col.R₀}`, and satisfies the
remainder bound on the exterior `col.R₀ < rad 0 p` only, then `w` satisfies the exact
`TruthMines.Results.WeylBlackLens.Weyl.PolarBounds w (horizonGenerator col.Ω) col.profile`
predicate across every full box `[0, C] × [-C, C]` (including `p.1 = 0, |p.2| ≤ col.R₀` and
`(0, 0)`). -/
theorem polarBounds_of_collar (col : ResolvedDegenerateCollar) (w : Weyl)
    (hcollar : ∀ p : Plane, 0 < p.1 → rad 0 p < col.R₀ →
      w.U p = col.Ucollar (rad 0 p) (cs 0 p) (sn 0 p) ∧
      w.V p = col.Vcollar (rad 0 p) (cs 0 p) (sn 0 p))
    (hcont_bdry : ∀ p : Plane, 0 ≤ p.1 → 0 < rad 0 p → rad 0 p ≤ col.R₀ →
      (p.1 = 0 ∨ rad 0 p = col.R₀) → ContinuousAt w.U p ∧ ContinuousAt w.V p)
    (hbound_rest : ∀ C : ℝ, ∃ M : ℝ, ∀ p : Plane,
      0 ≤ p.1 → p.1 ≤ C → |p.2| ≤ C → col.R₀ < rad 0 p →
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
  -- Helper: uniform collar bound on the open half-disk `{0 < p.1 ∧ rad 0 p < col.R₀}`.
  have hopen_bound : ∀ p : Plane, 0 < p.1 → rad 0 p < col.R₀ →
      let P := Matrix.vecMulVec (col.profile (cs 0 p)) col.generator
      ‖w.U p - (2 * p.1 ^ 2 / rad 0 p ^ 3) • P‖ ≤ MU ∧
      ‖w.V p - (2 * p.2 * p.1 / rad 0 p ^ 3) • P‖ ≤ MV := by
    intro p hp1_pos hrad_lt
    have hrad_le : rad 0 p ≤ col.R₀ := hrad_lt.le
    have hrad_pos : 0 < rad 0 p := by
      unfold rad
      apply Real.sqrt_pos.mpr
      nlinarith [sq_pos_of_pos hp1_pos, sq_nonneg (p.2 - 0)]
    have hrad_sq : rad 0 p ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      unfold rad; rw [sub_zero, Real.sq_sqrt (by positivity)]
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
      refine ⟨div_nonneg hp1_pos.le hrad_pos.le, ?_⟩
      rw [div_le_one hrad_pos]
      have hle : p.1 ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) :=
        calc p.1 = Real.sqrt (p.1 ^ 2) := (Real.sqrt_sq hp1_pos.le).symm
          _ ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg p.2])
      simpa [rad, sub_zero] using hle
    have hmem_K : (rad 0 p, cs 0 p, sn 0 p) ∈ Kset :=
      ⟨⟨hrad_pos.le, hrad_le⟩, hcs_mem, hsn_mem⟩
    obtain ⟨hUeq, hVeq⟩ := hcollar p hp1_pos hrad_lt
    have hUdec := col.currentOp_decomp (sn 0 p ^ 2) (-cs 0 p) ⟨hrad_pos, hrad_le⟩ hcs_mem
    have hVdec := col.currentOp_decomp (cs 0 p) 1 ⟨hrad_pos, hrad_le⟩ hcs_mem
    have hcoeffU : 2 * p.1 ^ 2 / rad 0 p ^ 3 = 2 * sn 0 p ^ 2 / rad 0 p := by
      unfold sn; field_simp [hrad_pos.ne']
    have hcoeffV : 2 * p.2 * p.1 / rad 0 p ^ 3 = sn 0 p * (2 * cs 0 p / rad 0 p) := by
      unfold sn cs; simp only [sub_zero]; field_simp [hrad_pos.ne']
    have hU_id : w.U p - (2 * p.1 ^ 2 / rad 0 p ^ 3) •
        Matrix.vecMulVec (col.profile (cs 0 p)) col.generator =
        col.EU (rad 0 p) (cs 0 p) (sn 0 p) := by
      rw [hUeq, Ucollar, hcoeffU]; exact hUdec
    have hV_id : w.V p - (2 * p.2 * p.1 / rad 0 p ^ 3) •
        Matrix.vecMulVec (col.profile (cs 0 p)) col.generator =
        sn 0 p • col.EV (rad 0 p) (cs 0 p) := by
      rw [hVeq, Vcollar, hcoeffV, mul_smul, ← smul_sub]
      exact congrArg (sn 0 p • ·) hVdec
    dsimp only
    rw [hU_id, hV_id]
    exact ⟨hMU (rad 0 p, cs 0 p, sn 0 p) hmem_K, hMV (rad 0 p, cs 0 p, sn 0 p) hmem_K⟩
  -- Helper: continuity of the polar residual expressions at any point with `rad 0 p > 0`.
  have hcont_resid : ∀ p : Plane, 0 < rad 0 p → ContinuousAt w.U p → ContinuousAt w.V p →
      ContinuousAt (fun q : Plane =>
        ‖w.U q - (2 * q.1 ^ 2 / rad 0 q ^ 3) •
          Matrix.vecMulVec (col.profile (cs 0 q)) col.generator‖) p ∧
      ContinuousAt (fun q : Plane =>
        ‖w.V q - (2 * q.2 * q.1 / rad 0 q ^ 3) •
          Matrix.vecMulVec (col.profile (cs 0 q)) col.generator‖) p := by
    intro p hrad_pos hUc hVc
    have hrad_cont : ContinuousAt (rad 0) p := by unfold rad; fun_prop
    have hcs_cont : ContinuousAt (cs 0) p := by
      unfold cs
      exact (continuousAt_snd.sub continuousAt_const).div hrad_cont hrad_pos.ne'
    have hprof_cont : ContinuousAt (fun q : Plane => col.profile (cs 0 q)) p :=
      col.profile_continuous.continuousAt.comp hcs_cont
    have hP_cont : ContinuousAt (fun q : Plane =>
        Matrix.vecMulVec (col.profile (cs 0 q)) col.generator) p :=
      continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j =>
        ((continuous_apply i).continuousAt.comp hprof_cont).mul continuousAt_const
    have hden : rad 0 p ^ 3 ≠ 0 := pow_ne_zero 3 hrad_pos.ne'
    have hcU : ContinuousAt (fun q : Plane => 2 * q.1 ^ 2 / rad 0 q ^ 3) p :=
      (continuousAt_const.mul (continuousAt_fst.pow 2)).div (hrad_cont.pow 3) hden
    have hcV : ContinuousAt (fun q : Plane => 2 * q.2 * q.1 / rad 0 q ^ 3) p :=
      ((continuousAt_const.mul continuousAt_snd).mul continuousAt_fst).div (hrad_cont.pow 3) hden
    exact ⟨(hUc.sub (hcU.smul hP_cont)).norm, (hVc.sub (hcV.smul hP_cont)).norm⟩
  intro C
  obtain ⟨Mrest, hMrest⟩ := hbound_rest C
  let M0 := max ‖w.U (0, 0)‖ ‖w.V (0, 0)‖
  refine ⟨max Mrest (max M0 (max MU MV)), fun p hp1 hp1C hp2C => ?_⟩
  by_cases hgt : col.R₀ < rad 0 p
  · obtain ⟨hu, hv⟩ := hMrest p hp1 hp1C hp2C hgt
    exact ⟨hu.trans (le_max_left _ _), hv.trans (le_max_left _ _)⟩
  · push Not at hgt
    by_cases hp0 : p = (0, 0)
    · subst hp0
      have hU0 : ‖w.U (0, 0) - (2 * (0 : ℝ) ^ 2 / rad 0 (0, 0) ^ 3) •
          Matrix.vecMulVec (col.profile (cs 0 (0, 0))) col.generator‖ ≤ M0 := by
        simp [M0]
      have hV0 : ‖w.V (0, 0) - (2 * (0 : ℝ) * 0 / rad 0 (0, 0) ^ 3) •
          Matrix.vecMulVec (col.profile (cs 0 (0, 0))) col.generator‖ ≤ M0 := by
        simp [M0]
      exact ⟨hU0.trans ((le_max_left _ _).trans (le_max_right _ _)),
             hV0.trans ((le_max_left _ _).trans (le_max_right _ _))⟩
    · have hrad_pos : 0 < rad 0 p := by
        unfold rad; rw [sub_zero]
        apply Real.sqrt_pos.mpr
        have hne : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
          by_contra h
          push Not at h
          exact hp0 (Prod.ext h.1 h.2)
        rcases hne with h1 | h2
        · linarith [sq_pos_of_ne_zero h1, sq_nonneg p.2]
        · linarith [sq_nonneg p.1, sq_pos_of_ne_zero h2]
      by_cases hint : 0 < p.1 ∧ rad 0 p < col.R₀
      · obtain ⟨hu, hv⟩ := hopen_bound p hint.1 hint.2
        exact ⟨hu.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
               hv.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩
      · -- Boundary of the closed half-disk (`p.1 = 0` or `rad 0 p = col.R₀`, with `rad 0 p > 0`).
        have hbdry : p.1 = 0 ∨ rad 0 p = col.R₀ := by
          rcases eq_or_lt_of_le hp1 with h1 | h1
          · exact Or.inl h1.symm
          · rcases eq_or_lt_of_le hgt with h2 | h2
            · exact Or.inr h2
            · exact absurd ⟨h1, h2⟩ hint
        obtain ⟨hUc, hVc⟩ := hcont_bdry p hp1 hrad_pos hgt hbdry
        obtain ⟨hRU, hRV⟩ := hcont_resid p hrad_pos hUc hVc
        -- Approach `p` from strictly inside `{0 < q.1 ∧ rad 0 q < col.R₀}` along a curve `q(τ)`.
        have hpass :
            ‖w.U p - (2 * p.1 ^ 2 / rad 0 p ^ 3) •
              Matrix.vecMulVec (col.profile (cs 0 p)) col.generator‖ ≤ MU ∧
            ‖w.V p - (2 * p.2 * p.1 / rad 0 p ^ 3) •
              Matrix.vecMulVec (col.profile (cs 0 p)) col.generator‖ ≤ MV := by
          rcases eq_or_lt_of_le hp1 with hp1_zero | hp1_pos
          · -- Smooth axis point `p = (0, x)` with `0 < |x| ≤ col.R₀`.
            have hx_ne : p.2 ≠ 0 := by
              intro h2; exact hp0 (Prod.ext hp1_zero.symm h2)
            let q : ℝ → Plane := fun τ => (τ * |p.2|, (1 - τ) * p.2)
            have hq_lim : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 p) := by
              have hc : Continuous q := (continuous_id.mul continuous_const).prodMk
                ((continuous_const.sub continuous_id).mul continuous_const)
              have hq0 : q 0 = p := Prod.ext (by simp [q, hp1_zero.symm]) (by simp [q])
              rw [← hq0]
              exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hq_in : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < (q τ).1 ∧ rad 0 (q τ) < col.R₀ := by
              filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with τ hτ
              refine ⟨mul_pos hτ.1 (abs_pos.mpr hx_ne), ?_⟩
              have hrad_p : rad 0 p = |p.2| := by
                unfold rad; rw [← hp1_zero, sub_zero, zero_pow (by norm_num), zero_add,
                  Real.sqrt_sq_eq_abs]
              have hsq_lt : (q τ).1 ^ 2 + ((q τ).2 - 0) ^ 2 < p.2 ^ 2 := by
                simp only [q, sub_zero, mul_pow, sq_abs]
                have hprod : 0 < τ * (1 - τ) := mul_pos hτ.1 (by linarith [hτ.2])
                nlinarith [sq_pos_of_ne_zero hx_ne]
              have hrad_lt : rad 0 (q τ) < |p.2| := by
                unfold rad
                calc Real.sqrt ((q τ).1 ^ 2 + ((q τ).2 - 0) ^ 2)
                    < Real.sqrt (p.2 ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsq_lt
                  _ = |p.2| := Real.sqrt_sq_eq_abs p.2
              exact hrad_lt.trans_le (hrad_p ▸ hgt)
            constructor
            · exact le_of_tendsto (hRU.tendsto.comp hq_lim)
                (hq_in.mono fun τ hτ => (hopen_bound (q τ) hτ.1 hτ.2).1)
            · exact le_of_tendsto (hRV.tendsto.comp hq_lim)
                (hq_in.mono fun τ hτ => (hopen_bound (q τ) hτ.1 hτ.2).2)
          · -- Interior collar circle `0 < p.1, rad 0 p = col.R₀`.
            let q : ℝ → Plane := fun τ => ((1 - τ) * p.1, (1 - τ) * p.2)
            have hq_lim : Tendsto q (𝓝[>] (0 : ℝ)) (𝓝 p) := by
              have hc : Continuous q := ((continuous_const.sub continuous_id).mul continuous_const).prodMk
                ((continuous_const.sub continuous_id).mul continuous_const)
              have hq0 : q 0 = p := Prod.ext (by simp [q]) (by simp [q])
              rw [← hq0]
              exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
            have hq_in : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < (q τ).1 ∧ rad 0 (q τ) < col.R₀ := by
              filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with τ hτ
              have h1τ : 0 < 1 - τ := by linarith [hτ.2]
              refine ⟨mul_pos h1τ hp1_pos, ?_⟩
              have hrad_q : rad 0 (q τ) = (1 - τ) * rad 0 p := by
                unfold rad; simp only [q, sub_zero, mul_pow, ← mul_add]
                rw [Real.sqrt_mul (sq_nonneg (1 - τ)), Real.sqrt_sq h1τ.le]
              rw [hrad_q]
              nlinarith [hτ.1, hrad_pos, hgt]
            constructor
            · exact le_of_tendsto (hRU.tendsto.comp hq_lim)
                (hq_in.mono fun τ hτ => (hopen_bound (q τ) hτ.1 hτ.2).1)
            · exact le_of_tendsto (hRV.tendsto.comp hq_lim)
                (hq_in.mono fun τ hτ => (hopen_bound (q τ) hτ.1 hτ.2).2)
        exact ⟨hpass.1.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
               hpass.2.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

/-- **Combined `(P3)` + Bridge 2(d) from `Weyl.Chart`**:
discharges `Weyl.PolarBounds` directly from `w.Chart S` (assuming no other singular endpoint in
`S` lies within distance `col.R₀` of `0`), `w.g = col.gram ∘ (rad 0, cs 0)` on the open collar
`{0 < p.1, rad 0 p < col.R₀}`, and `hbound_rest` solely on the exterior `col.R₀ < rad 0 p`. -/
theorem polarBounds_of_collar_chart (col : ResolvedDegenerateCollar) (w : Weyl) (S : Finset ℝ)
    (hchart : w.Chart S)
    (hS : ∀ x ∈ S, x = 0 ∨ col.R₀ < |x|)
    (hg : ∀ p : Plane, 0 < p.1 → rad 0 p < col.R₀ →
      w.g p = col.gram (rad 0 p) (cs 0 p))
    (hbound_rest : ∀ C : ℝ, ∃ M : ℝ, ∀ p : Plane,
      0 ≤ p.1 → p.1 ≤ C → |p.2| ≤ C → col.R₀ < rad 0 p →
      let P := Matrix.vecMulVec (col.profile (cs 0 p)) col.generator
      ‖w.U p - (2 * p.1 ^ 2 / rad 0 p ^ 3) • P‖ ≤ M ∧
      ‖w.V p - (2 * p.2 * p.1 / rad 0 p ^ 3) • P‖ ≤ M) :
    w.PolarBounds col.generator col.profile := by
  refine col.polarBounds_of_collar w
    (fun p hp1 hrad => col.collar_currents_eq_of_chart w hchart.gram hg hp1 hrad)
    (fun p hp1 hrad_pos hrad_le _ => ?_)
    hbound_rest
  have hsm : smoothPoint S p := by
    refine ⟨hp1, fun hp1_zero hp2S => ?_⟩
    have hrad_p : rad 0 p = |p.2| := by
      unfold rad; rw [hp1_zero, sub_zero, zero_pow (by norm_num), zero_add, Real.sqrt_sq_eq_abs]
    rcases hS p.2 hp2S with h0 | hgt
    · rw [h0, abs_zero] at hrad_p; linarith
    · rw [← hrad_p] at hgt; linarith
  exact ⟨(hchart.Ujet p hsm).continuousAt, (hchart.Vjet p hsm).continuousAt⟩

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
