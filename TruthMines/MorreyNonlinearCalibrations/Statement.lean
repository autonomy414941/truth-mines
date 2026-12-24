module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Morrey Quasiconvexity of Nonlinear Monotone Gradient-Projection Calibrations and Cayley-Convex Székelyhidi Separating Functions on `ℝ^{2×2}`

Early-feedback statement architecture and core `2 × 2` algebraic engine for
`morrey-two-by-two-quasiconvexity`.

## Summary of Main Results

1. **Planar `2 × 2` Determinant-Cancellation Positivity (`two_by_two_trace_mul_sub_cof_det_nonneg`,
   proved unconditionally below) vs. `3 × 3` Failure (`three_by_three_trace_mul_can_be_neg`,
   proved unconditionally below):**
   For all positive semidefinite `A, M ∈ Sym₊(2)` and symmetric `H ∈ Sym(2)`,
   `Tr(A H) Tr(M H) - ⟨A, cof M⟩ det H = Tr(A H M H) ≥ 0`, whereas in dimension `n = 3` there
   exist positive semidefinite diagonal `A, M ∈ Sym₊(3)` and `H ∈ Sym(3)` with
   `Tr(A H) Tr(M H) = -4 < 0`.
2. **Nonlinear Monotone Gradient-Projection Calibration (`nonlinear_monotone_projection_calibration`):**
   For every nonempty compact convex set `K ⊆ ℝ²`, every `p ∈ K`, every continuous monotone
   vector field `Φ : ℝ² → ℝ²` (`⟨Φ w₁ - Φ w₂, w₁ - w₂⟩ ≥ 0`, requiring neither symmetry of `DΦ`
   nor a scalar potential nor smoothness of `∂K`), and every smooth `ℤ²`-periodic scalar test
   function `φ : ℝ² → ℝ`, the `L²([0, 1]²)`-projection `ζ` onto `{ξ | p + Dξ ∈ K a.e.}` gives
   `w(x) = ⟨p, x⟩ + ζ(x)` with `Dw(x) ∈ Z_K(p + Dφ(x))` a.e. and
   `∫ x in [0, 1]², ⟨Φ (Dw x), (p + Dφ x) - Dw x⟩ ≥ 0`.
3. **Unconditional Morrey Quasiconvexity on `ℝ^{2×2}` (`morreyQuasiconvex_nonlinearRowCalibration`
   and `morreyQuasiconvex_szekelyhidiSeparating`):**
   Both the nonlinear monotone row-projection functional `L_{K, Φ} : ℝ^{2×2} → ℝ` and every
   Cayley-convex Székelyhidi separating function `L_Γ : ℝ^{2×2} → ℝ` (for a `c`-Lipschitz map
   `H : ℂ → ℂ`, `c < 1`, on a bounded Jordan domain `Ω ⊂ ℂ` whose row-Cayley image
   `K_Γ = {conj z + H z | z ∈ closure Ω}` is convex) are Morrey quasiconvex on `ℝ^{2×2}`.
4. **Sharpness of Convexity (`rowProjectionCalibration_fails_nonconvex`):**
   Convexity of `K` is sharp for Row-1 gradient projection calibration: there exist a compact
   contractible non-convex polygon `K ⊂ ℝ²`, `p ∈ interior K`, and a smooth `ℤ²`-periodic `φ`
   for which every measurable `ℤ²`-periodic gradient `Dw` taking values in `∂K ∪ {p + Dφ}` a.e.
   has strictly negative calibration integral.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Matrix
open scoped InnerProductSpace RealInnerProductSpace

namespace TruthMines.MorreyNonlinearCalibrations

/-- Planar Euclidean space `ℝ²` equipped with the standard `L²` inner product. -/
abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Real `2 × 2` matrices `ℝ^{2×2}`. -/
abbrev Mat2 : Type := Matrix (Fin 2) (Fin 2) ℝ

/-- The unit torus fundamental square `[0, 1]² ⊆ ℝ²`. -/
def unitSquare : Set R2 :=
  {x : R2 | ∀ i : Fin 2, x i ∈ Icc (0 : ℝ) 1}

/-- First row of a `2 × 2` matrix viewed in `ℝ²`. -/
def row1 (A : Mat2) : R2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun j => A 0 j)

/-- Second row of a `2 × 2` matrix viewed in `ℝ²`. -/
def row2 (A : Mat2) : R2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun j => A 1 j)

/-- Planar `2 × 2` determinant of two row vectors `u, v ∈ ℝ²`. -/
def det2 (u v : R2) : ℝ :=
  u 0 * v 1 - u 1 * v 0

/-- Spatial gradient `∇φ(x) ∈ ℝ²` of a scalar function `φ : ℝ² → ℝ`. -/
def gradScalar (φ : R2 → ℝ) (x : R2) : R2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun j =>
    fderiv ℝ φ x ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (Pi.single j 1))

/-- Spatial Jacobian matrix `Du(x) ∈ ℝ^{2×2}` of a planar map `u : ℝ² → ℝ²`. -/
def jacMap (u : R2 → R2) (x : R2) : Mat2 :=
  Matrix.of fun i j =>
    (fderiv ℝ u x ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (Pi.single j 1))) i

/-- `ℤ²`-periodicity of a map on `ℝ²`. -/
def IsZ2Periodic {α : Type*} (f : R2 → α) : Prop :=
  ∀ (x : R2) (k : Fin 2 → ℤ),
    f ((WithLp.equiv 2 (Fin 2 → ℝ)).symm (fun i => x i + (k i : ℝ))) = f x

/-- Morrey quasiconvexity on `ℝ^{2×2}` against smooth `ℤ²`-periodic test maps `u : ℝ² → ℝ²`. -/
def MorreyQuasiconvex (f : Mat2 → ℝ) : Prop :=
  ∀ (A : Mat2) (u : R2 → R2),
    ContDiff ℝ (⊤ : ℕ∞) u →
    IsZ2Periodic u →
    f A ≤ ∫ x in unitSquare, f (A + jacMap u x)

/-- Monotonicity of a planar vector field `Φ : ℝ² → ℝ²` on a subset `K ⊆ ℝ²`
(Minty–Browder condition `⟨Φ w₁ - Φ w₂, w₁ - w₂⟩ ≥ 0`). -/
def IsMonotoneOn (K : Set R2) (Φ : R2 → R2) : Prop :=
  ∀ ⦃w₁ : R2⦄, w₁ ∈ K → ∀ ⦃w₂ : R2⦄, w₂ ∈ K → 0 ≤ ⟪Φ w₁ - Φ w₂, w₁ - w₂⟫_ℝ

/-- Active maximization slice `Z_K(a₁)` of a set `K ⊆ ℝ²`: `K` when `a₁ ∈ K`, and `∂K` (`frontier K`)
otherwise. -/
def rowSliceSet (K : Set R2) (a₁ : R2) : Set R2 :=
  haveI := Classical.propDecidable (a₁ ∈ K)
  if a₁ ∈ K then K else frontier K

/-- Nonlinear monotone row-projection functional `L_{K, Φ} : ℝ^{2×2} → ℝ`:
`L_{K, Φ}(A) = sup_{w ∈ Z_K(A¹)} (det(w, A²) + ⟨Φ w, A¹ - w⟩)`. -/
def nonlinearRowCalibration (K : Set R2) (Φ : R2 → R2) (A : Mat2) : ℝ :=
  sSup ((fun w : R2 => det2 w (row2 A) + ⟪Φ w, row1 A - w⟫_ℝ) '' rowSliceSet K (row1 A))

/-- Complex identification `ℝ² ≃ ℂ`, `(x₀, x₁) ↦ x₀ + i x₁`, and conformal decomposition
`A_+ = (1/2) ((A₀₀ + A₁₁) + i (A₁₀ - A₀₁))`, `A_- = (1/2) ((A₀₀ - A₁₁) + i (A₁₀ + A₀₁))`. -/
def toComplex (v : R2) : ℂ :=
  ⟨v 0, v 1⟩

def ofComplex (z : ℂ) : R2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![z.re, z.im]

def conformalPlus (A : Mat2) : ℂ :=
  ⟨(A 0 0 + A 1 1) / 2, (A 1 0 - A 0 1) / 2⟩

def conformalMinus (A : Mat2) : ℂ :=
  ⟨(A 0 0 - A 1 1) / 2, (A 1 0 + A 0 1) / 2⟩

/-- Row-conformal Cayley transformation `w_H(z) = conj z + H(z) ∈ ℝ²` sending a complex curve or
domain `Ω ⊆ ℂ` and `1`-Lipschitz map `H : ℂ → ℂ` into the Row-1 plane `ℝ²`. -/
def cayleyRowMap (H : ℂ → ℂ) (z : ℂ) : R2 :=
  ofComplex (starRingEnd ℂ z + H z)

/-- Székelyhidi's conformal separating integrand at `(z, H(z)) ∈ ℂ × ℂ`:
`S_H(A, z) = det A + (|A_- - H(z)|^2 - |A_+ - z|^2)`
(Székelyhidi 2005; Faraco–Székelyhidi 2008; Guerra 2026, Eq. (3.1), plus the null Lagrangian
`det A = |A_+|^2 - |A_-|^2`). -/
def szekelyhidiIntegrand (H : ℂ → ℂ) (A : Mat2) (z : ℂ) : ℝ :=
  A.det + (‖conformalMinus A - H z‖ ^ 2 - ‖conformalPlus A - z‖ ^ 2)

/-- **Exact Row-Conformal Cayley Identity (Unconditionally Proved):**
Under the row-Cayley correspondence `w_H(z) = conj z + H(z)` and conjugate field
`ψ_H(z) = conj z - H(z)`, the row-projection calibration integrand
`det(w_H(z), A²) + ⟨ψ_H(z), A¹ - w_H(z)⟩` coincides identically on `ℝ^{2×2} × ℂ` with
Székelyhidi's conformal separating integrand `det A + (|A_- - H(z)|^2 - |A_+ - z|^2)`. -/
theorem szekelyhidiIntegrand_eq_rowCalibration (H : ℂ → ℂ) (A : Mat2) (z : ℂ) :
    szekelyhidiIntegrand H A z =
      det2 (cayleyRowMap H z) (row2 A) +
        ⟪ofComplex (starRingEnd ℂ z - H z), row1 A - cayleyRowMap H z⟫_ℝ := by
  simp [szekelyhidiIntegrand, Matrix.det_fin_two, conformalMinus, conformalPlus,
    cayleyRowMap, ofComplex, det2, row1, row2, Complex.sq_norm, Complex.normSq_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

/-! ## 1. Proved Core `2 × 2` Determinant-Cancellation Positivity vs. `3 × 3` Counterexample -/

/-- Cofactor inner product `⟨A, cof M⟩ = A₀₀ M₁₁ + A₁₁ M₀₀ - A₀₁ M₁₀ - A₁₀ M₀₁` on `2 × 2` matrices. -/
def cofactorPairing2 (A M : Mat2) : ℝ :=
  A 0 0 * M 1 1 + A 1 1 * M 0 0 - A 0 1 * M 1 0 - A 1 0 * M 0 1

/-- **Planar `2 × 2` Determinant-Cancellation Identity & Positivity (Unconditionally Proved):**
For any symmetric positive semidefinite `2 × 2` matrices `A` and `M` (`A₀₀, A₁₁ ≥ 0`,
`det A ≥ 0`, `M₀₀, M₁₁ ≥ 0`, `det M ≥ 0`) and any symmetric `2 × 2` Hessian matrix `H`,
`Tr(A H) Tr(M H) - ⟨A, cof M⟩ det H = Tr(A H M H) ≥ 0`.
This `2 × 2` cancellation removes the variable-coefficient Jacobian term
`⟨D²V_ε(Dw), cof M(Dw)⟩ det(D²ζ)` via torus pullback degree zero without differentiating `M(Dw)`. -/
theorem two_by_two_trace_mul_sub_cof_det_nonneg
    (A M H : Mat2)
    (hAsym : A.IsSymm) (hMsym : M.IsSymm) (hHsym : H.IsSymm)
    (hA0 : 0 ≤ A 0 0) (hA1 : 0 ≤ A 1 1) (hAdet : 0 ≤ A.det)
    (hM0 : 0 ≤ M 0 0) (hM1 : 0 ≤ M 1 1) (hMdet : 0 ≤ M.det) :
    0 ≤ (A * H).trace * (M * H).trace - cofactorPairing2 A M * H.det := by
  have hA10 : A 1 0 = A 0 1 := by simpa [Matrix.IsSymm, Matrix.transpose_apply] using congr_fun (congr_fun hAsym 0) 1
  have hM10 : M 1 0 = M 0 1 := by simpa [Matrix.IsSymm, Matrix.transpose_apply] using congr_fun (congr_fun hMsym 0) 1
  have hH10 : H 1 0 = H 0 1 := by simpa [Matrix.IsSymm, Matrix.transpose_apply] using congr_fun (congr_fun hHsym 0) 1
  have hAd : 0 ≤ A 0 0 * A 1 1 - A 0 1 ^ 2 := by
    simpa [Matrix.det_fin_two, hA10, sq] using hAdet
  have hMd : 0 ≤ M 0 0 * M 1 1 - M 0 1 ^ 2 := by
    simpa [Matrix.det_fin_two, hM10, sq] using hMdet
  set a := A 0 0; set b := A 0 1; set c := A 1 1
  set m := M 0 0; set n := M 0 1; set p := M 1 1
  set x := H 0 0; set z := H 0 1; set y := H 1 1
  have hexp :
      (A * H).trace * (M * H).trace - cofactorPairing2 A M * H.det =
        (a * x + 2 * b * z + c * y) * (m * x + 2 * n * z + p * y) -
          (a * p + c * m - 2 * b * n) * (x * y - z ^ 2) := by
    simp [Matrix.trace, Fin.sum_univ_two, Matrix.mul_apply, cofactorPairing2,
      Matrix.det_fin_two, hA10, hM10, hH10]
    ring
  rw [hexp]
  set Q : ℝ := (a * x + 2 * b * z + c * y) * (m * x + 2 * n * z + p * y) -
    (a * p + c * m - 2 * b * n) * (x * y - z ^ 2)
  by_cases ha : a = 0
  · have hb0 : b = 0 := by nlinarith [sq_nonneg b]
    by_cases hm : m = 0
    · have hn0 : n = 0 := by nlinarith [sq_nonneg n]
      have hQ0 : Q = c * p * y ^ 2 := by simp [Q, ha, hb0, hm, hn0]; ring
      rw [hQ0]
      positivity
    · have hm_pos : 0 < m := lt_of_le_of_ne hM0 (Ne.symm hm)
      have hQm : m * Q = c * ((m * z + n * y) ^ 2 + (m * p - n ^ 2) * y ^ 2) := by
        simp [Q, ha, hb0]; ring
      have hRHS : 0 ≤ m * Q := by
        rw [hQm]
        exact mul_nonneg hA1 (add_nonneg (sq_nonneg _) (mul_nonneg hMd (sq_nonneg _)))
      exact nonneg_of_mul_nonneg_right hRHS hm_pos
  · have ha_pos : 0 < a := lt_of_le_of_ne hA0 (Ne.symm ha)
    by_cases hm : m = 0
    · have hn0 : n = 0 := by nlinarith [sq_nonneg n]
      have hQa : a * Q = p * ((a * z + b * y) ^ 2 + (a * c - b ^ 2) * y ^ 2) := by
        simp [Q, hm, hn0]; ring
      have hRHS : 0 ≤ a * Q := by
        rw [hQa]
        exact mul_nonneg hM1 (add_nonneg (sq_nonneg _) (mul_nonneg hAd (sq_nonneg _)))
      exact nonneg_of_mul_nonneg_right hRHS ha_pos
    · have hm_pos : 0 < m := lt_of_le_of_ne hM0 (Ne.symm hm)
      have hQam :
          a * m * Q =
            (a * m * x + a * n * z + b * m * z + b * n * y) ^ 2 +
              (m * p - n ^ 2) * (a * z + b * y) ^ 2 +
              (a * c - b ^ 2) * (m * z + n * y) ^ 2 +
              (a * c - b ^ 2) * (m * p - n ^ 2) * y ^ 2 := by
        simp [Q]; ring
      have hRHS : 0 ≤ (a * m) * Q := by
        rw [hQam]
        positivity
      exact nonneg_of_mul_nonneg_right hRHS (mul_pos ha_pos hm_pos)

/-- **Dimension `n = 3` Failure Witness (Unconditionally Proved):**
In dimension `n = 3`, `Tr(A H) Tr(M H)` can be strictly negative (`-4 < 0`) for positive
semidefinite diagonal matrices `A = diag(1, 1, 0) ⪰ 0`, `M = diag(0, 1, 1) ⪰ 0`, and
`H = diag(3, -2, -2) ∈ Sym(3)`. -/
theorem three_by_three_trace_mul_can_be_neg :
    ∃ (A M H : Matrix (Fin 3) (Fin 3) ℝ),
      A.IsSymm ∧ (∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v (A.mulVec v)) ∧
      M.IsSymm ∧ (∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v (M.mulVec v)) ∧
      H.IsSymm ∧ (A * H).trace * (M * H).trace < 0 := by
  refine ⟨Matrix.diagonal ![1, 1, 0], Matrix.diagonal ![0, 1, 1], Matrix.diagonal ![3, -2, -2],
    Matrix.isSymm_diagonal _, ?_, Matrix.isSymm_diagonal _, ?_, Matrix.isSymm_diagonal _, ?_⟩
  · intro v; simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]; nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
  · intro v; simp [dotProduct, Matrix.mulVec_diagonal, Fin.sum_univ_three]; nlinarith [sq_nonneg (v 1), sq_nonneg (v 2)]
  · simp [Matrix.diagonal_mul_diagonal, Matrix.trace, Fin.sum_univ_three]
    norm_num

/-! ## 2. Target Theorems for Full Lean 4 Formalization (Planned Proof Architecture) -/

/-- **Target Theorem A (Nonlinear Monotone Gradient-Projection Calibration on `𝕋²`):**
For every nonempty compact convex set `K ⊆ ℝ²`, every `p ∈ K`, every continuous monotone field
`Φ : ℝ² → ℝ²`, and every smooth `ℤ²`-periodic `φ : ℝ² → ℝ`, there exists a `ℤ²`-periodic
Lipschitz potential `ζ : ℝ² → ℝ` (realized by the unique `L²([0, 1]²)`-projection onto
`{ξ | p + ∇ξ ∈ K a.e.}`) such that `Dw(x) := p + ∇ζ(x) ∈ rowSliceSet K (p + ∇φ(x))` a.e. on
`[0, 1]²` and `∫ x in [0, 1]², ⟨Φ (Dw x), (p + ∇φ x) - Dw x⟩ ≥ 0`. -/
theorem nonlinear_monotone_projection_calibration
    (K : Set R2) (hK_ne : K.Nonempty) (hK_cpct : IsCompact K) (hK_conv : Convex ℝ K)
    (p : R2) (hp : p ∈ K)
    (Φ : R2 → R2) (hΦ_cont : Continuous Φ) (hΦ_mono : IsMonotoneOn K Φ)
    (φ : R2 → ℝ) (hφ_smooth : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_per : IsZ2Periodic φ) :
    ∃ ζ : R2 → ℝ,
      IsZ2Periodic ζ ∧
      (∀ᵐ x ∂(volume.restrict unitSquare),
        p + gradScalar ζ x ∈ rowSliceSet K (p + gradScalar φ x)) ∧
      0 ≤ ∫ x in unitSquare,
        ⟪Φ (p + gradScalar ζ x), (p + gradScalar φ x) - (p + gradScalar ζ x)⟫_ℝ := by
  sorry

/-- **Target Theorem B (Unconditional Morrey Quasiconvexity of `L_{K, Φ}` on `ℝ^{2×2}`):**
For every nonempty compact convex set `K ⊆ ℝ²` and every continuous monotone vector field
`Φ : ℝ² → ℝ²`, the nonlinear row-projection functional `L_{K, Φ} : ℝ^{2×2} → ℝ` is Morrey
quasiconvex on `ℝ^{2×2}`. -/
theorem morreyQuasiconvex_nonlinearRowCalibration
    (K : Set R2) (hK_ne : K.Nonempty) (hK_cpct : IsCompact K) (hK_conv : Convex ℝ K)
    (Φ : R2 → R2) (hΦ_cont : Continuous Φ) (hΦ_mono : IsMonotoneOn K Φ) :
    MorreyQuasiconvex (nonlinearRowCalibration K Φ) := by
  sorry

/-- **Target Theorem C (Cayley-Convex Székelyhidi Separating Functions on `ℝ^{2×2}`):**
Let `Ω ⊂ ℂ` be a bounded nonempty open domain and `H : ℂ → ℂ` be `c`-Lipschitz with `c < 1` such
that the row-Cayley image `K_Γ = cayleyRowMap H '' closure Ω ⊆ ℝ²` is convex. Then `cayleyRowMap H`
is a homeomorphism onto `K_Γ`, the induced conjugate field
`Φ_H (w_H(z)) = conj z - H(z)` is continuous and strictly monotone on `K_Γ`, and the resulting
Székelyhidi separating functional `nonlinearRowCalibration K_Γ Φ_H` is Morrey quasiconvex on
`ℝ^{2×2}`. -/
theorem morreyQuasiconvex_cayleyConvex_szekelyhidi
    (Ω : Set ℂ) (hΩ_ne : Ω.Nonempty) (hΩ_bdd : Bornology.IsBounded Ω)
    (c : NNReal) (hc : (c : ℝ) < 1) (H : ℂ → ℂ) (hH : LipschitzWith c H)
    (hK_conv : Convex ℝ (cayleyRowMap H '' closure Ω)) :
    ∃ Φ_H : R2 → R2,
      Continuous Φ_H ∧
      IsMonotoneOn (cayleyRowMap H '' closure Ω) Φ_H ∧
      (∀ z ∈ closure Ω, Φ_H (cayleyRowMap H z) = ofComplex (starRingEnd ℂ z - H z)) ∧
      MorreyQuasiconvex (nonlinearRowCalibration (cayleyRowMap H '' closure Ω) Φ_H) := by
  sorry

/-- **Target Theorem D (Sharpness of Convexity for Row-1 Gradient Projection Calibration):**
There exist a compact contractible non-convex polygon `K ⊂ ℝ²`, an interior basepoint
`p ∈ interior K`, and a smooth `ℤ²`-periodic test function `φ : ℝ² → ℝ` (`p + ∇φ ∉ K` on a set
of positive measure) such that no measurable `ℤ²`-periodic gradient field `p + ∇ζ` valued a.e. in
`rowSliceSet K (p + ∇φ)` satisfies `0 ≤ ∫ x in [0, 1]², ⟨p + ∇ζ(x), (p + ∇φ(x)) - (p + ∇ζ(x))⟩`. -/
theorem rowProjectionCalibration_fails_nonconvex :
    ∃ (K : Set R2) (p : R2) (φ : R2 → ℝ),
      K.Nonempty ∧ IsCompact K ∧ ¬ Convex ℝ K ∧ p ∈ interior K ∧
      ContDiff ℝ (⊤ : ℕ∞) φ ∧ IsZ2Periodic φ ∧
      ∀ ζ : R2 → ℝ, IsZ2Periodic ζ → Differentiable ℝ ζ →
        (∀ᵐ x ∂(volume.restrict unitSquare),
          p + gradScalar ζ x ∈ rowSliceSet K (p + gradScalar φ x)) →
        ∫ x in unitSquare,
          ⟪p + gradScalar ζ x, (p + gradScalar φ x) - (p + gradScalar ζ x)⟫_ℝ < 0 := by
  sorry

end TruthMines.MorreyNonlinearCalibrations
