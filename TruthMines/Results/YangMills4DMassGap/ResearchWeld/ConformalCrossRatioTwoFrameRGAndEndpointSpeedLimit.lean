module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic

@[expose] public section

/-!
# Conformal Cross-Ratio 4-Cycle Algebra, Tangent-Subtracted Two-Frame RG Mixing Cancellation, and Convex Secant Endpoint Speed-Limit

This module resolves three coupled structural problems spanning the continuum non-Wick four-point
construction (`Piece 3`) and finite-stopping-coupling exclusion (`Piece 2`) in four-dimensional
Euclidean Yang–Mills theory:

1. **All-Dimension Householder 4-Cycle Cross-Ratio Law, Multi-Cycle Sub-Threshold Positivity, &
   Unconditional 4D Ball Non-Wick Kernel Floor**:
   - Proves for every dimension `d ≥ 1` and every non-degenerate 4-point cycle `x₀, x₁, x₂, x₃ ∈ ℝ^d`
     that the 4-reflection operator `P = I_{x₀-x₁} I_{x₁-x₂} I_{x₂-x₃} I_{x₃-x₀}` satisfies the
     universal Ptolemy cross-ratio trace identities
     `Tr(P) = (d - 4) + 4 u²` and `Tr(P²) = (d - 4) + 16 u⁴ - 16 u² + 4`, where
     `u = (B² - A² - C²) / (2 A C)` (`A = d₀₁ d₂₃`, `B = d₀₂ d₁₃`, `C = d₀₃ d₁₂`).
   - Specializes to `d = 4` to obtain the exact conformal cross-ratio exterior-square trace law
     `Tr(Λ² P) = (Tr(P)² - Tr(P²)) / 2 = 8 u² - 2`, while showing that the collinear exterior-square
     value `Tr(Λ² P) = 6` (`u² = 1`) characterizes `d = 4` uniquely among `d ≥ 1`.
   - Reduces the full 3-cycle 4D Wick kernel `𝒦₄ = T₀₁₂₃/(AC)⁴ + T₀₁₃₂/(AB)⁴ + T₀₂₁₃/(BC)⁴` to the
     exact 2-variable rational function `H(x, u)` (`x = A/C + C/A ≥ 2`), establishes the universal
     `u ≥ 1/2` floor `𝒦₄ ≥ 8 / (3 (A C)³ B²)`, proves **multi-cycle positivity strictly below the
     single-cycle threshold** (`u ∈ [23/50, 1/2)`, `x ∈ [2, 4]`, where `T₀₁₂₃ < 0` yet `𝒦₄ > 0`),
     exhibits an explicit 4D point configuration at `α / β = 49 / 10 < 4.9838` with `T₀₁₂₃ < 0` and
     `𝒦₄ > 0`, and proves unconditionally in `ℝ⁴` (without planar reduction or floating-point
     intervals) that every configuration in the four collinear balls `‖w_j‖₂ ≤ t ≤ 7 / 40`
     (`α / β ≥ 40 / 7`) satisfies `u > 1/2`, `T₀₁₂₃ > 0`, and `𝒦₄ ≥ 8 / (3 (A C)³ B²) > 0`.

2. **Tangent-Subtracted Two-Frame RG `O(b_m⁻²)` Mixing Cancellation, Running-Coupling Summability
   Dichotomy, & 4-Point Law of Total Cumulance**:
   - Proves that unsubtracted two-frame RG coordinates suffer an unavoidable `Θ(b_m⁻¹ |Δv_m|)`
     marginal-to-irrelevant Lipschitz mixing whenever the classical tangent `τ₀ ≠ 0`, whereas passing
     to the classical-manifold tangent-subtracted coordinate `u_m = (τ₀ / (1 - lam_irr)) v_m + b_m y_m`
     cancels the `O(b_m⁻¹)` tangent identically and upgrades the two-frame coupling to `O(b_m⁻² |Δv_m|)`.
   - Proves closed-form coupled two-frame geometric contraction in both the non-resonant (`Λ ≠ μ`)
     and resonant (`Λ = μ`) regimes, the affine 1-loop running summability dichotomy
     (`∑_{m=0}^M b_m⁻¹ ≥ c⁻¹ log(1 + c(M+1)/B) → +∞` vs. `∑_{m=0}^M b_m⁻² ≤ B⁻² + (c B)⁻¹`), the
     exact 15-term 5-partition **4-Point Law of Total Cumulance**, and both the absolute and
     `1/T`-free relative coupling thresholds for `r¹⁶ B⁴ G₄ ≥ T / 2 > 0`.

3. **Derivative-Free Convex Secant Speed-Limit, `2×`-Sharp Curvature Bound, Unified `0.127`
   Finite-Endpoint Exclusion Criterion, Zero-Mode Variance Dichotomy, & Local DLR/RP SDP Floor**:
   - Proves a derivative-free convex secant speed-limit inequality for arbitrary convex free-energy
     pairs `(A, B)` with `α = A - B ≥ 0`, yielding a factor-of-2 sharper bounded-curvature estimate
     `(1 + k)/2 · M₂ δ²`, machine-checks the `0.127` unified endpoint exclusion threshold and the
     `0.00120 / L⁴` single-box certification step, proves the two-sided zero-mode variance vs.
     latent-heat equivalence (including the `e^{-2 R |s|}` tilted-measure variance bound), and
     proves the `2 |α_L'(β)| / L⁴` lower floor for any hypercubic-symmetric convex local DLR/RP
     enclosure.
-/

namespace TruthMines.Results.YangMills4DMassGap.ResearchWeld.ConformalCrossRatioRGSpeedLimit

open scoped BigOperators Matrix
open Finset Filter Topology

/-! ## Section 1: All-Dimension Householder 4-Cycle Cross-Ratio Law & 4D Non-Wick Kernel Positivity -/

/-- Euclidean inner product on `Fin d → ℝ`. -/
public def euclidDot {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, u i * v i

/-- Squared Euclidean norm on `Fin d → ℝ`. -/
public def euclidNormSq {d : ℕ} (v : Fin d → ℝ) : ℝ :=
  euclidDot v v

/-- Squared Euclidean distance between `x, y : Fin d → ℝ`. -/
public def euclidDistSq {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  euclidNormSq (fun i => x i - y i)

/-- Euclidean distance between `x, y : Fin d → ℝ`. -/
public noncomputable def euclidDist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  Real.sqrt (euclidDistSq x y)

/-- Householder reflection matrix `I_v = I_d - (2 / ‖v‖²) v vᵀ` on `Fin d → ℝ`. -/
public noncomputable def householderMat {d : ℕ} (v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - ((2 / euclidNormSq v) • Matrix.of (fun i j => v i * v j))

/-- Four-cycle Householder product `P(x₀, x₁, x₂, x₃) = I_{x₀-x₁} I_{x₁-x₂} I_{x₂-x₃} I_{x₃-x₀}`. -/
public noncomputable def householderFourCycle {d : ℕ} (x0 x1 x2 x3 : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  householderMat (fun i => x0 i - x1 i) *
    householderMat (fun i => x1 i - x2 i) *
    householderMat (fun i => x2 i - x3 i) *
    householderMat (fun i => x3 i - x0 i)

/-- Exterior-square trace functional `Tr(Λ² P) = ((Tr P)² - Tr(P²)) / 2`. -/
public noncomputable def exteriorSquareTrace {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (P.trace ^ 2 - (P * P).trace) / 2

/-- Squared conformal cross-ratio parameter `u² = (B² - A² - C²)² / (4 A² C²)`. -/
public noncomputable def crossRatioSq {d : ℕ} (x0 x1 x2 x3 : Fin d → ℝ) : ℝ :=
  let A2 := euclidDistSq x0 x1 * euclidDistSq x2 x3
  let B2 := euclidDistSq x0 x2 * euclidDistSq x1 x3
  let C2 := euclidDistSq x0 x3 * euclidDistSq x1 x2
  (B2 - A2 - C2) ^ 2 / (4 * A2 * C2)

/-- Full 3-cycle 4D Maxwell / tree-level Yang–Mills Wick kernel
`𝒦₄(x₀, x₁, x₂, x₃) = T₀₁₂₃/(AC)⁴ + T₀₁₃₂/(AB)⁴ + T₀₂₁₃/(BC)⁴`. -/
public noncomputable def threeCycleWickKernel4D (x0 x1 x2 x3 : Fin 4 → ℝ) : ℝ :=
  let A2 := euclidDistSq x0 x1 * euclidDistSq x2 x3
  let B2 := euclidDistSq x0 x2 * euclidDistSq x1 x3
  let C2 := euclidDistSq x0 x3 * euclidDistSq x1 x2
  let T0123 := 8 * crossRatioSq x0 x1 x2 x3 - 2
  let T0132 := 8 * crossRatioSq x0 x1 x3 x2 - 2
  let T0213 := 8 * crossRatioSq x0 x2 x1 x3 - 2
  T0123 / (A2 ^ 2 * C2 ^ 2) + T0132 / (A2 ^ 2 * B2 ^ 2) + T0213 / (B2 ^ 2 * C2 ^ 2)

/-- Denominator-cleared `3 × 3` polynomial 4-reflection trace identity:
for arbitrary reals `n₁, n₂, n₃, g₁₂, g₂₃, g₁₃` with `n₄ = n₁ + n₂ + n₃ + 2(g₁₂ + g₂₃ + g₁₃)`,
the product `N = N₁ N₂ N₃ N₄` of the four denominator-cleared `3 × 3` Gram reflections satisfies
`Tr(N) = (B² - A² - C²)² - n₁ n₂ n₃ n₄` and `Tr(N²) = Tr(N)² - 2 (n₁ n₂ n₃ n₄) Tr(N)`. -/
public theorem gram_polynomial_four_reflection_trace_identities
    (n1 n2 n3 g12 g23 g13 : ℝ) :
    let n4 := n1 + n2 + n3 + 2 * (g12 + g23 + g13)
    let G : Matrix (Fin 3) (Fin 3) ℝ := !![n1, g12, g13; g12, n2, g23; g13, g23, n3]
    let J1 : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 0; 0, 0, 0; 0, 0, 0]
    let J2 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 2, 0; 0, 0, 0]
    let J3 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 0; 0, 0, 2]
    let J4 : Matrix (Fin 3) (Fin 3) ℝ := !![2, 2, 2; 2, 2, 2; 2, 2, 2]
    let N1 : Matrix (Fin 3) (Fin 3) ℝ := n1 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - J1 * G
    let N2 : Matrix (Fin 3) (Fin 3) ℝ := n2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - J2 * G
    let N3 : Matrix (Fin 3) (Fin 3) ℝ := n3 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - J3 * G
    let N4 : Matrix (Fin 3) (Fin 3) ℝ := n4 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - J4 * G
    let N := N1 * N2 * N3 * N4
    let A2 := n1 * n3
    let C2 := n4 * n2
    let B2 := (n1 + n2 + 2 * g12) * (n2 + n3 + 2 * g23)
    N.trace = (B2 - A2 - C2) ^ 2 - n1 * n2 * n3 * n4 ∧
      (N * N).trace = N.trace ^ 2 - 2 * (n1 * n2 * n3 * n4) * N.trace := by
  dsimp only
  constructor
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
    norm_num
    ring
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul]
    norm_num
    ring

/-- All-dimension Householder 4-cycle Ptolemy cross-ratio theorem:
for every Euclidean dimension `d` and any `x₀, x₁, x₂, x₃ ∈ ℝ^d` with nonzero cyclic edge lengths,
`P = I_{x₀-x₁} I_{x₁-x₂} I_{x₂-x₃} I_{x₃-x₀}` satisfies
`Tr(P) = (d - 4) + 4 u²` and `Tr(P²) = (d - 4) + 16 u⁴ - 16 u² + 4`. -/
public theorem householder_four_cycle_trace_all_dim {d : ℕ}
    (x0 x1 x2 x3 : Fin d → ℝ)
    (h01 : euclidDistSq x0 x1 ≠ 0) (h12 : euclidDistSq x1 x2 ≠ 0)
    (h23 : euclidDistSq x2 x3 ≠ 0) (h30 : euclidDistSq x3 x0 ≠ 0) :
    let P := householderFourCycle x0 x1 x2 x3
    let u2 := crossRatioSq x0 x1 x2 x3
    P.trace = ((d : ℝ) - 4) + 4 * u2 ∧
      (P * P).trace = ((d : ℝ) - 4) + 16 * u2 ^ 2 - 16 * u2 + 4 := by
  dsimp only
  let v1 : Fin d → ℝ := fun i => x0 i - x1 i
  let v2 : Fin d → ℝ := fun i => x1 i - x2 i
  let v3 : Fin d → ℝ := fun i => x2 i - x3 i
  let v4 : Fin d → ℝ := fun i => x3 i - x0 i
  let n1 := euclidNormSq v1
  let n2 := euclidNormSq v2
  let n3 := euclidNormSq v3
  let n4 := euclidNormSq v4
  have hn1 : n1 ≠ 0 := h01
  have hn2 : n2 ≠ 0 := h12
  have hn3 : n3 ≠ 0 := h23
  have hn4 : n4 ≠ 0 := h30
  let g12 := euclidDot v1 v2
  let g23 := euclidDot v2 v3
  let g13 := euclidDot v1 v3
  have hn4_eq : n4 = n1 + n2 + n3 + 2 * (g12 + g23 + g13) := by
    dsimp [n4, n1, n2, n3, g12, g23, g13, euclidNormSq, euclidDot, v1, v2, v3, v4]
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hd03_sym : euclidDistSq x0 x3 = n4 := by
    dsimp [euclidDistSq, n4, euclidNormSq, euclidDot, v4]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hd02_eq : euclidDistSq x0 x2 = n1 + n2 + 2 * g12 := by
    dsimp [euclidDistSq, n1, n2, g12, euclidNormSq, euclidDot, v1, v2]
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  have hd13_eq : euclidDistSq x1 x3 = n2 + n3 + 2 * g23 := by
    dsimp [euclidDistSq, n2, n3, g23, euclidNormSq, euclidDot, v2, v3]
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => by ring)
  let V : Matrix (Fin d) (Fin 3) ℝ := fun i c =>
    match c with
    | 0 => v1 i
    | 1 => v2 i
    | 2 => v3 i
  let G : Matrix (Fin 3) (Fin 3) ℝ := !![n1, g12, g13; g12, n2, g23; g13, g23, n3]
  have hVtV : Vᵀ * V = G := by
    ext a b
    change (∑ i : Fin d, V i a * V i b) = G a b
    fin_cases a <;> fin_cases b <;>
    · simp only [V, G, n1, n2, n3, g12, g23, g13,
        euclidNormSq, euclidDot, Matrix.of_apply, Matrix.cons_val']
      refine Finset.sum_congr rfl (fun i _ => by ring)
  let J1 : Matrix (Fin 3) (Fin 3) ℝ := !![2, 0, 0; 0, 0, 0; 0, 0, 0]
  let J2 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 2, 0; 0, 0, 0]
  let J3 : Matrix (Fin 3) (Fin 3) ℝ := !![0, 0, 0; 0, 0, 0; 0, 0, 2]
  let J4 : Matrix (Fin 3) (Fin 3) ℝ := !![2, 2, 2; 2, 2, 2; 2, 2, 2]
  let E1 : Matrix (Fin 3) (Fin 3) ℝ := (1 / n1) • J1
  let E2 : Matrix (Fin 3) (Fin 3) ℝ := (1 / n2) • J2
  let E3 : Matrix (Fin 3) (Fin 3) ℝ := (1 / n3) • J3
  let E4 : Matrix (Fin 3) (Fin 3) ℝ := (1 / n4) • J4
  have hI1 : householderMat v1 = 1 - V * E1 * Vᵀ := by
    ext i j
    change householderMat v1 i j =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j - ∑ a : Fin 3, (∑ b : Fin 3, V i b * E1 b a) * V j a
    simp only [Fin.sum_univ_three, householderMat, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, Fin.isValue, E1, J1, V, n1, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    norm_num
    ring
  have hI2 : householderMat v2 = 1 - V * E2 * Vᵀ := by
    ext i j
    change householderMat v2 i j =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j - ∑ a : Fin 3, (∑ b : Fin 3, V i b * E2 b a) * V j a
    simp only [Fin.sum_univ_three, householderMat, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, Fin.isValue, E2, J2, V, n2, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    norm_num
    ring
  have hI3 : householderMat v3 = 1 - V * E3 * Vᵀ := by
    ext i j
    change householderMat v3 i j =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j - ∑ a : Fin 3, (∑ b : Fin 3, V i b * E3 b a) * V j a
    simp only [Fin.sum_univ_three, householderMat, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, Fin.isValue, E3, J3, V, n3, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
    norm_num
    ring
  have hI4 : householderMat v4 = 1 - V * E4 * Vᵀ := by
    ext i j
    have hv4 : ∀ k, v4 k = -(v1 k + v2 k + v3 k) := fun k => by dsimp [v1, v2, v3, v4]; ring
    change householderMat v4 i j =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j - ∑ a : Fin 3, (∑ b : Fin 3, V i b * E4 b a) * V j a
    simp only [Fin.sum_univ_three, householderMat, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.of_apply, Fin.isValue, E4, J4, V, n4, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, hv4]
    norm_num
    ring
  have h_step : ∀ (S E : Matrix (Fin 3) (Fin 3) ℝ),
      (1 + V * S * Vᵀ) * (1 - V * E * Vᵀ) =
        1 + V * (S - E - S * G * E) * Vᵀ := by
    intro S E
    have hmid : (V * S * Vᵀ) * (V * E * Vᵀ) = V * (S * G * E) * Vᵀ := by
      calc
        (V * S * Vᵀ) * (V * E * Vᵀ)
            = V * (S * (Vᵀ * V) * E) * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = V * (S * G * E) * Vᵀ := by rw [hVtV]
    simp only [mul_sub, add_mul, one_mul, mul_one, hmid, Matrix.mul_sub, Matrix.sub_mul]
    abel
  let S1 : Matrix (Fin 3) (Fin 3) ℝ := -E1
  let S2 : Matrix (Fin 3) (Fin 3) ℝ := S1 - E2 - S1 * G * E2
  let S3 : Matrix (Fin 3) (Fin 3) ℝ := S2 - E3 - S2 * G * E3
  let S4 : Matrix (Fin 3) (Fin 3) ℝ := S3 - E4 - S3 * G * E4
  have hP_form : householderFourCycle x0 x1 x2 x3 = 1 + V * S4 * Vᵀ := by
    unfold householderFourCycle
    change householderMat v1 * householderMat v2 * householderMat v3 * householderMat v4 = _
    rw [hI1, hI2, hI3, hI4]
    have h0 : (1 - V * E1 * Vᵀ : Matrix (Fin d) (Fin d) ℝ) = 1 + V * S1 * Vᵀ := by
      dsimp [S1]; simp [sub_eq_add_neg]
    rw [h0, h_step S1 E2, h_step S2 E3, h_step S3 E4]
  have h_tr_intertwine : ∀ (M : Matrix (Fin 3) (Fin 3) ℝ),
      (V * M * Vᵀ).trace = (M * G).trace := by
    intro M
    calc
      (V * M * Vᵀ).trace
          = (Vᵀ * (V * M)).trace := Matrix.trace_mul_comm (V * M) Vᵀ
      _ = ((Vᵀ * V) * M).trace := by rw [Matrix.mul_assoc]
      _ = (G * M).trace := by rw [hVtV]
      _ = (M * G).trace := Matrix.trace_mul_comm G M
  let R1 : Matrix (Fin 3) (Fin 3) ℝ := 1 - E1 * G
  let R2 : Matrix (Fin 3) (Fin 3) ℝ := 1 - E2 * G
  let R3 : Matrix (Fin 3) (Fin 3) ℝ := 1 - E3 * G
  let R4 : Matrix (Fin 3) (Fin 3) ℝ := 1 - E4 * G
  let A3 : Matrix (Fin 3) (Fin 3) ℝ := R1 * R2 * R3 * R4
  have hSG_eq : 1 + S4 * G = A3 := by
    dsimp [A3, R1, R2, R3, R4, S4, S3, S2, S1]
    noncomm_ring
  have htr1_d : (1 : Matrix (Fin d) (Fin d) ℝ).trace = (d : ℝ) := by simp [Matrix.trace]
  have htr1_3 : (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3 := by
    simp [Matrix.trace]
  have h_tr_P : (householderFourCycle x0 x1 x2 x3).trace = ((d : ℝ) - 3) + A3.trace := by
    rw [hP_form, Matrix.trace_add, htr1_d, h_tr_intertwine S4]
    have hA : A3.trace = 3 + (S4 * G).trace := by
      rw [← hSG_eq, Matrix.trace_add, htr1_3]
    linarith
  have h_tr_P2 : (householderFourCycle x0 x1 x2 x3 * householderFourCycle x0 x1 x2 x3).trace =
      ((d : ℝ) - 3) + (A3 * A3).trace := by
    rw [hP_form]
    have hsq : (1 + V * S4 * Vᵀ) * (1 + V * S4 * Vᵀ) =
        1 + V * (S4 + S4 + S4 * G * S4) * Vᵀ := by
      have hs := h_step S4 (-S4)
      have hneg : (1 - V * (-S4) * Vᵀ) = 1 + V * S4 * Vᵀ := by simp [sub_eq_add_neg]
      rw [hneg] at hs
      rw [hs]
      have hmid : S4 - (-S4) - S4 * G * (-S4) = S4 + S4 + S4 * G * S4 := by
        simp [sub_eq_add_neg]
      rw [hmid]
    rw [hsq, Matrix.trace_add, htr1_d, h_tr_intertwine (S4 + S4 + S4 * G * S4)]
    have hA2_mat : 1 + (S4 + S4 + S4 * G * S4) * G = A3 * A3 := by
      rw [← hSG_eq]
      noncomm_ring
    have hA2_tr : (A3 * A3).trace = 3 + ((S4 + S4 + S4 * G * S4) * G).trace := by
      rw [← hA2_mat, Matrix.trace_add, htr1_3]
    linarith
  -- Connect `A3` to denominator-cleared `N = N₁ N₂ N₃ N₄`.
  let N1 : Matrix (Fin 3) (Fin 3) ℝ := n1 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - J1 * G
  let N2 : Matrix (Fin 3) (Fin 3) ℝ := n2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - J2 * G
  let N3 : Matrix (Fin 3) (Fin 3) ℝ := n3 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - J3 * G
  let N4 : Matrix (Fin 3) (Fin 3) ℝ := n4 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - J4 * G
  let N : Matrix (Fin 3) (Fin 3) ℝ := N1 * N2 * N3 * N4
  have hR1 : R1 = (1 / n1) • N1 := by
    ext a b; simp [R1, E1, N1]; field_simp
  have hR2 : R2 = (1 / n2) • N2 := by
    ext a b; simp [R2, E2, N2]; field_simp
  have hR3 : R3 = (1 / n3) • N3 := by
    ext a b; simp [R3, E3, N3]; field_simp
  have hR4 : R4 = (1 / n4) • N4 := by
    ext a b; simp [R4, E4, N4]; field_simp
  have hA3_N : A3 = (1 / (n1 * n2 * n3 * n4)) • N := by
    dsimp [A3, N]
    rw [hR1, hR2, hR3, hR4]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    field_simp
  have hA3_sq_N : A3 * A3 = (1 / (n1 * n2 * n3 * n4) ^ 2) • (N * N) := by
    rw [hA3_N, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    congr 1
    field_simp
  have h_gram_poly := gram_polynomial_four_reflection_trace_identities n1 n2 n3 g12 g23 g13
  -- Rewrite `n4` inside `N4` using `hn4_eq`:
  let n4' := n1 + n2 + n3 + 2 * (g12 + g23 + g13)
  have hN_eq : N =
      (n1 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - J1 * G) *
      (n2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - J2 * G) *
      (n3 • (1 : Matrix (Fin 3) (Fin 3) ℝ) - J3 * G) *
      (n4' • (1 : Matrix (Fin 3) (Fin 3) ℝ) - J4 * G) := by
    dsimp [N, N1, N2, N3, N4, n4']
    rw [hn4_eq]
  have hN_tr : N.trace =
      ((n1 + n2 + 2 * g12) * (n2 + n3 + 2 * g23) - n1 * n3 - n4 * n2) ^ 2 -
        n1 * n2 * n3 * n4 := by
    rw [hN_eq, hn4_eq]
    exact h_gram_poly.1
  have hN2_tr : (N * N).trace = N.trace ^ 2 - 2 * (n1 * n2 * n3 * n4) * N.trace := by
    rw [hN_eq, hn4_eq]
    exact h_gram_poly.2
  have hu2_eq : crossRatioSq x0 x1 x2 x3 =
      ((n1 + n2 + 2 * g12) * (n2 + n3 + 2 * g23) - n1 * n3 - n4 * n2) ^ 2 /
        (4 * (n1 * n2 * n3 * n4)) := by
    unfold crossRatioSq
    change (euclidDistSq x0 x2 * euclidDistSq x1 x3 - n1 * n3 - euclidDistSq x0 x3 * n2) ^ 2 /
        (4 * (n1 * n3) * (euclidDistSq x0 x3 * n2)) = _
    rw [hd02_eq, hd13_eq, hd03_sym]
    congr 1
    ring
  have hprod_ne : n1 * n2 * n3 * n4 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hn1 hn2) hn3) hn4
  have hA3_tr : A3.trace = 4 * crossRatioSq x0 x1 x2 x3 - 1 := by
    rw [hA3_N, Matrix.trace_smul, smul_eq_mul, hN_tr, hu2_eq]
    field_simp [hprod_ne]
  have hA3_sq_tr : (A3 * A3).trace =
      16 * (crossRatioSq x0 x1 x2 x3) ^ 2 - 16 * crossRatioSq x0 x1 x2 x3 + 3 := by
    rw [hA3_sq_N, Matrix.trace_smul, smul_eq_mul, hN2_tr, hN_tr, hu2_eq]
    field_simp [hprod_ne]
    ring
  refine ⟨?_, ?_⟩
  · rw [h_tr_P, hA3_tr]; ring
  · rw [h_tr_P2, hA3_sq_tr]; ring

/-- Four-dimensional conformal cross-ratio exterior-square identity & `d = 4` uniqueness:
in `d = 4`, `Tr(Λ² P) = 8 u² - 2` identically, whereas for collinear configurations (`u² = 1`),
`Tr(Λ² P) = d (d - 1) / 2` equals `8 u² - 2 = 6` if and only if `d = 4` (for `d ≥ 1`). -/
public theorem householder_four_cycle_exterior_crossratio_4d
    (x0 x1 x2 x3 : Fin 4 → ℝ)
    (h01 : euclidDistSq x0 x1 ≠ 0) (h12 : euclidDistSq x1 x2 ≠ 0)
    (h23 : euclidDistSq x2 x3 ≠ 0) (h30 : euclidDistSq x3 x0 ≠ 0) :
    exteriorSquareTrace (householderFourCycle x0 x1 x2 x3) =
        8 * crossRatioSq x0 x1 x2 x3 - 2 ∧
      (∀ d : ℕ, 1 ≤ d → (((((d : ℝ) - 4) + 4) ^ 2 - (((d : ℝ) - 4) + 4)) / 2 = 6 ↔ d = 4)) := by
  have h4 := householder_four_cycle_trace_all_dim x0 x1 x2 x3 h01 h12 h23 h30
  refine ⟨?_, ?_⟩
  · unfold exteriorSquareTrace
    rw [h4.1, h4.2]
    ring
  · intro d hd
    constructor
    · intro h
      have hpoly : ((d : ℝ) - 4) * ((d : ℝ) + 3) = 0 := by linarith
      rcases mul_eq_zero.mp hpoly with h1 | h2
      · have : (d : ℝ) = 4 := by linarith
        exact_mod_cast this
      · have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
    · intro h; subst h; norm_num

/-- Exact 2-variable rational law for the full 3-cycle 4D Wick kernel `𝒦₄`, universal `u ≥ 1/2`
floor `𝒦₄ ≥ 8 / (3 (A C)³ B²)`, and **sub-threshold multi-cycle positivity** (`u ∈ [23/50, 1/2)`,
`x ∈ [2, 4]`, where the single cycle `T₀₁₂₃ = 8 u² - 2 < 0` is strictly negative yet `𝒦₄ > 0`!). -/
public theorem three_cycle_wick_kernel_rational_law_and_subthreshold_positivity
    (A B C : ℝ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) :
    let x := A / C + C / A
    let u := (B ^ 2 - A ^ 2 - C ^ 2) / (2 * A * C)
    let u0132 := (C ^ 2 - A ^ 2 - B ^ 2) / (2 * A * B)
    let u0213 := (A ^ 2 - B ^ 2 - C ^ 2) / (2 * B * C)
    let K4 := (8 * u ^ 2 - 2) / (A ^ 4 * C ^ 4) +
      (8 * u0132 ^ 2 - 2) / (A ^ 4 * B ^ 4) +
      (8 * u0213 ^ 2 - 2) / (B ^ 4 * C ^ 4)
    let H := (8 * u ^ 2 - 2) +
      (8 * u ^ 2 * (x ^ 3 - 3 * x) + (12 * u - 2 * x) * (x ^ 2 - 2) + 8 * x) / (x + 2 * u) ^ 3
    2 ≤ x ∧
      0 < x + 2 * u ∧
      (A ^ 4 * C ^ 4) * K4 = H ∧
      (1 / 2 ≤ u → 8 / (3 * (A * C) ^ 3 * B ^ 2) ≤ K4) ∧
      (23 / 50 ≤ u → u < 1 / 2 → x ≤ 4 →
        8 * u ^ 2 - 2 < 0 ∧ (1 / 5 : ℝ) ≤ (A ^ 4 * C ^ 4) * K4) := by
  dsimp only
  set x : ℝ := A / C + C / A
  set u : ℝ := (B ^ 2 - A ^ 2 - C ^ 2) / (2 * A * C)
  have hAC_ne : A * C ≠ 0 := by positivity
  have hA_ne : A ≠ 0 := ne_of_gt hA
  have hB_ne : B ≠ 0 := ne_of_gt hB
  have hC_ne : C ≠ 0 := ne_of_gt hC
  have hx_ge2 : 2 ≤ x := by
    dsimp [x]
    have hsq : 0 ≤ (A - C) ^ 2 := sq_nonneg (A - C)
    rw [div_add_div _ _ hC_ne hA_ne, le_div_iff₀ (by positivity)]
    linarith
  have h_x2u_eq : x + 2 * u = B ^ 2 / (A * C) := by
    dsimp [x, u]
    field_simp
    ring
  have h_x2u_pos : 0 < x + 2 * u := by
    rw [h_x2u_eq]; positivity
  -- Exact rational reduction `(A⁴ C⁴) K4 = H(x, u)`:
  have h_rat :
      (A ^ 4 * C ^ 4) *
        ((8 * u ^ 2 - 2) / (A ^ 4 * C ^ 4) +
          (8 * ((C ^ 2 - A ^ 2 - B ^ 2) / (2 * A * B)) ^ 2 - 2) / (A ^ 4 * B ^ 4) +
          (8 * ((A ^ 2 - B ^ 2 - C ^ 2) / (2 * B * C)) ^ 2 - 2) / (B ^ 4 * C ^ 4)) =
      (8 * u ^ 2 - 2) +
        (8 * u ^ 2 * (x ^ 3 - 3 * x) + (12 * u - 2 * x) * (x ^ 2 - 2) + 8 * x) /
          (x + 2 * u) ^ 3 := by
    rw [h_x2u_eq]
    dsimp [x, u]
    field_simp
    ring
  -- Universal floor `K4 ≥ 8 / (3 (A C)³ B²)` for `u ≥ 1 / 2`:
  have h_floor : 1 / 2 ≤ u →
      8 / (3 * (A * C) ^ 3 * B ^ 2) ≤
        (8 * u ^ 2 - 2) / (A ^ 4 * C ^ 4) +
          (8 * ((C ^ 2 - A ^ 2 - B ^ 2) / (2 * A * B)) ^ 2 - 2) / (A ^ 4 * B ^ 4) +
          (8 * ((A ^ 2 - B ^ 2 - C ^ 2) / (2 * B * C)) ^ 2 - 2) / (B ^ 4 * C ^ 4) := by
    intro hu
    have hAC4_pos : 0 < A ^ 4 * C ^ 4 := by positivity
    rw [← mul_le_mul_iff_right₀ hAC4_pos, h_rat]
    have h_lhs_simp : (A ^ 4 * C ^ 4) * (8 / (3 * (A * C) ^ 3 * B ^ 2)) =
        8 / (3 * (x + 2 * u)) := by
      rw [h_x2u_eq]
      field_simp
    rw [h_lhs_simp]
    let ξ : ℝ := x - 2
    let δ : ℝ := u - 1 / 2
    have hξ : 0 ≤ ξ := by dsimp [ξ]; linarith
    have hδ : 0 ≤ δ := by dsimp [δ]; linarith
    have hx_sub : x = 2 + ξ := by dsimp [ξ]; ring
    have hu_sub : u = 1 / 2 + δ := by dsimp [δ]; ring
    have hden_pos : 0 < 3 * (x + 2 * u) ^ 3 := by positivity
    rw [div_le_iff₀ (by positivity : 0 < 3 * (x + 2 * u))]
    -- Clear `(x + 2u)³ > 0`:
    have h_poly_nn :
        0 ≤ 3 * ((8 * u ^ 2 - 2) * (x + 2 * u) ^ 3 +
          (8 * u ^ 2 * (x ^ 3 - 3 * x) + (12 * u - 2 * x) * (x ^ 2 - 2) + 8 * x)) -
          8 * (x + 2 * u) ^ 2 := by
      rw [hx_sub, hu_sub]
      -- Expand into purely nonnegative polynomial in `ξ ≥ 0, δ ≥ 0`!
      have h_id :
          3 * ((8 * (1 / 2 + δ) ^ 2 - 2) * ((2 + ξ) + 2 * (1 / 2 + δ)) ^ 3 +
            (8 * (1 / 2 + δ) ^ 2 * ((2 + ξ) ^ 3 - 3 * (2 + ξ)) +
              (12 * (1 / 2 + δ) - 2 * (2 + ξ)) * ((2 + ξ) ^ 2 - 2) + 8 * (2 + ξ))) -
            8 * ((2 + ξ) + 2 * (1 / 2 + δ)) ^ 2 =
          192 * δ ^ 5 + 288 * δ ^ 4 * ξ + 1056 * δ ^ 4 + 144 * δ ^ 3 * ξ ^ 2 +
            1152 * δ ^ 3 * ξ + 2160 * δ ^ 3 + 48 * δ ^ 2 * ξ ^ 3 + 504 * δ ^ 2 * ξ ^ 2 +
            1728 * δ ^ 2 * ξ + 1960 * δ ^ 2 + 48 * δ * ξ ^ 3 + 396 * δ * ξ ^ 2 +
            976 * δ * ξ + 672 * δ + 10 * ξ ^ 2 + 42 * ξ := by
        ring
      rw [h_id]
      positivity
    have hden3 : 0 < (x + 2 * u) ^ 3 := by positivity
    have h_mul_eq :
        ((8 * u ^ 2 - 2) +
          (8 * u ^ 2 * (x ^ 3 - 3 * x) + (12 * u - 2 * x) * (x ^ 2 - 2) + 8 * x) /
            (x + 2 * u) ^ 3) * (3 * (x + 2 * u)) =
        (3 * ((8 * u ^ 2 - 2) * (x + 2 * u) ^ 3 +
          (8 * u ^ 2 * (x ^ 3 - 3 * x) + (12 * u - 2 * x) * (x ^ 2 - 2) + 8 * x))) /
          (x + 2 * u) ^ 2 := by
      field_simp [ne_of_gt h_x2u_pos]
    rw [h_mul_eq, le_div_iff₀ (by positivity : 0 < (x + 2 * u) ^ 2)]
    linarith
  -- Sub-threshold multi-cycle positivity window `u ∈ [23/50, 1/2)`, `x ∈ [2, 4]`:
  have h_sub : 23 / 50 ≤ u → u < 1 / 2 → x ≤ 4 →
      8 * u ^ 2 - 2 < 0 ∧
        (1 / 5 : ℝ) ≤
          (A ^ 4 * C ^ 4) *
            ((8 * u ^ 2 - 2) / (A ^ 4 * C ^ 4) +
              (8 * ((C ^ 2 - A ^ 2 - B ^ 2) / (2 * A * B)) ^ 2 - 2) / (A ^ 4 * B ^ 4) +
              (8 * ((A ^ 2 - B ^ 2 - C ^ 2) / (2 * B * C)) ^ 2 - 2) / (B ^ 4 * C ^ 4)) := by
    intro hu_lo hu_hi hx_hi
    have hu_nn : 0 ≤ u := by linarith
    have h_single_neg : 8 * u ^ 2 - 2 < 0 := by
      nlinarith
    refine ⟨h_single_neg, ?_⟩
    rw [h_rat]
    let a : ℝ := x - 2
    let d : ℝ := u - 23 / 50
    have ha : 0 ≤ a := by dsimp [a]; linarith
    have h2ma : 0 ≤ 2 - a := by dsimp [a]; linarith
    have hd : 0 ≤ d := by dsimp [d]; linarith
    have hden3 : 0 < (x + 2 * u) ^ 3 := by positivity
    have h_num_eq :
        (8 * u ^ 2 - 2) +
          (8 * u ^ 2 * (x ^ 3 - 3 * x) + (12 * u - 2 * x) * (x ^ 2 - 2) + 8 * x) /
            (x + 2 * u) ^ 3 =
        ((8 * u ^ 2 - 2) * (x + 2 * u) ^ 3 +
          (8 * u ^ 2 * (x ^ 3 - 3 * x) + (12 * u - 2 * x) * (x ^ 2 - 2) + 8 * x)) /
          (x + 2 * u) ^ 3 := by
      field_simp [ne_of_gt h_x2u_pos]
    rw [h_num_eq, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) hden3]
    have hx_a : x = 2 + a := by dsimp [a]; ring
    have hu_d : u = 23 / 50 + d := by dsimp [d]; ring
    have h_pos_id :
        0 ≤ 5 * ((8 * u ^ 2 - 2) * (x + 2 * u) ^ 3 +
          (8 * u ^ 2 * (x ^ 3 - 3 * x) + (12 * u - 2 * x) * (x ^ 2 - 2) + 8 * x)) -
          (x + 2 * u) ^ 3 := by
      rw [hx_a, hu_d]
      have h_split :
          5 * ((8 * (23 / 50 + d) ^ 2 - 2) * ((2 + a) + 2 * (23 / 50 + d)) ^ 3 +
            (8 * (23 / 50 + d) ^ 2 * ((2 + a) ^ 3 - 3 * (2 + a)) +
              (12 * (23 / 50 + d) - 2 * (2 + a)) * ((2 + a) ^ 2 - 2) + 8 * (2 + a))) -
            ((2 + a) + 2 * (23 / 50 + d)) ^ 3 =
          ((95681611 / 1953125 : ℝ) + (2949721 / 78125 : ℝ) * a +
            (37423 / 3125 : ℝ) * a * (2 - a) + (509 / 125 : ℝ) * a ^ 2 * (2 - a)) +
          d * (80 * a ^ 3 * d + (368 / 5 : ℝ) * a ^ 3 + 240 * a ^ 2 * d ^ 2 +
            (4056 / 5 : ℝ) * a ^ 2 * d + (73494 / 125 : ℝ) * a ^ 2 + 480 * a * d ^ 3 +
            (9216 / 5 : ℝ) * a * d ^ 2 + (330276 / 125 : ℝ) * a * d +
            (4448916 / 3125 : ℝ) * a + 320 * d ^ 4 + 1696 * d ^ 3 +
            (82888 / 25 : ℝ) * d ^ 2 + (1793532 / 625 : ℝ) * d + (15313674 / 15625 : ℝ)) := by
        ring
      rw [h_split]
      positivity
    linarith
  exact ⟨hx_ge2, h_x2u_pos, h_rat, h_floor, h_sub⟩

/-- Explicit 4D sub-threshold multi-cycle witness at `α / β = 49 / 10 = 4.90 < 4.9837998859…`:
with centers `j e₀` (`j = 0, 1, 2, 3`) and displacements `‖w_j‖₂ ≤ 10 / 49`, the rational 4D points
`w₀ = (6/49, -8/49, 0, 0)`, `w₁ = (0, 10/49, 0, 0)`, `w₂ = (0, -10/49, 0, 0)`, `w₃ = (-6/49, 8/49, 0, 0)`
have **strictly negative** single-cycle trace `T₀₁₂₃ < 0` (`u < 1 / 2`) yet **strictly positive**
full 3-cycle 4D Wick kernel `𝒦₄(x₀, x₁, x₂, x₃) > 0`. -/
public theorem explicit_4d_subthreshold_multicycle_positivity_witness :
    let w0 : Fin 4 → ℝ := ![6 / 49, -8 / 49, 0, 0]
    let w1 : Fin 4 → ℝ := ![0, 10 / 49, 0, 0]
    let w2 : Fin 4 → ℝ := ![0, -10 / 49, 0, 0]
    let w3 : Fin 4 → ℝ := ![-6 / 49, 8 / 49, 0, 0]
    let x0 : Fin 4 → ℝ := fun i => w0 i
    let x1 : Fin 4 → ℝ := fun i => (if i = 0 then (1 : ℝ) else 0) + w1 i
    let x2 : Fin 4 → ℝ := fun i => (if i = 0 then (2 : ℝ) else 0) + w2 i
    let x3 : Fin 4 → ℝ := fun i => (if i = 0 then (3 : ℝ) else 0) + w3 i
    euclidNormSq w0 = (10 / 49 : ℝ) ^ 2 ∧
      euclidNormSq w1 = (10 / 49 : ℝ) ^ 2 ∧
      euclidNormSq w2 = (10 / 49 : ℝ) ^ 2 ∧
      euclidNormSq w3 = (10 / 49 : ℝ) ^ 2 ∧
      8 * crossRatioSq x0 x1 x2 x3 - 2 < 0 ∧
      0 < threeCycleWickKernel4D x0 x1 x2 x3 := by
  dsimp only [threeCycleWickKernel4D, crossRatioSq, euclidDistSq, euclidNormSq, euclidDot]
  simp only [Fin.sum_univ_four, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  norm_num

/-- Unconditional 4D collinear-ball conformal cross-ratio and 3-cycle Wick positivity theorem:
for every dimensionless radius ratio `0 ≤ t ≤ 7 / 40` (`α / β ≥ 40 / 7 ≈ 5.7143`, covering
`α = 2, β = 1 / 3` where `t = 1 / 6`) and any four 4D ball displacements `w₀, w₁, w₂, w₃ ∈ ℝ⁴`
satisfying `‖w_j‖₂² ≤ t²`, the points `x_j = j e₀ + w_j` satisfy `B² - A² - C² > A C` (`u > 1 / 2`),
strictly positive single-cycle trace `T₀₁₂₃ > 0`, and strictly positive 3-cycle Wick kernel
`𝒦₄(x₀, x₁, x₂, x₃) ≥ 8 / (3 (A C)³ B²) > 0`. -/
public theorem collinear_four_balls_4d_crossratio_and_wick_positivity
    (t : ℝ) (ht_nn : 0 ≤ t) (ht_hi : t ≤ 7 / 40)
    (w0 w1 w2 w3 : Fin 4 → ℝ)
    (hw0 : euclidNormSq w0 ≤ t ^ 2) (hw1 : euclidNormSq w1 ≤ t ^ 2)
    (hw2 : euclidNormSq w2 ≤ t ^ 2) (hw3 : euclidNormSq w3 ≤ t ^ 2) :
    let x0 : Fin 4 → ℝ := fun i => w0 i
    let x1 : Fin 4 → ℝ := fun i => (if i = 0 then (1 : ℝ) else 0) + w1 i
    let x2 : Fin 4 → ℝ := fun i => (if i = 0 then (2 : ℝ) else 0) + w2 i
    let x3 : Fin 4 → ℝ := fun i => (if i = 0 then (3 : ℝ) else 0) + w3 i
    let A := euclidDist x0 x1 * euclidDist x2 x3
    let B := euclidDist x0 x2 * euclidDist x1 x3
    let C := euclidDist x0 x3 * euclidDist x1 x2
    0 < A ∧ 0 < B ∧ 0 < C ∧
      A * C < B ^ 2 - A ^ 2 - C ^ 2 ∧
      0 < 8 * crossRatioSq x0 x1 x2 x3 - 2 ∧
      8 / (3 * (A * C) ^ 3 * B ^ 2) ≤ threeCycleWickKernel4D x0 x1 x2 x3 := by
  dsimp only
  set x0 : Fin 4 → ℝ := fun i => w0 i
  set x1 : Fin 4 → ℝ := fun i => (if i = 0 then (1 : ℝ) else 0) + w1 i
  set x2 : Fin 4 → ℝ := fun i => (if i = 0 then (2 : ℝ) else 0) + w2 i
  set x3 : Fin 4 → ℝ := fun i => (if i = 0 then (3 : ℝ) else 0) + w3 i
  let a0 := w0 0
  let a1 := w1 0
  let a2 := w2 0
  let a3 := w3 0
  -- Split `euclidNormSq w = (w 0)² + perpSq w` (`perpSq w ≥ 0`, `(w 0)² ≤ t²`).
  let perpSq : (Fin 4 → ℝ) → ℝ := fun w => w 1 ^ 2 + w 2 ^ 2 + w 3 ^ 2
  have h_norm_split : ∀ w : Fin 4 → ℝ, euclidNormSq w = w 0 ^ 2 + perpSq w := by
    intro w
    dsimp [euclidNormSq, euclidDot, perpSq]
    simp only [Fin.sum_univ_four]
    ring
  have h_perp_nn : ∀ w : Fin 4 → ℝ, 0 ≤ perpSq w := fun w => by dsimp [perpSq]; positivity
  have ha0_sq : a0 ^ 2 ≤ t ^ 2 := by
    have hs := h_norm_split w0; have hp := h_perp_nn w0; dsimp [a0]; linarith
  have ha1_sq : a1 ^ 2 ≤ t ^ 2 := by
    have hs := h_norm_split w1; have hp := h_perp_nn w1; dsimp [a1]; linarith
  have ha2_sq : a2 ^ 2 ≤ t ^ 2 := by
    have hs := h_norm_split w2; have hp := h_perp_nn w2; dsimp [a2]; linarith
  have ha3_sq : a3 ^ 2 ≤ t ^ 2 := by
    have hs := h_norm_split w3; have hp := h_perp_nn w3; dsimp [a3]; linarith
  have ha0_abs : -t ≤ a0 ∧ a0 ≤ t := abs_le.mp (abs_le_of_sq_le_sq' ha0_sq ht_nn |> abs_le.mpr)
  have ha1_abs : -t ≤ a1 ∧ a1 ≤ t := abs_le.mp (abs_le_of_sq_le_sq' ha1_sq ht_nn |> abs_le.mpr)
  have ha2_abs : -t ≤ a2 ∧ a2 ≤ t := abs_le.mp (abs_le_of_sq_le_sq' ha2_sq ht_nn |> abs_le.mpr)
  have ha3_abs : -t ≤ a3 ∧ a3 ≤ t := abs_le.mp (abs_le_of_sq_le_sq' ha3_sq ht_nn |> abs_le.mpr)
  -- Key pairwise distance sandwich lemma for `x_j - x_i = m e₀ + (w_j - w_i)`:
  have h_dist_sandwich : ∀ (wi wj : Fin 4 → ℝ) (m : ℝ),
      euclidNormSq wi ≤ t ^ 2 → euclidNormSq wj ≤ t ^ 2 →
      let d2 := euclidNormSq (fun k : Fin 4 => (if k = 0 then m else 0) + wj k - wi k)
      (m + wj 0 - wi 0) ^ 2 ≤ d2 ∧ d2 ≤ m ^ 2 + 2 * m * (wj 0 - wi 0) + 4 * t ^ 2 := by
    intro wi wj m hwi hwj
    dsimp only [euclidNormSq, euclidDot]
    simp only [Fin.sum_univ_four]
    norm_num
    have hwi' : wi 0 ^ 2 + (wi 1 ^ 2 + wi 2 ^ 2 + wi 3 ^ 2) ≤ t ^ 2 := by
      simpa [h_norm_split wi, perpSq] using hwi
    have hwj' : wj 0 ^ 2 + (wj 1 ^ 2 + wj 2 ^ 2 + wj 3 ^ 2) ≤ t ^ 2 := by
      simpa [h_norm_split wj, perpSq] using hwj
    refine ⟨?_, ?_⟩
    · nlinarith [sq_nonneg (wj 1 - wi 1), sq_nonneg (wj 2 - wi 2), sq_nonneg (wj 3 - wi 3)]
    · nlinarith [sq_nonneg (wj 1 + wi 1), sq_nonneg (wj 2 + wi 2), sq_nonneg (wj 3 + wi 3),
        sq_nonneg (wj 0 + wi 0)]
  -- Apply `h_dist_sandwich` to all 6 pairs:
  have h01_eq : euclidDistSq x0 x1 =
      euclidNormSq (fun k : Fin 4 => (if k = 0 then (1 : ℝ) else 0) + w1 k - w0 k) := by
    dsimp [euclidDistSq, euclidNormSq, euclidDot, x0, x1]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  have h23_eq : euclidDistSq x2 x3 =
      euclidNormSq (fun k : Fin 4 => (if k = 0 then (1 : ℝ) else 0) + w3 k - w2 k) := by
    dsimp [euclidDistSq, euclidNormSq, euclidDot, x2, x3]
    refine Finset.sum_congr rfl (fun k _ => by by_cases hk : k = 0 <;> simp [hk] <;> ring)
  have h02_eq : euclidDistSq x0 x2 =
      euclidNormSq (fun k : Fin 4 => (if k = 0 then (2 : ℝ) else 0) + w2 k - w0 k) := by
    dsimp [euclidDistSq, euclidNormSq, euclidDot, x0, x2]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  have h13_eq : euclidDistSq x1 x3 =
      euclidNormSq (fun k : Fin 4 => (if k = 0 then (2 : ℝ) else 0) + w3 k - w1 k) := by
    dsimp [euclidDistSq, euclidNormSq, euclidDot, x1, x3]
    refine Finset.sum_congr rfl (fun k _ => by by_cases hk : k = 0 <;> simp [hk] <;> ring)
  have h03_eq : euclidDistSq x0 x3 =
      euclidNormSq (fun k : Fin 4 => (if k = 0 then (3 : ℝ) else 0) + w3 k - w0 k) := by
    dsimp [euclidDistSq, euclidNormSq, euclidDot, x0, x3]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  have h12_eq : euclidDistSq x1 x2 =
      euclidNormSq (fun k : Fin 4 => (if k = 0 then (1 : ℝ) else 0) + w2 k - w1 k) := by
    dsimp [euclidDistSq, euclidNormSq, euclidDot, x1, x2]
    refine Finset.sum_congr rfl (fun k _ => by by_cases hk : k = 0 <;> simp [hk] <;> ring)
  have s01 := h_dist_sandwich w0 w1 1 hw0 hw1
  have s23 := h_dist_sandwich w2 w3 1 hw2 hw3
  have s02 := h_dist_sandwich w0 w2 2 hw0 hw2
  have s13 := h_dist_sandwich w1 w3 2 hw1 hw3
  have s03 := h_dist_sandwich w0 w3 3 hw0 hw3
  have s12 := h_dist_sandwich w1 w2 1 hw1 hw2
  rw [← h01_eq] at s01; rw [← h23_eq] at s23
  rw [← h02_eq] at s02; rw [← h13_eq] at s13
  rw [← h03_eq] at s03; rw [← h12_eq] at s12
  change (1 + a1 - a0) ^ 2 ≤ euclidDistSq x0 x1 ∧
    euclidDistSq x0 x1 ≤ 1 ^ 2 + 2 * 1 * (a1 - a0) + 4 * t ^ 2 at s01
  change (1 + a3 - a2) ^ 2 ≤ euclidDistSq x2 x3 ∧
    euclidDistSq x2 x3 ≤ 1 ^ 2 + 2 * 1 * (a3 - a2) + 4 * t ^ 2 at s23
  change (2 + a2 - a0) ^ 2 ≤ euclidDistSq x0 x2 ∧
    euclidDistSq x0 x2 ≤ 2 ^ 2 + 2 * 2 * (a2 - a0) + 4 * t ^ 2 at s02
  change (2 + a3 - a1) ^ 2 ≤ euclidDistSq x1 x3 ∧
    euclidDistSq x1 x3 ≤ 2 ^ 2 + 2 * 2 * (a3 - a1) + 4 * t ^ 2 at s13
  change (3 + a3 - a0) ^ 2 ≤ euclidDistSq x0 x3 ∧
    euclidDistSq x0 x3 ≤ 3 ^ 2 + 2 * 3 * (a3 - a0) + 4 * t ^ 2 at s03
  change (1 + a2 - a1) ^ 2 ≤ euclidDistSq x1 x2 ∧
    euclidDistSq x1 x2 ≤ 1 ^ 2 + 2 * 1 * (a2 - a1) + 4 * t ^ 2 at s12
  have hd01_pos : 0 < euclidDistSq x0 x1 := lt_of_lt_of_le (by
    have : 0 < 1 + a1 - a0 := by linarith
    positivity) s01.1
  have hd23_pos : 0 < euclidDistSq x2 x3 := lt_of_lt_of_le (by
    have : 0 < 1 + a3 - a2 := by linarith
    positivity) s23.1
  have hd02_pos : 0 < euclidDistSq x0 x2 := lt_of_lt_of_le (by
    have : 0 < 2 + a2 - a0 := by linarith
    positivity) s02.1
  have hd13_pos : 0 < euclidDistSq x1 x3 := lt_of_lt_of_le (by
    have : 0 < 2 + a3 - a1 := by linarith
    positivity) s13.1
  have hd03_pos : 0 < euclidDistSq x0 x3 := lt_of_lt_of_le (by
    have : 0 < 3 + a3 - a0 := by linarith
    positivity) s03.1
  have hd12_pos : 0 < euclidDistSq x1 x2 := lt_of_lt_of_le (by
    have : 0 < 1 + a2 - a1 := by linarith
    positivity) s12.1
  set A := euclidDist x0 x1 * euclidDist x2 x3
  set B := euclidDist x0 x2 * euclidDist x1 x3
  set C := euclidDist x0 x3 * euclidDist x1 x2
  have hA_pos : 0 < A := mul_pos (Real.sqrt_pos.mpr hd01_pos) (Real.sqrt_pos.mpr hd23_pos)
  have hB_pos : 0 < B := mul_pos (Real.sqrt_pos.mpr hd02_pos) (Real.sqrt_pos.mpr hd13_pos)
  have hC_pos : 0 < C := mul_pos (Real.sqrt_pos.mpr hd03_pos) (Real.sqrt_pos.mpr hd12_pos)
  have hA2 : A ^ 2 = euclidDistSq x0 x1 * euclidDistSq x2 x3 := by
    dsimp [A, euclidDist]
    rw [mul_pow, Real.sq_sqrt (le_of_lt hd01_pos), Real.sq_sqrt (le_of_lt hd23_pos)]
  have hB2 : B ^ 2 = euclidDistSq x0 x2 * euclidDistSq x1 x3 := by
    dsimp [B, euclidDist]
    rw [mul_pow, Real.sq_sqrt (le_of_lt hd02_pos), Real.sq_sqrt (le_of_lt hd13_pos)]
  have hC2 : C ^ 2 = euclidDistSq x0 x3 * euclidDistSq x1 x2 := by
    dsimp [C, euclidDist]
    rw [mul_pow, Real.sq_sqrt (le_of_lt hd03_pos), Real.sq_sqrt (le_of_lt hd12_pos)]
  -- Polynomial lower bound `6 B² - 15 A² - 7 C² > 0` via `(u, v, p, q)` sum-of-squares decomposition!
  have hA2_hi : A ^ 2 ≤ (1 + 2 * (a1 - a0) + 4 * t ^ 2) * (1 + 2 * (a3 - a2) + 4 * t ^ 2) := by
    rw [hA2]
    refine mul_le_mul ?_ ?_ (le_of_lt hd23_pos) (by linarith)
    · linarith [s01.2]
    · linarith [s23.2]
  have hC2_hi : C ^ 2 ≤ (9 + 6 * (a3 - a0) + 4 * t ^ 2) * (1 + 2 * (a2 - a1) + 4 * t ^ 2) := by
    rw [hC2]
    refine mul_le_mul ?_ ?_ (le_of_lt hd12_pos) (by linarith)
    · linarith [s03.2]
    · linarith [s12.2]
  have hB2_lo :
      6 * (4 + 4 * (a2 - a0)) * (4 + 4 * (a3 - a1)) +
        15 * ((a2 - a0) ^ 2 + (a3 - a1) ^ 2) ≤ 6 * B ^ 2 := by
    have hB_prod : (2 + a2 - a0) ^ 2 * (2 + a3 - a1) ^ 2 ≤ B ^ 2 := by
      rw [hB2]
      exact mul_le_mul s02.1 s13.1 (sq_nonneg _) (le_of_lt hd02_pos)
    have h_diff_id :
        6 * ((2 + a2 - a0) ^ 2 * (2 + a3 - a1) ^ 2) -
          (6 * (4 + 4 * (a2 - a0)) * (4 + 4 * (a3 - a1)) +
            15 * ((a2 - a0) ^ 2 + (a3 - a1) ^ 2)) =
        (9 + 24 * (a3 - a1)) * (a2 - a0) ^ 2 +
          (9 + 24 * (a2 - a0)) * (a3 - a1) ^ 2 +
          6 * (a2 - a0) ^ 2 * (a3 - a1) ^ 2 := by
      ring
    have hc1 : 0 ≤ 9 + 24 * (a3 - a1) := by linarith only [ha3_abs.1, ha1_abs.2, ht_hi]
    have hc2 : 0 ≤ 9 + 24 * (a2 - a0) := by linarith only [ha2_abs.1, ha0_abs.2, ht_hi]
    have h_rem_nn : 0 ≤ (9 + 24 * (a3 - a1)) * (a2 - a0) ^ 2 +
        (9 + 24 * (a2 - a0)) * (a3 - a1) ^ 2 +
        6 * (a2 - a0) ^ 2 * (a3 - a1) ^ 2 := by positivity
    linarith only [hB_prod, h_diff_id, h_rem_nn]
  have h_6poly_pos : 0 < 6 * B ^ 2 - 15 * A ^ 2 - 7 * C ^ 2 := by
    let p := a0 - a3
    let q := a1 - a2
    let u_s := a0 + a3
    let v_s := a1 + a2
    have hp_hi : p ≤ 2 * t := by dsimp [p]; linarith only [ha0_abs.2, ha3_abs.1]
    have hp_lo : -2 * t ≤ p := by dsimp [p]; linarith only [ha0_abs.1, ha3_abs.2]
    have hq_lo : -2 * t ≤ q := by dsimp [q]; linarith only [ha1_abs.1, ha2_abs.2]
    have hq_hi : q ≤ 2 * t := by dsimp [q]; linarith only [ha1_abs.2, ha2_abs.1]
    have h_uv_sq : u_s ^ 2 + p ^ 2 ≤ 4 * t ^ 2 ∧ v_s ^ 2 + q ^ 2 ≤ 4 * t ^ 2 := by
      refine ⟨?_, ?_⟩
      · have h_id : u_s ^ 2 + p ^ 2 = 2 * (a0 ^ 2 + a3 ^ 2) := by dsimp [u_s, p]; ring
        linarith only [h_id, ha0_sq, ha3_sq]
      · have h_id : v_s ^ 2 + q ^ 2 = 2 * (a1 ^ 2 + a2 ^ 2) := by dsimp [v_s, q]; ring
        linarith only [h_id, ha1_sq, ha2_sq]
    let E := 6 * (4 + 4 * (a2 - a0)) * (4 + 4 * (a3 - a1)) +
      15 * ((a2 - a0) ^ 2 + (a3 - a1) ^ 2) -
      15 * ((1 + 2 * (a1 - a0) + 4 * t ^ 2) * (1 + 2 * (a3 - a2) + 4 * t ^ 2)) -
      7 * ((9 + 6 * (a3 - a0) + 4 * t ^ 2) * (1 + 2 * (a2 - a1) + 4 * t ^ 2))
    have hE_le : E ≤ 6 * B ^ 2 - 15 * A ^ 2 - 7 * C ^ 2 := by
      dsimp [E]; linarith only [hB2_lo, hA2_hi, hC2_hi]
    have hE_id :
        E = 18 - (3 / 2 : ℝ) * (u_s - v_s) ^ 2 + (33 / 2 : ℝ) * p ^ 2 +
          p * (9 * q + 288 * t ^ 2 - 24) + (33 / 2 : ℝ) * q ^ 2 -
          64 * q * t ^ 2 - 400 * t ^ 2 - 352 * t ^ 4 := by
      dsimp [E, p, q, u_s, v_s]
      ring
    have h_uv_bound : -(3 / 2 : ℝ) * (u_s - v_s) ^ 2 ≥ -24 * t ^ 2 + 3 * p ^ 2 + 3 * q ^ 2 := by
      have h_cs : (u_s - v_s) ^ 2 ≤ 2 * u_s ^ 2 + 2 * v_s ^ 2 := by
        have hsq : 0 ≤ (u_s + v_s) ^ 2 := sq_nonneg (u_s + v_s)
        have hid : 2 * u_s ^ 2 + 2 * v_s ^ 2 - (u_s - v_s) ^ 2 = (u_s + v_s) ^ 2 := by ring
        linarith only [hsq, hid]
      linarith only [h_cs, h_uv_sq.1, h_uv_sq.2]
    have h_9pq : -(9 / 4 : ℝ) * p ^ 2 - 9 * q ^ 2 ≤ 9 * p * q := by
      have hsq : 0 ≤ ((3 / 2 : ℝ) * p + 3 * q) ^ 2 := sq_nonneg _
      have hid : ((3 / 2 : ℝ) * p + 3 * q) ^ 2 = (9 / 4 : ℝ) * p ^ 2 + 9 * p * q + 9 * q ^ 2 := by ring
      linarith only [hsq, hid]
    have h_64qt2 : -128 * t ^ 3 ≤ -64 * q * t ^ 2 := by
      have h_2tq : 0 ≤ 2 * t - q := by linarith only [hq_hi]
      have hprod : 0 ≤ (64 * t ^ 2) * (2 * t - q) := mul_nonneg (by positivity) h_2tq
      have hid : (64 * t ^ 2) * (2 * t - q) = 128 * t ^ 3 - 64 * q * t ^ 2 := by ring
      linarith only [hprod, hid]
    have h_p_quad :
        69 * t ^ 2 - 48 * t + 576 * t ^ 3 ≤ (69 / 4 : ℝ) * p ^ 2 + p * (288 * t ^ 2 - 24) := by
      have h_fac :
          ((69 / 4 : ℝ) * p ^ 2 + p * (288 * t ^ 2 - 24)) - (69 * t ^ 2 - 48 * t + 576 * t ^ 3) =
            (2 * t - p) * (24 - 288 * t ^ 2 - (69 / 4 : ℝ) * (p + 2 * t)) := by
        ring
      have h1 : 0 ≤ 2 * t - p := by linarith only [hp_hi]
      have ht2_le : t ^ 2 ≤ (49 / 1600 : ℝ) := by
        have := pow_le_pow_left₀ ht_nn ht_hi 2; norm_num at this; exact this
      have h2 : 0 ≤ 24 - 288 * t ^ 2 - (69 / 4 : ℝ) * (p + 2 * t) := by
        linarith only [ht2_le, hp_hi, ht_hi]
      have hprod : 0 ≤ (2 * t - p) * (24 - 288 * t ^ 2 - (69 / 4 : ℝ) * (p + 2 * t)) :=
        mul_nonneg h1 h2
      linarith only [h_fac, hprod]
    have h_poly_t : 0 < 18 - 48 * t - 355 * t ^ 2 + 448 * t ^ 3 - 352 * t ^ 4 := by
      have ht2_le : t ^ 2 ≤ (49 / 1600 : ℝ) := by
        have := pow_le_pow_left₀ ht_nn ht_hi 2; norm_num at this; exact this
      have ht3_nn : 0 ≤ t ^ 3 := by positivity
      have h_fac :
          18 - 48 * t - 355 * t ^ 2 + 448 * t ^ 3 - 352 * t ^ 4 =
            (63919 / 80000 : ℝ) +
              ((7 / 40 : ℝ) - t) *
                ((196583 / 2000 : ℝ) + (14369 / 50 : ℝ) * t - (1932 / 5 : ℝ) * t ^ 2 +
                  352 * t ^ 3) := by
        ring
      have h_q_pos :
          0 ≤ (196583 / 2000 : ℝ) + (14369 / 50 : ℝ) * t - (1932 / 5 : ℝ) * t ^ 2 + 352 * t ^ 3 := by
        linarith only [ht_nn, ht2_le, ht3_nn]
      have h_740 : 0 ≤ (7 / 40 : ℝ) - t := by linarith only [ht_hi]
      have h_prod_nn :
          0 ≤ ((7 / 40 : ℝ) - t) *
            ((196583 / 2000 : ℝ) + (14369 / 50 : ℝ) * t - (1932 / 5 : ℝ) * t ^ 2 + 352 * t ^ 3) :=
        mul_nonneg h_740 h_q_pos
      linarith only [h_fac, h_prod_nn]
    have hq2_nn : 0 ≤ (21 / 2 : ℝ) * q ^ 2 := by positivity
    have hE_expand :
        E = 18 - (3 / 2 : ℝ) * (u_s - v_s) ^ 2 + (33 / 2 : ℝ) * p ^ 2 +
          9 * (p * q) + ((69 / 4 : ℝ) * p ^ 2 + p * (288 * t ^ 2 - 24) - (69 / 4 : ℝ) * p ^ 2) +
          (33 / 2 : ℝ) * q ^ 2 - 64 * q * t ^ 2 - 400 * t ^ 2 - 352 * t ^ 4 := by
      rw [hE_id]; ring
    linarith only [hE_le, hE_expand, h_uv_bound, h_9pq, h_64qt2, h_p_quad, h_poly_t, hq2_nn]
  -- Weighted AM-GM `6 A C ≤ 9 A² + C²` gives `6(B² - A² - C² - A C) ≥ 6 B² - 15 A² - 7 C² > 0`!
  have h_amgm : 6 * (A * C) ≤ 9 * A ^ 2 + C ^ 2 := by
    have hsq : 0 ≤ (3 * A - C) ^ 2 := sq_nonneg (3 * A - C)
    have hid : (3 * A - C) ^ 2 = 9 * A ^ 2 - 6 * (A * C) + C ^ 2 := by ring
    linarith only [hsq, hid]
  have h_AC_lt : A * C < B ^ 2 - A ^ 2 - C ^ 2 := by linarith only [h_6poly_pos, h_amgm]
  have hu_gt_half : (1 / 2 : ℝ) < (B ^ 2 - A ^ 2 - C ^ 2) / (2 * A * C) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 2) (by positivity : 0 < 2 * A * C)]
    linarith only [h_AC_lt]
  have h_sq_div : ∀ x y z : ℝ,
      (x ^ 2 - y ^ 2 - z ^ 2) ^ 2 / (4 * y ^ 2 * z ^ 2) =
        ((x ^ 2 - y ^ 2 - z ^ 2) / (2 * y * z)) ^ 2 := by
    intro x y z
    rw [div_pow]
    congr 1
    ring
  have hu2_eq : crossRatioSq x0 x1 x2 x3 = ((B ^ 2 - A ^ 2 - C ^ 2) / (2 * A * C)) ^ 2 := by
    unfold crossRatioSq
    change (euclidDistSq x0 x2 * euclidDistSq x1 x3 - euclidDistSq x0 x1 * euclidDistSq x2 x3 -
        euclidDistSq x0 x3 * euclidDistSq x1 x2) ^ 2 /
      (4 * (euclidDistSq x0 x1 * euclidDistSq x2 x3) * (euclidDistSq x0 x3 * euclidDistSq x1 x2)) = _
    rw [← hA2, ← hB2, ← hC2]; exact h_sq_div B A C
  have hT_pos : 0 < 8 * crossRatioSq x0 x1 x2 x3 - 2 := by
    rw [hu2_eq]
    have hu_sq : (1 / 2 : ℝ) ^ 2 < ((B ^ 2 - A ^ 2 - C ^ 2) / (2 * A * C)) ^ 2 :=
      pow_lt_pow_left₀ hu_gt_half (by norm_num) (by norm_num)
    have h_qtr : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
    linarith only [hu_sq, h_qtr]
  -- Connect `threeCycleWickKernel4D` to `three_cycle_wick_kernel_rational_law_and_subthreshold_positivity`:
  have hd_sym : ∀ y z : Fin 4 → ℝ, euclidDistSq y z = euclidDistSq z y := by
    intro y z
    dsimp [euclidDistSq, euclidNormSq, euclidDot]
    refine Finset.sum_congr rfl (fun k _ => by ring)
  have hK4_eq :
      threeCycleWickKernel4D x0 x1 x2 x3 =
        (8 * ((B ^ 2 - A ^ 2 - C ^ 2) / (2 * A * C)) ^ 2 - 2) / (A ^ 4 * C ^ 4) +
        (8 * ((C ^ 2 - A ^ 2 - B ^ 2) / (2 * A * B)) ^ 2 - 2) / (A ^ 4 * B ^ 4) +
        (8 * ((A ^ 2 - B ^ 2 - C ^ 2) / (2 * B * C)) ^ 2 - 2) / (B ^ 4 * C ^ 4) := by
    unfold threeCycleWickKernel4D crossRatioSq
    dsimp only
    rw [hd_sym x3 x2, hd_sym x2 x1]
    have hA4 : (euclidDistSq x0 x1 * euclidDistSq x2 x3) ^ 2 = A ^ 4 := by
      rw [← hA2]; ring
    have hB4 : (euclidDistSq x0 x2 * euclidDistSq x1 x3) ^ 2 = B ^ 4 := by
      rw [← hB2]; ring
    have hC4 : (euclidDistSq x0 x3 * euclidDistSq x1 x2) ^ 2 = C ^ 4 := by
      rw [← hC2]; ring
    have h1 : (euclidDistSq x0 x2 * euclidDistSq x1 x3 - euclidDistSq x0 x1 * euclidDistSq x2 x3 -
        euclidDistSq x0 x3 * euclidDistSq x1 x2) ^ 2 /
        (4 * (euclidDistSq x0 x1 * euclidDistSq x2 x3) * (euclidDistSq x0 x3 * euclidDistSq x1 x2)) =
        ((B ^ 2 - A ^ 2 - C ^ 2) / (2 * A * C)) ^ 2 := by
      rw [← hA2, ← hB2, ← hC2]; exact h_sq_div B A C
    have h2 : (euclidDistSq x0 x3 * euclidDistSq x1 x2 - euclidDistSq x0 x1 * euclidDistSq x2 x3 -
        euclidDistSq x0 x2 * euclidDistSq x1 x3) ^ 2 /
        (4 * (euclidDistSq x0 x1 * euclidDistSq x2 x3) * (euclidDistSq x0 x2 * euclidDistSq x1 x3)) =
        ((C ^ 2 - A ^ 2 - B ^ 2) / (2 * A * B)) ^ 2 := by
      rw [← hA2, ← hB2, ← hC2]; exact h_sq_div C A B
    have h3 : (euclidDistSq x0 x1 * euclidDistSq x2 x3 - euclidDistSq x0 x2 * euclidDistSq x1 x3 -
        euclidDistSq x0 x3 * euclidDistSq x1 x2) ^ 2 /
        (4 * (euclidDistSq x0 x2 * euclidDistSq x1 x3) * (euclidDistSq x0 x3 * euclidDistSq x1 x2)) =
        ((A ^ 2 - B ^ 2 - C ^ 2) / (2 * B * C)) ^ 2 := by
      rw [← hA2, ← hB2, ← hC2]; exact h_sq_div A B C
    rw [h1, h2, h3, hA4, hB4, hC4]
  have h_law := three_cycle_wick_kernel_rational_law_and_subthreshold_positivity A B C hA_pos hB_pos hC_pos
  have h_k4_floor : 8 / (3 * (A * C) ^ 3 * B ^ 2) ≤ threeCycleWickKernel4D x0 x1 x2 x3 := by
    rw [hK4_eq]
    exact h_law.2.2.2.1 (le_of_lt hu_gt_half)
  exact ⟨hA_pos, hB_pos, hC_pos, h_AC_lt, hT_pos, h_k4_floor⟩

/-! ## Section 2: Tangent-Subtracted Two-Frame RG `O(b_m⁻²)` Mixing, Summability Dichotomy, & 4-Point Total Cumulance -/

/-- Tangent-subtracted two-frame RG `O(b_m⁻²)` mixing cancellation vs. unsubtracted `O(b_m⁻¹)` obstruction:
for a coupled marginal–irrelevant RG map `v' = v - β₀ + δ_v(v, u)`, `u' = τ₀ v + lam_irr u + δ_u(v, u)`
(`0 ≤ lam_irr < 1`):
1. In unsubtracted coordinates `u = b_m w` (`δ_v = δ_u = 0`, `w₁ = w₂`), two frames with `v₁ ≠ v₂`
   satisfy `|w₁' - w₂'| = (|τ₀| / b_{m+1}) |v₁ - v₂|` (`Θ(b_m⁻¹ |v₁ - v₂|)` whenever `τ₀ ≠ 0`).
2. In classical-tangent-subtracted coordinates `u = c_* v + b_m y` with the unique fixed-point slope
   `c_* = τ₀ / (1 - lam_irr)`, the `O(1)` tangent cancels identically and 1-loop Lipschitz remainders
   `|δ_v(v₁,u₁) - δ_v(v₂,u₂)| ≤ (L_v / b_m)(|v₁ - v₂| + |u₁ - u₂|)`,
   `|δ_u(v₁,u₁) - δ_u(v₂,u₂)| ≤ (L_u / b_m)(|v₁ - v₂| + |u₁ - u₂|)`
   under `γ b_m ≤ b_{m+1}` (`γ > 0`) yield the exact `O(b_m⁻² |v₁ - v₂|)` bound
   `|y₁' - y₂'| ≤ (lam_irr b_m / b_{m+1} + C₁ / b_m) |y₁ - y₂| + (C₂ / b_m²) |v₁ - v₂|`. -/
public theorem tangent_subtracted_two_frame_rg_b_sq_cancellation
    (τ₀ lam_irr β₀ b_m b_next γ L_v L_u : ℝ)
    (hlam_nn : 0 ≤ lam_irr) (hlam_lt : lam_irr < 1)
    (hb_pos : 0 < b_m) (hγ_pos : 0 < γ) (hb_next : γ * b_m ≤ b_next)
    (hLv : 0 ≤ L_v) (hLu : 0 ≤ L_u)
    (δ_v δ_u : ℝ → ℝ → ℝ)
    (hLip_v : ∀ v1 u1 v2 u2, |δ_v v1 u1 - δ_v v2 u2| ≤ (L_v / b_m) * (|v1 - v2| + |u1 - u2|))
    (hLip_u : ∀ v1 u1 v2 u2, |δ_u v1 u1 - δ_u v2 u2| ≤ (L_u / b_m) * (|v1 - v2| + |u1 - u2|)) :
    let c_star := τ₀ / (1 - lam_irr)
    let C₁ := (L_u + |c_star| * L_v) / γ
    let C₂ := ((L_u + |c_star| * L_v) * (1 + |c_star|)) / γ
    (∀ v1 v2 w : ℝ,
      |((τ₀ * v1 + lam_irr * (b_m * w)) / b_next) - ((τ₀ * v2 + lam_irr * (b_m * w)) / b_next)| =
        (|τ₀| / b_next) * |v1 - v2|) ∧
    (∀ v1 y1 v2 y2 : ℝ,
      let u1 := c_star * v1 + b_m * y1
      let u2 := c_star * v2 + b_m * y2
      let v1' := v1 - β₀ + δ_v v1 u1
      let v2' := v2 - β₀ + δ_v v2 u2
      let u1' := τ₀ * v1 + lam_irr * u1 + δ_u v1 u1
      let u2' := τ₀ * v2 + lam_irr * u2 + δ_u v2 u2
      let y1' := (u1' - c_star * v1') / b_next
      let y2' := (u2' - c_star * v2') / b_next
      |y1' - y2'| ≤
        (lam_irr * (b_m / b_next) + C₁ / b_m) * |y1 - y2| +
          (C₂ / b_m ^ 2) * |v1 - v2|) := by
  dsimp only
  have hb_next_pos : 0 < b_next := lt_of_lt_of_le (mul_pos hγ_pos hb_pos) hb_next
  have h1mlam_ne : 1 - lam_irr ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · intro v1 v2 w
    have hsub :
        (τ₀ * v1 + lam_irr * (b_m * w)) / b_next - (τ₀ * v2 + lam_irr * (b_m * w)) / b_next =
          (τ₀ / b_next) * (v1 - v2) := by
      field_simp [ne_of_gt hb_next_pos]
      ring
    rw [hsub, abs_mul, abs_div, abs_of_pos hb_next_pos]
  · intro v1 y1 v2 y2
    set c_star := τ₀ / (1 - lam_irr)
    let u1 := c_star * v1 + b_m * y1
    let u2 := c_star * v2 + b_m * y2
    have h_tangent_cancel : τ₀ + (lam_irr - 1) * c_star = 0 := by
      dsimp [c_star]; field_simp [h1mlam_ne]; ring
    have h_diff_num :
        ((τ₀ * v1 + lam_irr * u1 + δ_u v1 u1) - c_star * (v1 - β₀ + δ_v v1 u1)) -
          ((τ₀ * v2 + lam_irr * u2 + δ_u v2 u2) - c_star * (v2 - β₀ + δ_v v2 u2)) =
        lam_irr * b_m * (y1 - y2) + (δ_u v1 u1 - δ_u v2 u2) - c_star * (δ_v v1 u1 - δ_v v2 u2) := by
      dsimp [u1, u2]
      linear_combination (v1 - v2) * h_tangent_cancel
    have hy_diff :
        ((τ₀ * v1 + lam_irr * u1 + δ_u v1 u1) - c_star * (v1 - β₀ + δ_v v1 u1)) / b_next -
          ((τ₀ * v2 + lam_irr * u2 + δ_u v2 u2) - c_star * (v2 - β₀ + δ_v v2 u2)) / b_next =
        (lam_irr * b_m * (y1 - y2) + (δ_u v1 u1 - δ_u v2 u2) -
          c_star * (δ_v v1 u1 - δ_v v2 u2)) / b_next := by
      rw [← sub_div, h_diff_num]
    rw [hy_diff, abs_div, abs_of_pos hb_next_pos]
    have hu_diff : |u1 - u2| ≤ |c_star| * |v1 - v2| + b_m * |y1 - y2| := by
      have heq : u1 - u2 = c_star * (v1 - v2) + b_m * (y1 - y2) := by dsimp [u1, u2]; ring
      rw [heq]
      calc
        |c_star * (v1 - v2) + b_m * (y1 - y2)|
            ≤ |c_star * (v1 - v2)| + |b_m * (y1 - y2)| := abs_add_le _ _
        _ = |c_star| * |v1 - v2| + b_m * |y1 - y2| := by
              rw [abs_mul, abs_mul, abs_of_pos hb_pos]
    have h_rem_abs :
        |(δ_u v1 u1 - δ_u v2 u2) - c_star * (δ_v v1 u1 - δ_v v2 u2)| ≤
          ((L_u + |c_star| * L_v) / b_m) * ((1 + |c_star|) * |v1 - v2| + b_m * |y1 - y2|) := by
      calc
        |(δ_u v1 u1 - δ_u v2 u2) - c_star * (δ_v v1 u1 - δ_v v2 u2)|
            ≤ |δ_u v1 u1 - δ_u v2 u2| + |c_star * (δ_v v1 u1 - δ_v v2 u2)| := abs_sub _ _
        _ = |δ_u v1 u1 - δ_u v2 u2| + |c_star| * |δ_v v1 u1 - δ_v v2 u2| := by rw [abs_mul]
        _ ≤ (L_u / b_m) * (|v1 - v2| + |u1 - u2|) +
              |c_star| * ((L_v / b_m) * (|v1 - v2| + |u1 - u2|)) := by
              linarith [hLip_u v1 u1 v2 u2, mul_le_mul_of_nonneg_left (hLip_v v1 u1 v2 u2) (abs_nonneg c_star)]
        _ = ((L_u + |c_star| * L_v) / b_m) * (|v1 - v2| + |u1 - u2|) := by ring
        _ ≤ ((L_u + |c_star| * L_v) / b_m) * ((1 + |c_star|) * |v1 - v2| + b_m * |y1 - y2|) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              linarith
    have h_num_tri :
        |lam_irr * b_m * (y1 - y2) + (δ_u v1 u1 - δ_u v2 u2) - c_star * (δ_v v1 u1 - δ_v v2 u2)| ≤
          lam_irr * b_m * |y1 - y2| +
            ((L_u + |c_star| * L_v) / b_m) * ((1 + |c_star|) * |v1 - v2| + b_m * |y1 - y2|) := by
      have h_split_tri :
          |lam_irr * b_m * (y1 - y2) + ((δ_u v1 u1 - δ_u v2 u2) - c_star * (δ_v v1 u1 - δ_v v2 u2))| ≤
            |lam_irr * b_m * (y1 - y2)| +
              |(δ_u v1 u1 - δ_u v2 u2) - c_star * (δ_v v1 u1 - δ_v v2 u2)| := abs_add_le _ _
      have h1 : |lam_irr * b_m * (y1 - y2)| = lam_irr * b_m * |y1 - y2| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hlam_nn, abs_of_pos hb_pos]
      have h2 : lam_irr * b_m * (y1 - y2) + (δ_u v1 u1 - δ_u v2 u2) - c_star * (δ_v v1 u1 - δ_v v2 u2) =
          lam_irr * b_m * (y1 - y2) + ((δ_u v1 u1 - δ_u v2 u2) - c_star * (δ_v v1 u1 - δ_v v2 u2)) := by ring
      rw [h2]
      linarith
    have h_inv_next : 1 / b_next ≤ 1 / (γ * b_m) :=
      one_div_le_one_div_of_le (mul_pos hγ_pos hb_pos) hb_next
    have h_rem_div :
        (((L_u + |c_star| * L_v) / b_m) * ((1 + |c_star|) * |v1 - v2| + b_m * |y1 - y2|)) / b_next ≤
          (((L_u + |c_star| * L_v) / γ) / b_m) * |y1 - y2| +
            ((((L_u + |c_star| * L_v) * (1 + |c_star|)) / γ) / b_m ^ 2) * |v1 - v2| := by
      have h_nonneg_num :
          0 ≤ ((L_u + |c_star| * L_v) / b_m) * ((1 + |c_star|) * |v1 - v2| + b_m * |y1 - y2|) := by
        positivity
      calc
        (((L_u + |c_star| * L_v) / b_m) * ((1 + |c_star|) * |v1 - v2| + b_m * |y1 - y2|)) / b_next
            = (((L_u + |c_star| * L_v) / b_m) * ((1 + |c_star|) * |v1 - v2| + b_m * |y1 - y2|)) *
                (1 / b_next) := by ring
        _ ≤ (((L_u + |c_star| * L_v) / b_m) * ((1 + |c_star|) * |v1 - v2| + b_m * |y1 - y2|)) *
              (1 / (γ * b_m)) := mul_le_mul_of_nonneg_left h_inv_next h_nonneg_num
        _ = (((L_u + |c_star| * L_v) / γ) / b_m) * |y1 - y2| +
              ((((L_u + |c_star| * L_v) * (1 + |c_star|)) / γ) / b_m ^ 2) * |v1 - v2| := by
              field_simp [ne_of_gt hb_pos, ne_of_gt hγ_pos]
              ring
    calc
      |lam_irr * b_m * (y1 - y2) + (δ_u v1 u1 - δ_u v2 u2) - c_star * (δ_v v1 u1 - δ_v v2 u2)| / b_next
          ≤ (lam_irr * b_m * |y1 - y2|) / b_next +
              (((L_u + |c_star| * L_v) / b_m) * ((1 + |c_star|) * |v1 - v2| + b_m * |y1 - y2|)) / b_next := by
            rw [← add_div]
            exact div_le_div_of_nonneg_right h_num_tri (le_of_lt hb_next_pos)
      _ ≤ (lam_irr * b_m * |y1 - y2|) / b_next +
            ((((L_u + |c_star| * L_v) / γ) / b_m) * |y1 - y2| +
              ((((L_u + |c_star| * L_v) * (1 + |c_star|)) / γ) / b_m ^ 2) * |v1 - v2|) := by
            linarith
      _ = (lam_irr * (b_m / b_next) + ((L_u + |c_star| * L_v) / γ) / b_m) * |y1 - y2| +
            ((((L_u + |c_star| * L_v) * (1 + |c_star|)) / γ) / b_m ^ 2) * |v1 - v2| := by
            ring

/-- Closed-form coupled two-frame RG contraction (`Section 6.3`, both non-resonant and resonant):
if `0 ≤ y_m`, `0 ≤ x_m ≤ K b_m (y_m + μ^m)`, `y_{m+1} ≤ (λ + C₁ / b_m) y_m + (C₂ / b_m²) x_m`,
and `b_m ≥ b_* > 0`, then with `Λ = λ + (C₁ + C₂ K) / b_*` and `D = C₂ K / b_*`:
- for `Λ ≠ μ`: `y_M ≤ Λ^M y_0 + D (Λ^M - μ^M) / (Λ - μ)`, and
- for `Λ = μ`: `y_M ≤ Λ^M y_0 + D M Λ^(M - 1)` (for `M ≥ 1`, and `y_0` at `M = 0`). -/
public theorem two_frame_rg_coupled_contraction_closed_form
    (y x b : ℕ → ℝ) (lam μ C₁ C₂ K b_star : ℝ)
    (hlam : 0 ≤ lam) (hμ : 0 ≤ μ) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hK : 0 ≤ K)
    (hb_star : 0 < b_star) (hb : ∀ m, b_star ≤ b m)
    (hy_nn : ∀ m, 0 ≤ y m) (_hx_nn : ∀ m, 0 ≤ x m)
    (hx_le : ∀ m, x m ≤ K * b m * (y m + μ ^ m))
    (hy_step : ∀ m, y (m + 1) ≤ (lam + C₁ / b m) * y m + (C₂ / (b m) ^ 2) * x m) :
    let Λ := lam + (C₁ + C₂ * K) / b_star
    let D := (C₂ * K) / b_star
    (∀ m, y (m + 1) ≤ Λ * y m + D * μ ^ m) ∧
      (Λ ≠ μ → ∀ M : ℕ, y M ≤ Λ ^ M * y 0 + D * ((Λ ^ M - μ ^ M) / (Λ - μ))) ∧
      (Λ = μ → ∀ M : ℕ, y M ≤ Λ ^ M * y 0 + (if M = 0 then 0 else D * (M : ℝ) * Λ ^ (M - 1))) := by
  dsimp only
  set Λ := lam + (C₁ + C₂ * K) / b_star
  set D := (C₂ * K) / b_star
  have hΛ_nn : 0 ≤ Λ := by dsimp [Λ]; positivity
  have h_one_step : ∀ m, y (m + 1) ≤ Λ * y m + D * μ ^ m := by
    intro m
    have hbm_pos : 0 < b m := lt_of_lt_of_le hb_star (hb m)
    have h_inv : 1 / b m ≤ 1 / b_star := one_div_le_one_div_of_le hb_star (hb m)
    have h1 : (C₂ / (b m) ^ 2) * x m ≤ (C₂ * K / b m) * (y m + μ ^ m) := by
      calc
        (C₂ / (b m) ^ 2) * x m
            ≤ (C₂ / (b m) ^ 2) * (K * b m * (y m + μ ^ m)) :=
              mul_le_mul_of_nonneg_left (hx_le m) (by positivity)
        _ = (C₂ * K / b m) * (y m + μ ^ m) := by field_simp [ne_of_gt hbm_pos]
    have h2 : y (m + 1) ≤ (lam + (C₁ + C₂ * K) / b m) * y m + (C₂ * K / b m) * μ ^ m := by
      have hs := hy_step m
      have h_alg : (lam + C₁ / b m) * y m + (C₂ * K / b m) * (y m + μ ^ m) =
          (lam + (C₁ + C₂ * K) / b m) * y m + (C₂ * K / b m) * μ ^ m := by
        field_simp [ne_of_gt hbm_pos]; ring
      linarith
    have h3 : (C₁ + C₂ * K) / b m ≤ (C₁ + C₂ * K) / b_star := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h_inv (by positivity : 0 ≤ C₁ + C₂ * K)
    have h4 : C₂ * K / b m ≤ D := by
      dsimp [D]
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left h_inv (by positivity : 0 ≤ C₂ * K)
    have hy_m := hy_nn m
    have hμ_m : 0 ≤ μ ^ m := pow_nonneg hμ m
    calc
      y (m + 1) ≤ (lam + (C₁ + C₂ * K) / b m) * y m + (C₂ * K / b m) * μ ^ m := h2
      _ ≤ (lam + (C₁ + C₂ * K) / b_star) * y m + D * μ ^ m :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith) hy_m)
          (mul_le_mul_of_nonneg_right h4 hμ_m)
  refine ⟨h_one_step, ?_, ?_⟩
  · intro hne M
    induction M with
    | zero => simp
    | succ m ih =>
        have hstep := h_one_step m
        have hmul := mul_le_mul_of_nonneg_left ih hΛ_nn
        have hdiff_ne : Λ - μ ≠ 0 := sub_ne_zero.mpr hne
        have h_ident :
            Λ * (Λ ^ m * y 0 + D * ((Λ ^ m - μ ^ m) / (Λ - μ))) + D * μ ^ m =
              Λ ^ (m + 1) * y 0 + D * ((Λ ^ (m + 1) - μ ^ (m + 1)) / (Λ - μ)) := by
          simp only [pow_succ']
          field_simp [hdiff_ne]
          ring
        linarith
  · intro heq M
    subst heq
    induction M with
    | zero => simp
    | succ m ih =>
        have hstep := h_one_step m
        have hmul := mul_le_mul_of_nonneg_left ih hΛ_nn
        cases m with
        | zero =>
            have hs0 : y 1 ≤ Λ * y 0 + D := by simpa using hstep
            simpa using hs0
        | succ k =>
            have hk_ne : k + 1 ≠ 0 := Nat.succ_ne_zero k
            have hk2_ne : k + 1 + 1 ≠ 0 := Nat.succ_ne_zero (k + 1)
            simp only [hk_ne, hk2_ne, ↓reduceIte, Nat.add_sub_cancel] at hmul ⊢
            have h_ident :
                Λ * (Λ ^ (k + 1) * y 0 + D * ((k + 1 : ℕ) : ℝ) * Λ ^ k) + D * Λ ^ (k + 1) =
                  Λ ^ (k + 2) * y 0 + D * ((k + 2 : ℕ) : ℝ) * Λ ^ (k + 1) := by
              push_cast
              simp only [pow_succ']
              ring
            linarith

/-- Affine 1-loop running summability dichotomy (`Section 7.2`):
for `b_m = B + c (M - m)` (`B > 0`, `c > 0`, `0 ≤ m ≤ M`):
1. `∑_{m=0}^M 1 / b_m ≥ (1 / c) log(1 + c (M + 1) / B)` (diverging as `M → ∞` at fixed `B`), while
2. `∑_{m=0}^M 1 / b_m² ≤ 1 / B² + 1 / (c B)` uniformly for all `M ∈ ℕ`. -/
public theorem affine_running_harmonic_divergence_vs_quadratic_summability
    (B c : ℝ) (hB : 0 < B) (hc : 0 < c) :
    (∀ M : ℕ,
      (1 / c) * Real.log (1 + c * ((M + 1 : ℕ) : ℝ) / B) ≤
        ∑ m ∈ Finset.range (M + 1), 1 / (B + c * ((M - m : ℕ) : ℝ))) ∧
    (∀ M : ℕ,
      (∑ m ∈ Finset.range (M + 1), 1 / (B + c * ((M - m : ℕ) : ℝ)) ^ 2) ≤
        1 / B ^ 2 + 1 / (c * B)) := by
  -- Reindex `k = M - m` via `Finset.sum_range_reflect`:
  have h_reidx1 : ∀ M : ℕ,
      (∑ m ∈ Finset.range (M + 1), 1 / (B + c * ((M - m : ℕ) : ℝ))) =
        ∑ k ∈ Finset.range (M + 1), 1 / (B + c * (k : ℝ)) := by
    intro M
    simpa [Nat.add_sub_cancel_right] using
      (Finset.sum_range_reflect (fun k => 1 / (B + c * (k : ℝ))) (M + 1))
  have h_reidx2 : ∀ M : ℕ,
      (∑ m ∈ Finset.range (M + 1), 1 / (B + c * ((M - m : ℕ) : ℝ)) ^ 2) =
        ∑ k ∈ Finset.range (M + 1), 1 / (B + c * (k : ℝ)) ^ 2 := by
    intro M
    have h := Finset.sum_range_reflect (fun k => 1 / (B + c * (k : ℝ)) ^ 2) (M + 1)
    simp only [Nat.add_sub_cancel_right] at h
    exact h
  refine ⟨?_, ?_⟩
  · intro M
    rw [h_reidx1 M]
    -- Use `log(1 + x) ≤ x` (`Real.log_le_sub_one_of_pos` on `1 + x > 0`):
    -- `(1/c) (log(B + c(k+1)) - log(B + c k)) = (1/c) log(1 + c / (B + c k)) ≤ 1 / (B + c k)`.
    have h_term : ∀ k : ℕ,
        (1 / c) * (Real.log (B + c * ((k + 1 : ℕ) : ℝ)) - Real.log (B + c * (k : ℝ))) ≤
          1 / (B + c * (k : ℝ)) := by
      intro k
      have hBk : 0 < B + c * (k : ℝ) := by positivity
      have hBk1 : 0 < B + c * ((k + 1 : ℕ) : ℝ) := by positivity
      rw [← Real.log_div (ne_of_gt hBk1) (ne_of_gt hBk)]
      have h_log_le : Real.log ((B + c * ((k + 1 : ℕ) : ℝ)) / (B + c * (k : ℝ))) ≤
          (B + c * ((k + 1 : ℕ) : ℝ)) / (B + c * (k : ℝ)) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hBk1 hBk)
      have h_sub_eq :
          (B + c * ((k + 1 : ℕ) : ℝ)) / (B + c * (k : ℝ)) - 1 = c / (B + c * (k : ℝ)) := by
        push_cast
        field_simp [ne_of_gt hBk]
        ring
      rw [h_sub_eq] at h_log_le
      calc
        (1 / c) * Real.log ((B + c * ((k + 1 : ℕ) : ℝ)) / (B + c * (k : ℝ)))
            ≤ (1 / c) * (c / (B + c * (k : ℝ))) :=
              mul_le_mul_of_nonneg_left h_log_le (by positivity)
        _ = 1 / (B + c * (k : ℝ)) := by field_simp [ne_of_gt hc]
    have h_tele : ∀ N : ℕ,
        (∑ k ∈ Finset.range N,
          (1 / c) * (Real.log (B + c * ((k + 1 : ℕ) : ℝ)) - Real.log (B + c * (k : ℝ)))) =
          (1 / c) * (Real.log (B + c * (N : ℝ)) - Real.log B) := by
      intro N
      induction N with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ, ih]
          ring
    calc
      (1 / c) * Real.log (1 + c * ((M + 1 : ℕ) : ℝ) / B)
          = (1 / c) * (Real.log (B + c * ((M + 1 : ℕ) : ℝ)) - Real.log B) := by
            congr 1
            have hBM1 : 0 < B + c * ((M + 1 : ℕ) : ℝ) := by positivity
            rw [← Real.log_div (ne_of_gt hBM1) (ne_of_gt hB)]
            congr 1
            field_simp [ne_of_gt hB]
      _ = ∑ k ∈ Finset.range (M + 1),
            (1 / c) * (Real.log (B + c * ((k + 1 : ℕ) : ℝ)) - Real.log (B + c * (k : ℝ))) :=
            (h_tele (M + 1)).symm
      _ ≤ ∑ k ∈ Finset.range (M + 1), 1 / (B + c * (k : ℝ)) :=
            Finset.sum_le_sum (fun k _ => h_term k)
  · intro M
    rw [h_reidx2 M]
    -- Separate `k = 0` (`1 / B²`) and bound `k + 1 ≥ 1` by telescoping `1/(c(B + c k)) - 1/(c(B + c(k+1)))`!
    induction M with
    | zero =>
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.cast_zero, mul_zero, add_zero]
        have : 0 ≤ 1 / (c * B) := by positivity
        linarith
    | succ N _ =>
        rw [Finset.sum_range_succ']
        have h0_term : 1 / (B + c * ((0 : ℕ) : ℝ)) ^ 2 = 1 / B ^ 2 := by simp
        have h_term2 : ∀ k : ℕ,
            1 / (B + c * ((k + 1 : ℕ) : ℝ)) ^ 2 ≤
              (1 / c) * (1 / (B + c * (k : ℝ)) - 1 / (B + c * ((k + 1 : ℕ) : ℝ))) := by
          intro k
          have hBk : 0 < B + c * (k : ℝ) := by positivity
          have hBk1 : 0 < B + c * ((k + 1 : ℕ) : ℝ) := by positivity
          have h_rhs :
              (1 / c) * (1 / (B + c * (k : ℝ)) - 1 / (B + c * ((k + 1 : ℕ) : ℝ))) =
                1 / ((B + c * (k : ℝ)) * (B + c * ((k + 1 : ℕ) : ℝ))) := by
            push_cast
            field_simp [ne_of_gt hc, ne_of_gt hBk, ne_of_gt hBk1]
            ring
          rw [h_rhs]
          have h_le : (B + c * (k : ℝ)) * (B + c * ((k + 1 : ℕ) : ℝ)) ≤
              (B + c * ((k + 1 : ℕ) : ℝ)) ^ 2 := by
            push_cast
            nlinarith [le_of_lt hc, le_of_lt hBk1]
          exact one_div_le_one_div_of_le (mul_pos hBk hBk1) h_le
        have h_tele2 : ∀ m : ℕ,
            (∑ k ∈ Finset.range m,
              (1 / c) * (1 / (B + c * (k : ℝ)) - 1 / (B + c * ((k + 1 : ℕ) : ℝ)))) =
              (1 / c) * (1 / B - 1 / (B + c * (m : ℝ))) := by
          intro m
          induction m with
          | zero => simp
          | succ r ihr =>
              rw [Finset.sum_range_succ, ihr]
              ring
        have h_tail :
            (∑ k ∈ Finset.range (N + 1), 1 / (B + c * ((k + 1 : ℕ) : ℝ)) ^ 2) ≤ 1 / (c * B) := by
          calc
            (∑ k ∈ Finset.range (N + 1), 1 / (B + c * ((k + 1 : ℕ) : ℝ)) ^ 2)
                ≤ ∑ k ∈ Finset.range (N + 1),
                    (1 / c) * (1 / (B + c * (k : ℝ)) - 1 / (B + c * ((k + 1 : ℕ) : ℝ))) :=
                  Finset.sum_le_sum (fun k _ => h_term2 k)
            _ = (1 / c) * (1 / B - 1 / (B + c * ((N + 1 : ℕ) : ℝ))) := h_tele2 (N + 1)
            _ ≤ (1 / c) * (1 / B) := by
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  have : 0 ≤ 1 / (B + c * ((N + 1 : ℕ) : ℝ)) := by positivity
                  linarith
            _ = 1 / (c * B) := by field_simp [ne_of_gt hc, ne_of_gt hB]
        rw [h0_term]
        linarith

/-- Unconditional 4-point connected cumulant of centered variables `(X₁, X₂, X₃, X₄)` (`E X_j = 0`)
with respect to a linear expectation functional `E`. -/
public def cumulant4Centered {Ω : Type*} [Fintype Ω] (w : Ω → ℝ)
    (X1 X2 X3 X4 : Ω → ℝ) : ℝ :=
  let E : (Ω → ℝ) → ℝ := fun f => ∑ ω : Ω, w ω * f ω
  E (fun ω => X1 ω * X2 ω * X3 ω * X4 ω) -
    E (fun ω => X1 ω * X2 ω) * E (fun ω => X3 ω * X4 ω) -
    E (fun ω => X1 ω * X3 ω) * E (fun ω => X2 ω * X4 ω) -
    E (fun ω => X1 ω * X4 ω) * E (fun ω => X2 ω * X3 ω)

/-- Exact 4-Point Law of Total Cumulance on a product probability space `Ω = V × F`
(stopped-scale coarse field `v ∈ V` with marginal `p v` and conditional fiber distribution `q v f`
satisfying `∑_f q v f = 1`), together with Monograph 5's `Equation (8.1)`, `Corollary 11`, and the
`1/T`-free Relative Error Threshold `B ≥ max(B₀, 2 C_rel, …)` for `r¹⁶ B⁴ G₄ ≥ T / 2 > 0`. -/
public theorem four_point_total_cumulance_and_relative_threshold :
    -- Part A: Exact 15-partition Law of Total Cumulance on `V × F` for centered observables
    (∀ {V F : Type*} [Fintype V] [Fintype F]
      (p : V → ℝ) (q : V → F → ℝ)
      (_hq_sum : ∀ v : V, (∑ f : F, q v f) = 1)
      (X1 X2 X3 X4 : V × F → ℝ),
      let w : V × F → ℝ := fun vf => p vf.1 * q vf.1 vf.2
      let EV : ((V × F) → ℝ) → V → ℝ := fun g v => ∑ f : F, q v f * g (v, f)
      let Ebase : (V → ℝ) → ℝ := fun h => ∑ v : V, p v * h v
      let m1 : V → ℝ := EV X1
      let m2 : V → ℝ := EV X2
      let m3 : V → ℝ := EV X3
      let m4 : V → ℝ := EV X4
      let Y1 : V × F → ℝ := fun vf => X1 vf - m1 vf.1
      let Y2 : V × F → ℝ := fun vf => X2 vf - m2 vf.1
      let Y3 : V × F → ℝ := fun vf => X3 vf - m3 vf.1
      let Y4 : V × F → ℝ := fun vf => X4 vf - m4 vf.1
      let k12 : V → ℝ := EV (fun vf => Y1 vf * Y2 vf)
      let k13 : V → ℝ := EV (fun vf => Y1 vf * Y3 vf)
      let k14 : V → ℝ := EV (fun vf => Y1 vf * Y4 vf)
      let k23 : V → ℝ := EV (fun vf => Y2 vf * Y3 vf)
      let k24 : V → ℝ := EV (fun vf => Y2 vf * Y4 vf)
      let k34 : V → ℝ := EV (fun vf => Y3 vf * Y4 vf)
      let k123 : V → ℝ := EV (fun vf => Y1 vf * Y2 vf * Y3 vf)
      let k124 : V → ℝ := EV (fun vf => Y1 vf * Y2 vf * Y4 vf)
      let k134 : V → ℝ := EV (fun vf => Y1 vf * Y3 vf * Y4 vf)
      let k234 : V → ℝ := EV (fun vf => Y2 vf * Y3 vf * Y4 vf)
      let k1234 : V → ℝ := fun v =>
        EV (fun vf => Y1 vf * Y2 vf * Y3 vf * Y4 vf) v -
          (k12 v * k34 v + k13 v * k24 v + k14 v * k23 v)
      let covV : (V → ℝ) → (V → ℝ) → ℝ := fun a b =>
        Ebase (fun v => a v * b v) - Ebase a * Ebase b
      cumulant4Centered w X1 X2 X3 X4 =
        Ebase k1234 +
        (Ebase (fun v => m1 v * m2 v * m3 v * m4 v) -
          Ebase (fun v => m1 v * m2 v) * Ebase (fun v => m3 v * m4 v) -
          Ebase (fun v => m1 v * m3 v) * Ebase (fun v => m2 v * m4 v) -
          Ebase (fun v => m1 v * m4 v) * Ebase (fun v => m2 v * m3 v)) +
        (Ebase (fun v => m1 v * k234 v) + Ebase (fun v => m2 v * k134 v) +
          Ebase (fun v => m3 v * k124 v) + Ebase (fun v => m4 v * k123 v)) +
        (covV k12 k34 + covV k13 k24 + covV k14 k23) +
        (covV (fun v => m1 v * m2 v) k34 + covV (fun v => m1 v * m3 v) k24 +
          covV (fun v => m1 v * m4 v) k23 + covV (fun v => m2 v * m3 v) k14 +
          covV (fun v => m2 v * m4 v) k13 + covV (fun v => m3 v * m4 v) k12)) ∧
    -- Part B: Absolute vs. Relative Threshold for `G4_norm ≥ T / 2 > 0`
    (∀ (G4_norm T B C_rel C₁ C₂ C₃ : ℝ),
      0 < T → 0 < B → 0 ≤ C_rel → 0 ≤ C₁ → 0 ≤ C₂ → 0 ≤ C₃ →
      |G4_norm - T| ≤ (C_rel / B) * T + (4 * C₁ * C₃ + 3 * C₂ ^ 2) / B ^ 2 +
        (6 * C₁ ^ 2 * C₂) / B ^ 3 + (4 * C₁ ^ 4) / B ^ 4 →
      8 * C_rel ≤ B →
      8 * (4 * C₁ * C₃ + 3 * C₂ ^ 2) ≤ T * B ^ 2 →
      48 * C₁ ^ 2 * C₂ ≤ T * B ^ 3 →
      32 * C₁ ^ 4 ≤ T * B ^ 4 →
      T / 2 ≤ G4_norm) := by
  refine ⟨?_, ?_⟩
  · intro V F _ _ p q hq_sum X1 X2 X3 X4 w EV Ebase m1 m2 m3 m4 Y1 Y2 Y3 Y4 k12 k13 k14 k23 k24
      k34 k123 k124 k134 k234 k1234 covV
    unfold cumulant4Centered
    change (∑ vf : V × F, w vf * (X1 vf * X2 vf * X3 vf * X4 vf)) -
      (∑ vf : V × F, w vf * (X1 vf * X2 vf)) * (∑ vf : V × F, w vf * (X3 vf * X4 vf)) -
      (∑ vf : V × F, w vf * (X1 vf * X3 vf)) * (∑ vf : V × F, w vf * (X2 vf * X4 vf)) -
      (∑ vf : V × F, w vf * (X1 vf * X4 vf)) * (∑ vf : V × F, w vf * (X2 vf * X3 vf)) = _
    -- Tower property on `V × F` and conditional centering `∑_f q v f * (X_j(v,f) - m_j(v)) = 0`!
    have h_tower : ∀ g : V × F → ℝ,
        (∑ vf : V × F, w vf * g vf) = Ebase (EV g) := by
      intro g
      rw [Fintype.sum_prod_type]
      dsimp [w, Ebase, EV]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun f _ => by ring)
    have hY_zero : ∀ (X : V × F → ℝ), ∀ v : V,
        (∑ f : F, q v f * (X (v, f) - EV X v)) = 0 := by
      intro X v
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq_sum v, one_mul]
      dsimp [EV]; ring
    have hY1 : ∀ v, (∑ f : F, q v f * Y1 (v, f)) = 0 := hY_zero X1
    have hY2 : ∀ v, (∑ f : F, q v f * Y2 (v, f)) = 0 := hY_zero X2
    have hY3 : ∀ v, (∑ f : F, q v f * Y3 (v, f)) = 0 := hY_zero X3
    have hY4 : ∀ v, (∑ f : F, q v f * Y4 (v, f)) = 0 := hY_zero X4
    -- Expand `EV(X_a X_b) = m_a m_b + EV(Y_a Y_b)` for any pair `(X_a, m_a, Y_a)` and `(X_b, m_b, Y_b)`:
    have h_pair : ∀ (Xa Xb : V × F → ℝ) (v : V),
        EV (fun vf => Xa vf * Xb vf) v =
          EV Xa v * EV Xb v + EV (fun vf => (Xa vf - EV Xa vf.1) * (Xb vf - EV Xb vf.1)) v := by
      intro Xa Xb v
      have h_id : ∀ f : F,
          q v f * (Xa (v, f) * Xb (v, f)) =
            q v f * (EV Xa v * EV Xb v) +
            EV Xa v * (q v f * (Xb (v, f) - EV Xb v)) +
            EV Xb v * (q v f * (Xa (v, f) - EV Xa v)) +
            q v f * ((Xa (v, f) - EV Xa v) * (Xb (v, f) - EV Xb v)) := fun f => by ring
      dsimp [EV]
      calc
        (∑ f : F, q v f * (Xa (v, f) * Xb (v, f)))
            = ∑ f : F, (q v f * (EV Xa v * EV Xb v) +
                EV Xa v * (q v f * (Xb (v, f) - EV Xb v)) +
                EV Xb v * (q v f * (Xa (v, f) - EV Xa v)) +
                q v f * ((Xa (v, f) - EV Xa v) * (Xb (v, f) - EV Xb v))) :=
              Finset.sum_congr rfl (fun f _ => h_id f)
        _ = (∑ f : F, q v f) * (EV Xa v * EV Xb v) +
              EV Xa v * (∑ f : F, q v f * (Xb (v, f) - EV Xb v)) +
              EV Xb v * (∑ f : F, q v f * (Xa (v, f) - EV Xa v)) +
              ∑ f : F, q v f * ((Xa (v, f) - EV Xa v) * (Xb (v, f) - EV Xb v)) := by
              simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
        _ = _ := by
              rw [hq_sum v, hY_zero Xa v, hY_zero Xb v]
              dsimp [EV]; ring
    -- Expand `EV(X1 X2 X3 X4)` via `X_j = m_j + Y_j`, cancelling the 4 single-`Y_j` linear terms!
    have h_quad : ∀ v : V,
        EV (fun vf => X1 vf * X2 vf * X3 vf * X4 vf) v =
          m1 v * m2 v * m3 v * m4 v +
          (m1 v * m2 v * k34 v + m1 v * m3 v * k24 v + m1 v * m4 v * k23 v +
            m2 v * m3 v * k14 v + m2 v * m4 v * k13 v + m3 v * m4 v * k12 v) +
          (m1 v * k234 v + m2 v * k134 v + m3 v * k124 v + m4 v * k123 v) +
          EV (fun vf => Y1 vf * Y2 vf * Y3 vf * Y4 vf) v := by
      intro v
      have h_pt : ∀ f : F,
          q v f * (X1 (v, f) * X2 (v, f) * X3 (v, f) * X4 (v, f)) =
            q v f * (m1 v * m2 v * m3 v * m4 v) +
            ((m2 v * m3 v * m4 v) * (q v f * Y1 (v, f)) +
              (m1 v * m3 v * m4 v) * (q v f * Y2 (v, f)) +
              (m1 v * m2 v * m4 v) * (q v f * Y3 (v, f)) +
              (m1 v * m2 v * m3 v) * (q v f * Y4 (v, f))) +
            ((m1 v * m2 v) * (q v f * (Y3 (v, f) * Y4 (v, f))) +
              (m1 v * m3 v) * (q v f * (Y2 (v, f) * Y4 (v, f))) +
              (m1 v * m4 v) * (q v f * (Y2 (v, f) * Y3 (v, f))) +
              (m2 v * m3 v) * (q v f * (Y1 (v, f) * Y4 (v, f))) +
              (m2 v * m4 v) * (q v f * (Y1 (v, f) * Y3 (v, f))) +
              (m3 v * m4 v) * (q v f * (Y1 (v, f) * Y2 (v, f)))) +
            (m1 v * (q v f * (Y2 (v, f) * Y3 (v, f) * Y4 (v, f))) +
              m2 v * (q v f * (Y1 (v, f) * Y3 (v, f) * Y4 (v, f))) +
              m3 v * (q v f * (Y1 (v, f) * Y2 (v, f) * Y4 (v, f))) +
              m4 v * (q v f * (Y1 (v, f) * Y2 (v, f) * Y3 (v, f)))) +
            q v f * (Y1 (v, f) * Y2 (v, f) * Y3 (v, f) * Y4 (v, f)) := by
        intro f
        dsimp [Y1, Y2, Y3, Y4]
        ring
      change (∑ f : F, q v f * (X1 (v, f) * X2 (v, f) * X3 (v, f) * X4 (v, f))) = _
      rw [Finset.sum_congr rfl (fun f _ => h_pt f)]
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
        hq_sum v, hY1 v, hY2 v, hY3 v, hY4 v]
      dsimp [k12, k13, k14, k23, k24, k34, k123, k124, k134, k234, EV]
      ring
    -- Apply `h_tower` to all 7 expectations in `cumulant4Centered` and finish by `ring`!
    rw [h_tower (fun vf => X1 vf * X2 vf * X3 vf * X4 vf),
        h_tower (fun vf => X1 vf * X2 vf), h_tower (fun vf => X3 vf * X4 vf),
        h_tower (fun vf => X1 vf * X3 vf), h_tower (fun vf => X2 vf * X4 vf),
        h_tower (fun vf => X1 vf * X4 vf), h_tower (fun vf => X2 vf * X3 vf)]
    have hp12 : EV (fun vf => X1 vf * X2 vf) = fun v => m1 v * m2 v + k12 v :=
      funext (h_pair X1 X2)
    have hp34 : EV (fun vf => X3 vf * X4 vf) = fun v => m3 v * m4 v + k34 v :=
      funext (h_pair X3 X4)
    have hp13 : EV (fun vf => X1 vf * X3 vf) = fun v => m1 v * m3 v + k13 v :=
      funext (h_pair X1 X3)
    have hp24 : EV (fun vf => X2 vf * X4 vf) = fun v => m2 v * m4 v + k24 v :=
      funext (h_pair X2 X4)
    have hp14 : EV (fun vf => X1 vf * X4 vf) = fun v => m1 v * m4 v + k14 v :=
      funext (h_pair X1 X4)
    have hp23 : EV (fun vf => X2 vf * X3 vf) = fun v => m2 v * m3 v + k23 v :=
      funext (h_pair X2 X3)
    have hq4 : EV (fun vf => X1 vf * X2 vf * X3 vf * X4 vf) = fun v =>
        m1 v * m2 v * m3 v * m4 v +
          (m1 v * m2 v * k34 v + m1 v * m3 v * k24 v + m1 v * m4 v * k23 v +
            m2 v * m3 v * k14 v + m2 v * m4 v * k13 v + m3 v * m4 v * k12 v) +
          (m1 v * k234 v + m2 v * k134 v + m3 v * k124 v + m4 v * k123 v) +
          EV (fun vf => Y1 vf * Y2 vf * Y3 vf * Y4 vf) v := funext h_quad
    have hE_add : ∀ a b : V → ℝ, Ebase (fun v => a v + b v) = Ebase a + Ebase b := by
      intro a b; dsimp [Ebase]; simp only [mul_add, Finset.sum_add_distrib]
    have hE_sub : ∀ a b : V → ℝ, Ebase (fun v => a v - b v) = Ebase a - Ebase b := by
      intro a b; dsimp [Ebase]; simp only [mul_sub, Finset.sum_sub_distrib]
    rw [hq4, hp12, hp34, hp13, hp24, hp14, hp23]
    dsimp only [covV, k1234]
    simp only [hE_add, hE_sub]
    ring
  · intro G4_norm T B C_rel C₁ C₂ C₃ hT hB _hCr _hC₁ _hC₂ _hC₃ herr h1 h2 h3 h4
    have hB2 : 0 < B ^ 2 := by positivity
    have hB3 : 0 < B ^ 3 := by positivity
    have hB4 : 0 < B ^ 4 := by positivity
    have t1 : (C_rel / B) * T ≤ T / 8 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hB (by norm_num : (0 : ℝ) < 8)]
      nlinarith
    have t2 : (4 * C₁ * C₃ + 3 * C₂ ^ 2) / B ^ 2 ≤ T / 8 := by
      rw [div_le_div_iff₀ hB2 (by norm_num : (0 : ℝ) < 8)]; linarith
    have t3 : (6 * C₁ ^ 2 * C₂) / B ^ 3 ≤ T / 8 := by
      rw [div_le_div_iff₀ hB3 (by norm_num : (0 : ℝ) < 8)]; linarith
    have t4 : (4 * C₁ ^ 4) / B ^ 4 ≤ T / 8 := by
      rw [div_le_div_iff₀ hB4 (by norm_num : (0 : ℝ) < 8)]; linarith
    have h_abs := (abs_le.mp herr).1
    linarith

/-! ## Section 3: Derivative-Free Convex Secant Speed-Limit, `0.127` Exclusion, Variance Equivalence, & Local SDP Floor -/

/-- Derivative-free convex secant speed-limit inequality & factor-of-2 sharper curvature bound:
for any two convex functions `A, B : ℝ → ℝ` on `ℝ` (`ConvexOn ℝ Set.univ A`, `ConvexOn ℝ Set.univ B`)
with `α = A - B ≥ 0`, and any `β₀ ∈ ℝ`, `δ > 0`, `k > 0`:
1. `α(β₀) - (1 + 1/k) α(β₀ - δ) + (1/k) α(β₀ - (1+k)δ) ≤ A(β₀) - A(β₀ - δ) - (1/k)(A(β₀ - δ) - A(β₀ - (1+k)δ))`.
2. If additionally `A` satisfies the quadratic upper smoothness bound
   `A(x + h) + A(x - h') / ...` — specifically, if `A` has `C¹` derivative `A'` with Lipschitz slope
   `∀ x y, x ≤ y → A' y - A' x ≤ M₂ * (y - x)` (`HasDerivAt A (A' x) x`), then the right-hand side is
   bounded by `((1 + k) / 2) * M₂ * δ²` — **strictly half** of `δ * (A'(β₀) - A'(β₀ - (1+k)δ)) ≤ (1 + k) M₂ δ²`! -/
public theorem convex_secant_renyi_speed_limit_and_sharp_curvature
    (A B : ℝ → ℝ) (_hA_conv : ConvexOn ℝ Set.univ A) (hB_conv : ConvexOn ℝ Set.univ B)
    (β₀ δ k : ℝ) (hδ : 0 < δ) (hk : 0 < k) :
    let α : ℝ → ℝ := fun x => A x - B x
    α β₀ - (1 + 1 / k) * α (β₀ - δ) + (1 / k) * α (β₀ - (1 + k) * δ) ≤
        (A β₀ - A (β₀ - δ)) - (1 / k) * (A (β₀ - δ) - A (β₀ - (1 + k) * δ)) ∧
      (∀ (s_lo s_hi : ℝ),
        (∀ x, β₀ - (1 + k) * δ < x → x ≤ β₀ → A β₀ - A (β₀ - δ) ≤ δ * s_hi) →
        (∀ x, β₀ - (1 + k) * δ ≤ x → x < β₀ → k * δ * s_lo ≤ A (β₀ - δ) - A (β₀ - (1 + k) * δ)) →
        (∀ x, 0 ≤ α x) →
        α β₀ - (1 + 1 / k) * α (β₀ - δ) ≤ δ * (s_hi - s_lo)) ∧
      (∀ (A' : ℝ → ℝ) (M₂ : ℝ),
        0 ≤ M₂ →
        (∀ x, HasDerivAt A (A' x) x) →
        (∀ x y, x ≤ y → A' y - A' x ≤ M₂ * (y - x)) →
        (A β₀ - A (β₀ - δ)) - (1 / k) * (A (β₀ - δ) - A (β₀ - (1 + k) * δ)) ≤
          ((1 + k) / 2) * M₂ * δ ^ 2) := by
  dsimp only
  -- Part 1: Convexity of `B` at `x₀ = β₀ - (1+k)δ`, `x₁ = β₀ - δ = (k/(1+k)) β₀ + (1/(1+k)) x₀`, `x₂ = β₀`.
  have h1pk_pos : 0 < 1 + k := by linarith
  have hw0_nn : 0 ≤ 1 / (1 + k) := by positivity
  have hw2_nn : 0 ≤ k / (1 + k) := by positivity
  have hw_sum : 1 / (1 + k) + k / (1 + k) = 1 := by field_simp [ne_of_gt h1pk_pos]
  have hx_comb :
      (1 / (1 + k)) * (β₀ - (1 + k) * δ) + (k / (1 + k)) * β₀ = β₀ - δ := by
    field_simp [ne_of_gt h1pk_pos]; ring
  have hB_jensen :
      B (β₀ - δ) ≤ (1 / (1 + k)) * B (β₀ - (1 + k) * δ) + (k / (1 + k)) * B β₀ := by
    have h := hB_conv.2 (Set.mem_univ (β₀ - (1 + k) * δ)) (Set.mem_univ β₀) hw0_nn hw2_nn hw_sum
    simp only [smul_eq_mul] at h
    rwa [hx_comb] at h
  have hB_secant :
      0 ≤ (B β₀ - B (β₀ - δ)) - (1 / k) * (B (β₀ - δ) - B (β₀ - (1 + k) * δ)) := by
    have hmul := mul_le_mul_of_nonneg_left hB_jensen (le_of_lt (div_pos h1pk_pos hk))
    have h_alg :
        ((1 + k) / k) * ((1 / (1 + k)) * B (β₀ - (1 + k) * δ) + (k / (1 + k)) * B β₀) -
          ((1 + k) / k) * B (β₀ - δ) =
        (B β₀ - B (β₀ - δ)) - (1 / k) * (B (β₀ - δ) - B (β₀ - (1 + k) * δ)) := by
      field_simp [ne_of_gt hk, ne_of_gt h1pk_pos]; ring
    linarith
  have h_part1 :
      (A β₀ - B β₀) - (1 + 1 / k) * (A (β₀ - δ) - B (β₀ - δ)) +
          (1 / k) * (A (β₀ - (1 + k) * δ) - B (β₀ - (1 + k) * δ)) ≤
        (A β₀ - A (β₀ - δ)) - (1 / k) * (A (β₀ - δ) - A (β₀ - (1 + k) * δ)) := by
    linarith
  refine ⟨h_part1, ?_, ?_⟩
  · intro s_lo s_hi h_hi h_lo hα_nn
    have hs1 : A β₀ - A (β₀ - δ) ≤ δ * s_hi := h_hi β₀ (by nlinarith) le_rfl
    have hs2 : k * δ * s_lo ≤ A (β₀ - δ) - A (β₀ - (1 + k) * δ) :=
      h_lo (β₀ - (1 + k) * δ) le_rfl (by nlinarith)
    have hs2_div : δ * s_lo ≤ (1 / k) * (A (β₀ - δ) - A (β₀ - (1 + k) * δ)) := by
      have := mul_le_mul_of_nonneg_left hs2 (by positivity : 0 ≤ 1 / k)
      have h_cancel : (1 / k) * (k * δ * s_lo) = δ * s_lo := by field_simp [ne_of_gt hk]
      linarith
    have hα0 : 0 ≤ (1 / k) * (A (β₀ - (1 + k) * δ) - B (β₀ - (1 + k) * δ)) :=
      mul_nonneg (by positivity) (hα_nn _)
    linarith
  · intro A' M₂ _hM₂ hderiv hLip
    -- Standard quadratic Taylor upper/lower inequalities from `HasDerivAt` and `A' y - A' x ≤ M₂ (y - x)`:
    -- Let `c = β₀ - δ`.
    -- On `[c, c + δ]`: `g(t) = A(c + t) - A(c) - t A'(c) - (M₂ / 2) t²` has `g'(t) = A'(c+t) - A'(c) - M₂ t ≤ 0`, so `g(δ) ≤ g(0) = 0`.
    -- On `[c - k δ, c]`: `h(t) = A(c) - A(c - t) - t A'(c) + (M₂ / 2) t²` has `h'(t) = A'(c-t) - A'(c) + M₂ t ≥ 0`, so `h(k δ) ≥ h(0) = 0`!
    let c := β₀ - δ
    have h_right : A β₀ - A c ≤ δ * A' c + (M₂ / 2) * δ ^ 2 := by
      let g : ℝ → ℝ := fun t => A (c + t) - A c - t * A' c - (M₂ / 2) * t ^ 2
      have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) δ,
          HasDerivAt g (A' (c + t) - A' c - M₂ * t) t := by
        intro t _
        have h1 : HasDerivAt (fun s => A (c + s)) (A' (c + t) * 1) t :=
          (hderiv (c + t)).comp t ((hasDerivAt_id t).const_add c)
        have h2 : HasDerivAt (fun s => s * A' c) (1 * A' c) t := (hasDerivAt_id t).mul_const (A' c)
        have h3 : HasDerivAt (fun s => (M₂ / 2) * s ^ 2) ((M₂ / 2) * (2 * t ^ (2 - 1) * 1)) t :=
          ((hasDerivAt_id t).pow 2).const_mul (M₂ / 2)
        convert ((h1.sub_const (A c)).sub h2).sub h3 using 1
        ring
      have hg_nonpos : ∀ t ∈ interior (Set.Icc (0 : ℝ) δ), A' (c + t) - A' c - M₂ * t ≤ 0 := by
        intro t ht
        rw [interior_Icc] at ht
        have := hLip c (c + t) (by linarith [ht.1])
        linarith
      have h_anti := antitoneOn_of_deriv_nonpos (convex_Icc 0 δ)
        (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => by rw [interior_Icc] at ht; exact (hg_deriv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have hd := hg_deriv t ⟨le_of_lt (by rw [interior_Icc] at ht; exact ht.1),
            le_of_lt (by rw [interior_Icc] at ht; exact ht.2)⟩
          rw [hd.deriv]
          exact hg_nonpos t ht)
      have h_le := h_anti ⟨le_rfl, le_of_lt hδ⟩ ⟨le_of_lt hδ, le_rfl⟩ (le_of_lt hδ)
      dsimp [g, c] at h_le
      have hc_add : β₀ - δ + δ = β₀ := by ring
      have hc_zero : β₀ - δ + 0 = β₀ - δ := by ring
      rw [hc_add, hc_zero] at h_le
      dsimp [c]
      linarith
    have h_left : k * δ * A' c - (M₂ / 2) * (k * δ) ^ 2 ≤ A c - A (β₀ - (1 + k) * δ) := by
      let f : ℝ → ℝ := fun t => A c - A (c - t) - t * A' c + (M₂ / 2) * t ^ 2
      have hkd : 0 < k * δ := mul_pos hk hδ
      have hf_deriv : ∀ t ∈ Set.Icc (0 : ℝ) (k * δ),
          HasDerivAt f (A' (c - t) - A' c + M₂ * t) t := by
        intro t _
        have h_sub : HasDerivAt (fun s => c - s) (0 - 1) t := (hasDerivAt_const t c).sub (hasDerivAt_id t)
        have h1 : HasDerivAt (fun s => A (c - s)) (A' (c - t) * (0 - 1)) t :=
          (hderiv (c - t)).comp t h_sub
        have h2 : HasDerivAt (fun s => s * A' c) (1 * A' c) t := (hasDerivAt_id t).mul_const (A' c)
        have h3 : HasDerivAt (fun s => (M₂ / 2) * s ^ 2) ((M₂ / 2) * (2 * t ^ (2 - 1) * 1)) t :=
          ((hasDerivAt_id t).pow 2).const_mul (M₂ / 2)
        convert ((hasDerivAt_const t (A c)).sub h1 |>.sub h2).add h3 using 1
        ring
      have hf_nonneg : ∀ t ∈ interior (Set.Icc (0 : ℝ) (k * δ)), 0 ≤ A' (c - t) - A' c + M₂ * t := by
        intro t ht
        rw [interior_Icc] at ht
        have := hLip (c - t) c (by linarith [ht.1])
        linarith
      have h_mono := monotoneOn_of_deriv_nonneg (convex_Icc 0 (k * δ))
        (fun t ht => (hf_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => by rw [interior_Icc] at ht; exact (hf_deriv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).differentiableAt.differentiableWithinAt)
        (fun t ht => by
          have hd := hf_deriv t ⟨le_of_lt (by rw [interior_Icc] at ht; exact ht.1),
            le_of_lt (by rw [interior_Icc] at ht; exact ht.2)⟩
          rw [hd.deriv]
          exact hf_nonneg t ht)
      have h_ge := h_mono ⟨le_rfl, le_of_lt hkd⟩ ⟨le_of_lt hkd, le_rfl⟩ (le_of_lt hkd)
      dsimp [f, c] at h_ge
      have hc_sub : β₀ - δ - k * δ = β₀ - (1 + k) * δ := by ring
      have hc_zero : β₀ - δ - 0 = β₀ - δ := by ring
      rw [hc_sub, hc_zero] at h_ge
      dsimp [c]
      linarith
    have h_left_div : δ * A' c - (M₂ / 2) * k * δ ^ 2 ≤ (1 / k) * (A c - A (β₀ - (1 + k) * δ)) := by
      have hmul := mul_le_mul_of_nonneg_left h_left (by positivity : 0 ≤ 1 / k)
      have h_alg : (1 / k) * (k * δ * A' c - (M₂ / 2) * (k * δ) ^ 2) =
          δ * A' c - (M₂ / 2) * k * δ ^ 2 := by
        field_simp [ne_of_gt hk]
      linarith
    dsimp [c] at h_right h_left_div
    linarith

/-- Unified `0.127` finite-endpoint exclusion threshold (`Corollary 2.1`) and `0.00120 / L⁴`
single-box certification step (`Corollary 2.2`). -/
public theorem unified_0127_endpoint_exclusion_and_000120_step_certificate :
    ((0.121 : ℝ) - 0.060) / (2 * 0.23986) > 0.127 ∧
      (∀ (L : ℝ) (α_b1 α_next F'_lo F'_hi Δb : ℝ),
        0 < L → 0 ≤ Δb → Δb ≤ 0.00120 / L ^ 4 →
        α_b1 ≤ 0.060 → 0 ≤ F'_lo → F'_hi ≤ 6 →
        α_next - (1 + 1 / (20 : ℝ)) * α_b1 ≤ 2 * L ^ 4 * (4 * Δb) * (F'_hi - F'_lo) →
        α_next < 0.121) := by
  refine ⟨by norm_num, ?_⟩
  intro L α_b1 α_next F'_lo F'_hi Δb hL hΔ_nn hΔ_hi hα1 hFlo hFhi hspeed
  have hL4 : 0 < L ^ 4 := by positivity
  have h_prod : L ^ 4 * Δb ≤ 0.00120 := (le_div_iff₀' hL4).mp hΔ_hi
  have h_Fdiff : F'_hi - F'_lo ≤ 6 := by linarith
  have h_rhs : 2 * L ^ 4 * (4 * Δb) * (F'_hi - F'_lo) ≤ 8 * (L ^ 4 * Δb) * 6 := by
    have hnn : 0 ≤ 8 * (L ^ 4 * Δb) := by positivity
    calc
      2 * L ^ 4 * (4 * Δb) * (F'_hi - F'_lo)
          = 8 * (L ^ 4 * Δb) * (F'_hi - F'_lo) := by ring
      _ ≤ 8 * (L ^ 4 * Δb) * 6 := mul_le_mul_of_nonneg_left h_Fdiff hnn
  linarith

/-- Two-sided zero-mode action variance vs. Case I latent-heat equivalence (`Theorem 3(a,b)`):
1. If `F_L ≥ F`, `F(β₀ + h) + F(β₀ - h) - 2 F(β₀) ≥ κ h` (`κ > 0`), `F_L(β₀) - F(β₀) = A_L / V`
   (`A_L > 0, V = L⁴ > 0`), and `F_L(β₀ + h) + F_L(β₀ - h) - 2 F_L(β₀) ≤ h² (V V_max)` at
   `h = 4 A_L / (κ V)`, then `V_max ≥ κ² / (8 A_L)`.
2. For any finite probability distribution `p : Ω → ℝ` (`p ω ≥ 0`, `∑ p ω = 1`), observable
   `X : Ω → ℝ` with `|X ω| ≤ R` (`R ≥ 0`), and real tilt `s ∈ ℝ`, the exponentially tilted
   distribution `p_s ω = p ω exp(s X ω) / Z_s` satisfies `Var_{p_s}(X) ≥ exp(-2 R |s|) Var_p(X)`. -/
public theorem zero_mode_variance_latent_heat_equivalence :
    (∀ (F_L F : ℝ → ℝ) (β₀ κ A_L V V_max : ℝ),
      0 < κ → 0 < A_L → 0 < V →
      (∀ β, F β ≤ F_L β) →
      F_L β₀ - F β₀ = A_L / V →
      (let h := 4 * A_L / (κ * V)
       κ * h ≤ F (β₀ + h) + F (β₀ - h) - 2 * F β₀ ∧
       F_L (β₀ + h) + F_L (β₀ - h) - 2 * F_L β₀ ≤ h ^ 2 * (V * V_max)) →
      κ ^ 2 / (8 * A_L) ≤ V_max) ∧
    (∀ {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (X : Ω → ℝ) (R s : ℝ),
      (∀ ω, 0 ≤ p ω) → (∑ ω : Ω, p ω) = 1 →
      0 ≤ R → (∀ ω, |X ω| ≤ R) →
      let Z_s := ∑ ω : Ω, p ω * Real.exp (s * X ω)
      let μ_0 := ∑ ω : Ω, p ω * X ω
      let var_0 := ∑ ω : Ω, p ω * (X ω - μ_0) ^ 2
      let μ_s := (∑ ω : Ω, p ω * Real.exp (s * X ω) * X ω) / Z_s
      let var_s := (∑ ω : Ω, p ω * Real.exp (s * X ω) * (X ω - μ_s) ^ 2) / Z_s
      Real.exp (-2 * R * |s|) * var_0 ≤ var_s) := by
  refine ⟨?_, ?_⟩
  · intro F_L F β₀ κ A_L V V_max hκ hAL hV hge hgap ⟨hkink, hcurv⟩
    let h := 4 * A_L / (κ * V)
    have hh_pos : 0 < h := by dsimp [h]; positivity
    have h1 : F (β₀ + h) ≤ F_L (β₀ + h) := hge (β₀ + h)
    have h2 : F (β₀ - h) ≤ F_L (β₀ - h) := hge (β₀ - h)
    have h_diff : κ * h - 2 * (A_L / V) ≤ h ^ 2 * (V * V_max) := by linarith
    have h_sub : κ * h - 2 * (A_L / V) = 2 * A_L / V := by
      dsimp [h]; field_simp [ne_of_gt hκ, ne_of_gt hV]; ring
    rw [h_sub] at h_diff
    have h_rhs : h ^ 2 * (V * V_max) = (16 * A_L ^ 2 / (κ ^ 2 * V)) * V_max := by
      dsimp [h]; field_simp [ne_of_gt hκ, ne_of_gt hV]; ring
    rw [h_rhs] at h_diff
    rw [div_le_iff₀ (by positivity : 0 < 8 * A_L)]
    have hmul := mul_le_mul_of_nonneg_left h_diff (by positivity : 0 ≤ κ ^ 2 * V / (2 * A_L))
    have hL : (κ ^ 2 * V / (2 * A_L)) * (2 * A_L / V) = κ ^ 2 := by
      field_simp [ne_of_gt hAL, ne_of_gt hV]
    have hR : (κ ^ 2 * V / (2 * A_L)) * ((16 * A_L ^ 2 / (κ ^ 2 * V)) * V_max) = V_max * (8 * A_L) := by
      field_simp [ne_of_gt hAL, ne_of_gt hV, ne_of_gt hκ]; ring
    linarith
  · intro Ω _ p X R s hp_nn hp_sum hR hX_bdd
    dsimp only
    set Z_s := ∑ ω : Ω, p ω * Real.exp (s * X ω)
    have h_exp_bounds : ∀ ω : Ω,
        Real.exp (-R * |s|) ≤ Real.exp (s * X ω) ∧ Real.exp (s * X ω) ≤ Real.exp (R * |s|) := by
      intro ω
      have h_abs : |s * X ω| ≤ R * |s| := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hX_bdd ω) (abs_nonneg s)
      have h_lu := abs_le.mp h_abs
      exact ⟨Real.exp_le_exp.mpr (by linarith [h_lu.1]), Real.exp_le_exp.mpr h_lu.2⟩
    have hZs_lo : Real.exp (-R * |s|) ≤ Z_s := by
      calc
        Real.exp (-R * |s|)
            = (∑ ω : Ω, p ω) * Real.exp (-R * |s|) := by rw [hp_sum, one_mul]
        _ = ∑ ω : Ω, p ω * Real.exp (-R * |s|) := Finset.sum_mul _ _ _
        _ ≤ ∑ ω : Ω, p ω * Real.exp (s * X ω) :=
              Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (h_exp_bounds ω).1 (hp_nn ω))
    have hZs_hi : Z_s ≤ Real.exp (R * |s|) := by
      calc
        Z_s ≤ ∑ ω : Ω, p ω * Real.exp (R * |s|) :=
          Finset.sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (h_exp_bounds ω).2 (hp_nn ω))
        _ = (∑ ω : Ω, p ω) * Real.exp (R * |s|) := (Finset.sum_mul _ _ _).symm
        _ = Real.exp (R * |s|) := by rw [hp_sum, one_mul]
    have hZs_pos : 0 < Z_s := lt_of_lt_of_le (Real.exp_pos _) hZs_lo
    let μ_0 := ∑ ω : Ω, p ω * X ω
    let var_0 := ∑ ω : Ω, p ω * (X ω - μ_0) ^ 2
    let μ_s := (∑ ω : Ω, p ω * Real.exp (s * X ω) * X ω) / Z_s
    -- Variational property of mean `μ_0`: `var_0 ≤ ∑ ω, p ω * (X ω - μ_s)²`!
    have h_var_min : var_0 ≤ ∑ ω : Ω, p ω * (X ω - μ_s) ^ 2 := by
      have h_decomp :
          (∑ ω : Ω, p ω * (X ω - μ_s) ^ 2) - var_0 = (μ_0 - μ_s) ^ 2 := by
        dsimp [var_0]
        have h_pt : ∀ ω : Ω,
            p ω * (X ω - μ_s) ^ 2 - p ω * (X ω - μ_0) ^ 2 =
              2 * (μ_0 - μ_s) * (p ω * X ω) + (μ_s ^ 2 - μ_0 ^ 2) * p ω := fun ω => by ring
        rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl (fun ω _ => h_pt ω),
          Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp_sum]
        dsimp [μ_0]
        ring
      nlinarith [sq_nonneg (μ_0 - μ_s)]
    have h_num_ge :
        Real.exp (-R * |s|) * var_0 ≤ ∑ ω : Ω, p ω * Real.exp (s * X ω) * (X ω - μ_s) ^ 2 := by
      calc
        Real.exp (-R * |s|) * var_0
            ≤ Real.exp (-R * |s|) * (∑ ω : Ω, p ω * (X ω - μ_s) ^ 2) :=
              mul_le_mul_of_nonneg_left h_var_min (le_of_lt (Real.exp_pos _))
        _ = ∑ ω : Ω, p ω * Real.exp (-R * |s|) * (X ω - μ_s) ^ 2 := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl (fun ω _ => by ring)
        _ ≤ ∑ ω : Ω, p ω * Real.exp (s * X ω) * (X ω - μ_s) ^ 2 := by
              refine Finset.sum_le_sum (fun ω _ => ?_)
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              exact mul_le_mul_of_nonneg_left (h_exp_bounds ω).1 (hp_nn ω)
    rw [le_div_iff₀ hZs_pos]
    have hvar0_nn : 0 ≤ var_0 :=
      Finset.sum_nonneg (fun ω _ => mul_nonneg (hp_nn ω) (sq_nonneg _))
    have h_exp_prod : Real.exp (-2 * R * |s|) * Real.exp (R * |s|) = Real.exp (-R * |s|) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp (-2 * R * |s|) * var_0 * Z_s
          ≤ Real.exp (-2 * R * |s|) * var_0 * Real.exp (R * |s|) :=
            mul_le_mul_of_nonneg_left hZs_hi (by positivity)
      _ = (Real.exp (-2 * R * |s|) * Real.exp (R * |s|)) * var_0 := by ring
      _ = Real.exp (-R * |s|) * var_0 := by rw [h_exp_prod]
      _ ≤ ∑ ω : Ω, p ω * Real.exp (s * X ω) * (X ω - μ_s) ^ 2 := h_num_ge

/-- Local DLR / reflection-positive SDP certificate lower floor (`Theorem 6`):
for any real vector space `E`, convex admissible state set `𝒞 ⊆ E`, linear average-plaquette
functional `u : E → ℝ`, four-orientation symmetry action `σ : Fin 4 → E →ₗ[ℝ] E` preserving both
`𝒞` and `u` (`u (σ μ ω) = u ω`), isotropic `L⁴` state `ω_iso ∈ 𝒞`, and elongated `L³ × 2L` state
`ω_rect ∈ 𝒞` satisfying `12 L⁴ |u(ω_iso) - u(ω_rect)| = |α'_L|` (`L > 0`), the symmetrized state
`ω_avg = (1/4) ∑_μ σ μ ω_rect` belongs to `𝒞` and forces the local-certificate latent-heat floor
`24 |u(ω_iso) - u(ω_avg)| = 2 |α'_L| / L⁴`. -/
public theorem local_dlr_rp_certificate_plaquette_floor
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    (𝒞 : Set E) (hconv : Convex ℝ 𝒞)
    (u : E →ₗ[ℝ] ℝ)
    (σ : Fin 4 → E →ₗ[ℝ] E)
    (hσ_mem : ∀ (μ : Fin 4) {ω : E}, ω ∈ 𝒞 → σ μ ω ∈ 𝒞)
    (hσ_u : ∀ (μ : Fin 4) (ω : E), u (σ μ ω) = u ω)
    (ω_iso ω_rect : E) (h_iso : ω_iso ∈ 𝒞) (h_rect : ω_rect ∈ 𝒞)
    (L α'_L : ℝ) (hL : 0 < L)
    (h_diff : 12 * L ^ 4 * |u ω_iso - u ω_rect| = |α'_L|) :
    let ω_avg : E := ∑ μ : Fin 4, ((1 / 4 : ℝ) • σ μ ω_rect)
    ω_iso ∈ 𝒞 ∧ ω_avg ∈ 𝒞 ∧
      24 * |u ω_iso - u ω_avg| = 2 * |α'_L| / L ^ 4 := by
  dsimp only
  let ω_avg : E := ∑ μ : Fin 4, ((1 / 4 : ℝ) • σ μ ω_rect)
  have h_avg_mem : ω_avg ∈ 𝒞 := by
    refine hconv.sum_mem (fun μ _ => by norm_num) (by simp) ?_
    intro μ _
    exact hσ_mem μ h_rect
  have h_u_avg : u ω_avg = u ω_rect := by
    dsimp [ω_avg]
    rw [map_sum]
    simp only [map_smul, smul_eq_mul, hσ_u, Fin.sum_univ_four]
    ring
  have hL4_ne : L ^ 4 ≠ 0 := ne_of_gt (by positivity : 0 < L ^ 4)
  have h_floor : 24 * |u ω_iso - u ω_avg| = 2 * |α'_L| / L ^ 4 := by
    rw [h_u_avg, eq_div_iff hL4_ne]
    linarith
  exact ⟨h_iso, h_avg_mem, h_floor⟩

end TruthMines.Results.YangMills4DMassGap.ResearchWeld.ConformalCrossRatioRGSpeedLimit
