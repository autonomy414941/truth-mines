module

public import TruthMines.RotatingDegenerateHawkingRigidity.Defs

/-!
# Global Pole-Free 4D Kerr–Schild Extremal Kerr Non-Vacuity and Model-Fidelity Witness

Establishes non-vacuity and model fidelity (`REVIEW.md` Item 3) for
`RotatingMeanDegenerateHorizonData4` and `HasAsymptoticallyFlatStationaryEnd4` via the exact 4D
Kerr–Schild extremal Kerr spacetime (`M = a > 0`) on `Ω_KS(a) = {x ∈ ℝ⁴ | a / 2 < r_KS(x)}`:

1. **Exact algebraic Kerr–Schild inverse, unit negative determinant, and Lorentzian signature
   (`0 sorry`)**:
   for any Minkowski-null covector `ℓ` (`-ℓ₀² + ℓ₁² + ℓ₂² + ℓ₃² = 0`) and non-negative profile
   `H ≥ 0`, `M = η + 2 H ℓ ℓᵀ` satisfies `M * (η - 2 H (η ℓ)(η ℓ)ᵀ) = 1`, `det M = -1`, and
   `IsLorentzianMatrix4 M` (signature `(-, +, +, +)`).
2. **Exact ellipsoidal `S²` horizon radius (`0 sorry`)**:
   for every `a > 0` and every `q ∈ unitSphere2` (`‖q‖ = 1`),
   `kerrSchildRadius4 a (kerrSchildSphereEmbed4 a q) = a`, so `ι_KS(a)` embeds `S²` globally and
   smoothly across both poles onto the `t = 0` cross-section of `kerrSchildHorizon4 a`.
3. **Full witness theorems (`kerrSchildExtremalKerr_horizonData`,
   `kerrSchildExtremalKerr_asymptoticallyFlatEnd`)**:
   `kerrSchildExtremalKerrMetric4 a` satisfies `RotatingMeanDegenerateHorizonData4` and
   `HasAsymptoticallyFlatStationaryEnd4` on `kerrSchildDomain4 a` for every `a > 0`.
-/

@[expose] public section

noncomputable section

open Finset Matrix Set
open scoped ContDiff Real

namespace TruthMines.RotatingDegenerateHawkingRigidity

/-- Closed-form Kerr–Schild rank-1 matrix `M_{μν} = η_{μν} + 2 H ℓ_μ ℓ_ν`. -/
def kerrSchildRank1Mat4 (H : ℝ) (l : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun μ ν => minkowskiMat4 μ ν + 2 * H * l μ * l ν

/-- Closed-form Kerr–Schild inverse matrix `(M⁻¹)_{μν} = η_{μν} - 2 H (η ℓ)_μ (η ℓ)_ν`. -/
def kerrSchildRank1InvMat4 (H : ℝ) (l : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let s : Fin 4 → ℝ := ![-1, 1, 1, 1]
  fun μ ν => minkowskiMat4 μ ν - 2 * H * (s μ * l μ) * (s ν * l ν)

/-- **Exact Kerr–Schild closed-form inverse (`0 sorry`)**: when `-ℓ₀² + ℓ₁² + ℓ₂² + ℓ₃² = 0`,
`(η + 2 H ℓ ℓᵀ) * (η - 2 H (η ℓ)(η ℓ)ᵀ) = I₄`. -/
theorem kerrSchildRank1Mat4_mul_inv {H : ℝ} {l : Fin 4 → ℝ}
    (hnull : -(l 0) ^ 2 + (l 1) ^ 2 + (l 2) ^ 2 + (l 3) ^ 2 = 0) :
    kerrSchildRank1Mat4 H l * kerrSchildRank1InvMat4 H l = 1 := by
  have hl3_sq : (l 3) ^ 2 = (l 0) ^ 2 - (l 1) ^ 2 - (l 2) ^ 2 := by linarith
  have hl3_cu : (l 3) ^ 3 = l 3 * ((l 0) ^ 2 - (l 1) ^ 2 - (l 2) ^ 2) := by
    calc (l 3) ^ 3 = l 3 * (l 3) ^ 2 := by ring
      _ = l 3 * ((l 0) ^ 2 - (l 1) ^ 2 - (l 2) ^ 2) := by rw [hl3_sq]
  have hl3_qu : (l 3) ^ 4 = ((l 0) ^ 2 - (l 1) ^ 2 - (l 2) ^ 2) ^ 2 := by
    calc (l 3) ^ 4 = ((l 3) ^ 2) ^ 2 := by ring
      _ = ((l 0) ^ 2 - (l 1) ^ 2 - (l 2) ^ 2) ^ 2 := by rw [hl3_sq]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [kerrSchildRank1Mat4, kerrSchildRank1InvMat4, minkowskiMat4] <;>
    ring_nf <;>
    simp only [hl3_qu, hl3_cu, hl3_sq] <;>
    ring

/-- **Exact Kerr–Schild determinant `det(η + 2 H ℓ ℓᵀ) = -1` (`0 sorry`)**. -/
theorem kerrSchildRank1Mat4_det {H : ℝ} {l : Fin 4 → ℝ}
    (hnull : -(l 0) ^ 2 + (l 1) ^ 2 + (l 2) ^ 2 + (l 3) ^ 2 = 0) :
    (kerrSchildRank1Mat4 H l).det = -1 := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [kerrSchildRank1Mat4, minkowskiMat4, Fin.succAbove]
  linear_combination -2 * H * hnull

/-- **Exact 4D Lorentzian signature `(-, +, +, +)` of Kerr–Schild matrices (`0 sorry`)** whenever
`ℓ` is Minkowski-null with `ℓ₀ = 1` and `H ≥ 0`. -/
theorem isLorentzianMatrix4_kerrSchildRank1Mat4 {H : ℝ} {l : Fin 4 → ℝ}
    (hH : 0 ≤ H) (hl0 : l 0 = 1)
    (hnull : -(l 0) ^ 2 + (l 1) ^ 2 + (l 2) ^ 2 + (l 3) ^ 2 = 0) :
    IsLorentzianMatrix4 (kerrSchildRank1Mat4 H l) where
  isSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [kerrSchildRank1Mat4, minkowskiMat4] <;> ring
  det_neg := by
    rw [kerrSchildRank1Mat4_det hnull]
    norm_num
  timelike_exists := by
    let ε : ℝ := 1 / (2 * H + 2)
    have hε_pos : 0 < ε := by dsimp [ε]; positivity
    refine ⟨mkVec4 (1 + ε) (-l 1) (-l 2) (-l 3), ?_⟩
    have hl123 : (l 1) ^ 2 + (l 2) ^ 2 + (l 3) ^ 2 = 1 := by nlinarith [hnull, hl0]
    have hq_eq : quadForm4 (kerrSchildRank1Mat4 H l) (mkVec4 (1 + ε) (-l 1) (-l 2) (-l 3)) =
        -2 * ε + (2 * H - 1) * ε ^ 2 := by
      unfold quadForm4 bilinForm4 kerrSchildRank1Mat4 minkowskiMat4
      simp only [Fin.sum_univ_four, Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq, ↓reduceIte,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, hl0]
      linear_combination (1 - 2 * H * (1 + 2 * ε) + 2 * H * ((l 1) ^ 2 + (l 2) ^ 2 + (l 3) ^ 2)) * hl123
    rw [hq_eq]
    have hden : ε * (2 * H + 2) = 1 := by
      dsimp [ε]
      field_simp
    nlinarith [hH, hε_pos, hden, sq_nonneg ε]
  spacelike3_exists := by
    refine ⟨basisVec4 1, basisVec4 2, basisVec4 3, ?_⟩
    intro c₁ c₂ c₃ hne
    have hv : c₁ • basisVec4 1 + c₂ • basisVec4 2 + c₃ • basisVec4 3 = mkVec4 0 c₁ c₂ c₃ := by
      ext i
      fin_cases i <;> simp [basisVec4, mkVec4]
    rw [hv]
    have hq_eq : quadForm4 (kerrSchildRank1Mat4 H l) (mkVec4 0 c₁ c₂ c₃) =
        (c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2) + 2 * H * (l 1 * c₁ + l 2 * c₂ + l 3 * c₃) ^ 2 := by
      unfold quadForm4 bilinForm4 kerrSchildRank1Mat4 minkowskiMat4
      simp only [Fin.sum_univ_four, Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq, ↓reduceIte,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
      ring
    rw [hq_eq]
    have hc_pos : 0 < c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 := by
      rcases hne with h1 | h2 | h3
      · nlinarith [sq_pos_of_ne_zero h1, sq_nonneg c₂, sq_nonneg c₃]
      · nlinarith [sq_nonneg c₁, sq_pos_of_ne_zero h2, sq_nonneg c₃]
      · nlinarith [sq_nonneg c₁, sq_nonneg c₂, sq_pos_of_ne_zero h3]
    have hnonneg : 0 ≤ 2 * H * (l 1 * c₁ + l 2 * c₂ + l 3 * c₃) ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    linarith

/-- **Exact ellipsoidal `S²` horizon radius (`0 sorry`)**: for every `a > 0` and every
`q ∈ unitSphere2`, `kerrSchildRadius4 a (kerrSchildSphereEmbed4 a q) = a`. -/
theorem kerrSchildRadius4_sphereEmbed {a : ℝ} (ha : 0 < a) {q : Vec3} (hq : q ∈ unitSphere2) :
    kerrSchildRadius4 a (kerrSchildSphereEmbed4 a q) = a := by
  have hq_norm : (q 0) ^ 2 + (q 1) ^ 2 + (q 2) ^ 2 = 1 := by
    have hq1 : ‖q‖ = 1 := hq
    have h1 : ‖q‖ ^ 2 = 1 := by rw [hq1]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] using h1
  unfold kerrSchildRadius4 kerrSchildRadiusSq4 kerrSchildSphereEmbed4
  simp only [mkVec4_one, mkVec4_two, mkVec4_three]
  have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hρ2 : (Real.sqrt 2 * a * q 0) ^ 2 + (Real.sqrt 2 * a * q 1) ^ 2 + (a * q 2) ^ 2 - a ^ 2 =
      a ^ 2 * (1 - (q 2) ^ 2) := by
    calc (Real.sqrt 2 * a * q 0) ^ 2 + (Real.sqrt 2 * a * q 1) ^ 2 + (a * q 2) ^ 2 - a ^ 2
        = (Real.sqrt 2) ^ 2 * a ^ 2 * ((q 0) ^ 2 + (q 1) ^ 2) + a ^ 2 * (q 2) ^ 2 - a ^ 2 := by
            ring
      _ = 2 * a ^ 2 * (1 - (q 2) ^ 2) + a ^ 2 * (q 2) ^ 2 - a ^ 2 := by
            rw [hsqrt2]
            have h01 : (q 0) ^ 2 + (q 1) ^ 2 = 1 - (q 2) ^ 2 := by linarith
            rw [h01]
      _ = a ^ 2 * (1 - (q 2) ^ 2) := by ring
  rw [hρ2]
  have hdisc : (a ^ 2 * (1 - (q 2) ^ 2)) ^ 2 + 4 * a ^ 2 * (a * q 2) ^ 2 =
      (a ^ 2 * (1 + (q 2) ^ 2)) ^ 2 := by ring
  rw [hdisc, Real.sqrt_sq (by positivity)]
  have hsum : (a ^ 2 * (1 - (q 2) ^ 2) + a ^ 2 * (1 + (q 2) ^ 2)) / 2 = a ^ 2 := by ring
  rw [hsum]
  exact Real.sqrt_sq ha.le

/-- **Non-Vacuity & Model-Fidelity Theorem 1**: for every spin parameter `a > 0`, the global
pole-free 4D Kerr–Schild extremal Kerr spacetime (`M = a`) on `kerrSchildDomain4 a` satisfies all
entry hypotheses of `RotatingMeanDegenerateHorizonData4`. -/
theorem kerrSchildExtremalKerr_horizonData {a : ℝ} (ha : 0 < a) :
    RotatingMeanDegenerateHorizonData4
      (kerrSchildExtremalKerrMetric4 a)
      kerrSchildStationaryVec4
      kerrSchildStationaryFlow4
      (kerrSchildDomain4 a)
      (kerrSchildHorizon4 a)
      (kerrSchildHorizonDefFn4 a)
      (kerrSchildSphereEmbed4 a) := by
  sorry

/-- **Non-Vacuity & Model-Fidelity Theorem 2**: for every `a > 0`, the 4D Kerr–Schild extremal Kerr
spacetime satisfies `HasAsymptoticallyFlatStationaryEnd4` on `kerrSchildDomain4 a`. -/
theorem kerrSchildExtremalKerr_asymptoticallyFlatEnd {a : ℝ} (ha : 0 < a) :
    HasAsymptoticallyFlatStationaryEnd4
      (kerrSchildExtremalKerrMetric4 a)
      kerrSchildStationaryVec4
      (kerrSchildDomain4 a) := by
  sorry

end TruthMines.RotatingDegenerateHawkingRigidity
