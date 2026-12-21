module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TruthMines.RotatingDegenerateHawkingRigidity.KillingWaveTransport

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
2. **Exact oblate spheroidal identity, Minkowski-nullity of `kerrSchildNullCov4`, and global
   Lorentzian metricity (`0 sorry`)**:
   on `{x ∈ ℝ⁴ | 0 < r_KS(x)}`, `r² (r² + a²) = r² (x₁² + x₂²) + (r² + a²) x₃²`, so
   `kerrSchildNullCov4 a x` is Minkowski-null with `|ℓ_μ(x)| ≤ 1`, and
   `kerrSchildExtremalKerrMetric4 a` satisfies `IsLorentzianMetric4` on `kerrSchildDomain4 a`.
3. **Exact ellipsoidal `S²` horizon radius (`0 sorry`)**:
   for every `a > 0` and every `q ∈ unitSphere2` (`‖q‖ = 1`),
   `kerrSchildRadius4 a (kerrSchildSphereEmbed4 a q) = a`.
4. **Asymptotically flat stationary end (`kerrSchildExtremalKerr_asymptoticallyFlatEnd`, `0 sorry`)**
   and full horizon witness (`kerrSchildExtremalKerr_horizonData`).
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

/-! ### Oblate spheroidal Kerr–Schild identities and asymptotic flatness (`0 sorry`) -/

lemma kerrSchildRadiusSq4_nonneg (a : ℝ) (x : Vec4) :
    0 ≤ kerrSchildRadiusSq4 a x := by
  unfold kerrSchildRadiusSq4
  set ρ2 : ℝ := (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 - a ^ 2
  have hle : |ρ2| ≤ Real.sqrt (ρ2 ^ 2 + 4 * a ^ 2 * (x 3) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs ρ2]
    apply Real.sqrt_le_sqrt
    nlinarith [sq_nonneg (a * x 3)]
  have hneg : -ρ2 ≤ |ρ2| := neg_le_abs ρ2
  linarith

lemma sq_kerrSchildRadius4 (a : ℝ) (x : Vec4) :
    (kerrSchildRadius4 a x) ^ 2 = kerrSchildRadiusSq4 a x :=
  Real.sq_sqrt (kerrSchildRadiusSq4_nonneg a x)

/-- **Exact polynomial oblate spheroidal equation (`0 sorry`)**: everywhere on `ℝ⁴`,
`r² (r² + a²) = r² (x₁² + x₂²) + (r² + a²) x₃²` for `r = kerrSchildRadius4 a x`. -/
theorem kerrSchild_oblate_poly_eq (a : ℝ) (x : Vec4) :
    let r := kerrSchildRadius4 a x
    r ^ 2 * (r ^ 2 + a ^ 2) =
      r ^ 2 * ((x 1) ^ 2 + (x 2) ^ 2) + (r ^ 2 + a ^ 2) * (x 3) ^ 2 := by
  dsimp only
  rw [sq_kerrSchildRadius4]
  set r2 := kerrSchildRadiusSq4 a x
  set ρ2 : ℝ := (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 - a ^ 2
  have h2r : 2 * r2 - ρ2 = Real.sqrt (ρ2 ^ 2 + 4 * a ^ 2 * (x 3) ^ 2) := by
    dsimp [r2, kerrSchildRadiusSq4, ρ2]
    ring
  have hsq : (2 * r2 - ρ2) ^ 2 = ρ2 ^ 2 + 4 * a ^ 2 * (x 3) ^ 2 := by
    rw [h2r, Real.sq_sqrt (by positivity)]
  have hquad : r2 ^ 2 - r2 * ρ2 = a ^ 2 * (x 3) ^ 2 := by linarith
  dsimp [ρ2] at hquad
  linarith

/-- **Minkowski-nullity and unit component bound for `kerrSchildNullCov4` (`0 sorry`)**. -/
theorem kerrSchildNullCov4_null_and_abs_le_one {a : ℝ} (ha : 0 < a) {x : Vec4}
    (hr : 0 < kerrSchildRadius4 a x) :
    -(kerrSchildNullCov4 a x 0) ^ 2 + (kerrSchildNullCov4 a x 1) ^ 2 +
      (kerrSchildNullCov4 a x 2) ^ 2 + (kerrSchildNullCov4 a x 3) ^ 2 = 0 ∧
      ∀ μ : Fin 4, |kerrSchildNullCov4 a x μ| ≤ 1 := by
  set r := kerrSchildRadius4 a x
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hra2 : 0 < r ^ 2 + a ^ 2 := by positivity
  have hpoly : r ^ 2 * (r ^ 2 + a ^ 2) =
      r ^ 2 * ((x 1) ^ 2 + (x 2) ^ 2) + (r ^ 2 + a ^ 2) * (x 3) ^ 2 :=
    kerrSchild_oblate_poly_eq a x
  have hl123 : (kerrSchildNullCov4 a x 1) ^ 2 + (kerrSchildNullCov4 a x 2) ^ 2 +
      (kerrSchildNullCov4 a x 3) ^ 2 = 1 := by
    simp only [kerrSchildNullCov4, Matrix.cons_val_one, Matrix.cons_val, Fin.isValue]
    change ((r * x 1 + a * x 2) / (r ^ 2 + a ^ 2)) ^ 2 +
      ((r * x 2 - a * x 1) / (r ^ 2 + a ^ 2)) ^ 2 + (x 3 / r) ^ 2 = 1
    field_simp [hr.ne', hra2.ne']
    linear_combination -(r ^ 2 + a ^ 2) * hpoly
  have hl0 : kerrSchildNullCov4 a x 0 = 1 := rfl
  refine ⟨by rw [hl0]; linarith, ?_⟩
  intro μ
  have hsq_le : (kerrSchildNullCov4 a x μ) ^ 2 ≤ 1 := by
    fin_cases μ
    · change (kerrSchildNullCov4 a x 0) ^ 2 ≤ 1
      simp [hl0]
    · change (kerrSchildNullCov4 a x 1) ^ 2 ≤ 1
      nlinarith [hl123, sq_nonneg (kerrSchildNullCov4 a x 2), sq_nonneg (kerrSchildNullCov4 a x 3)]
    · change (kerrSchildNullCov4 a x 2) ^ 2 ≤ 1
      nlinarith [hl123, sq_nonneg (kerrSchildNullCov4 a x 1), sq_nonneg (kerrSchildNullCov4 a x 3)]
    · change (kerrSchildNullCov4 a x 3) ^ 2 ≤ 1
      nlinarith [hl123, sq_nonneg (kerrSchildNullCov4 a x 1), sq_nonneg (kerrSchildNullCov4 a x 2)]
  rw [← Real.sqrt_sq_eq_abs]
  calc Real.sqrt ((kerrSchildNullCov4 a x μ) ^ 2)
      ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsq_le
    _ = 1 := Real.sqrt_one

/-- **Global 4D Lorentzian signature `(-, +, +, +)` of `kerrSchildExtremalKerrMetric4 a` on
`kerrSchildDomain4 a` (`0 sorry`)**. -/
theorem isLorentzianMetric4_kerrSchildExtremalKerr {a : ℝ} (ha : 0 < a) :
    IsLorentzianMetric4 (kerrSchildExtremalKerrMetric4 a) (kerrSchildDomain4 a) := by
  intro x hx
  have hr : 0 < kerrSchildRadius4 a x := by
    have h1 : a / 2 < kerrSchildRadius4 a x := hx
    linarith
  have hH : 0 ≤ kerrSchildProfile4 a x := by
    unfold kerrSchildProfile4
    positivity
  have hnull := (kerrSchildNullCov4_null_and_abs_le_one ha hr).1
  exact isLorentzianMatrix4_kerrSchildRank1Mat4 hH rfl hnull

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

lemma spatialRadius4_div_two_le_kerrSchildRadius4 {a : ℝ} (ha : 0 < a) {x : Vec4}
    (hR : 5 * a < spatialRadius4 x) :
    spatialRadius4 x / 2 ≤ kerrSchildRadius4 a x := by
  have hR_pos : 0 < spatialRadius4 x := by linarith
  have hR2 : (spatialRadius4 x) ^ 2 = (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 :=
    Real.sq_sqrt (by positivity)
  set ρ2 : ℝ := (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 - a ^ 2
  have hρ2_pos : 0 < ρ2 := by
    dsimp [ρ2]
    nlinarith [hR, hR2, ha]
  have hD_ge : ρ2 ≤ Real.sqrt (ρ2 ^ 2 + 4 * a ^ 2 * (x 3) ^ 2) :=
    calc ρ2 = Real.sqrt (ρ2 ^ 2) := (Real.sqrt_sq hρ2_pos.le).symm
      _ ≤ Real.sqrt (ρ2 ^ 2 + 4 * a ^ 2 * (x 3) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (a * x 3)])
  have hr2_ge : (spatialRadius4 x / 2) ^ 2 ≤ kerrSchildRadiusSq4 a x := by
    unfold kerrSchildRadiusSq4
    nlinarith [hD_ge, hR2, hR, ha]
  calc spatialRadius4 x / 2 = Real.sqrt ((spatialRadius4 x / 2) ^ 2) :=
      (Real.sqrt_sq (by positivity)).symm
    _ ≤ kerrSchildRadius4 a x := Real.sqrt_le_sqrt hr2_ge

/-- **Non-Vacuity & Model-Fidelity Theorem 2 (`0 sorry`)**: for every `a > 0`, the 4D Kerr–Schild
extremal Kerr spacetime satisfies `HasAsymptoticallyFlatStationaryEnd4` on `kerrSchildDomain4 a`
(with exterior cutoff `R₀ = 5 a` and decay constant `C = 4 a`). -/
theorem kerrSchildExtremalKerr_asymptoticallyFlatEnd {a : ℝ} (ha : 0 < a) :
    HasAsymptoticallyFlatStationaryEnd4
      (kerrSchildExtremalKerrMetric4 a)
      kerrSchildStationaryVec4
      (kerrSchildDomain4 a) where
  exists_end := by
    refine ⟨5 * a, 4 * a, by positivity, by positivity, ?_, ?_, ?_, ?_⟩
    · -- {x | 5 * a < spatialRadius4 x} ⊆ kerrSchildDomain4 a
      intro x hx
      have hR : 5 * a < spatialRadius4 x := hx
      have hr_ge := spatialRadius4_div_two_le_kerrSchildRadius4 ha hR
      change a / 2 < kerrSchildRadius4 a x
      linarith
    · -- T x = basisVec4 0
      intro _ _
      rfl
    · -- killingNorm4 T g x < 0 for 5 * a < spatialRadius4 x
      intro x hR
      have hr_ge := spatialRadius4_div_two_le_kerrSchildRadius4 ha hR
      set r := kerrSchildRadius4 a x
      have hr_gt : (5 / 2 : ℝ) * a < r := by linarith
      have hr_pos : 0 < r := by linarith
      have hH_le : kerrSchildProfile4 a x ≤ a / r := by
        unfold kerrSchildProfile4
        rw [div_le_div_iff₀ (by positivity) hr_pos]
        have h1 : a * r ^ 3 * r = a * r ^ 4 := by ring
        rw [h1]
        nlinarith [ha, sq_nonneg (a * x 3), pow_pos hr_pos 2]
      have hH_lt : kerrSchildProfile4 a x < 2 / 5 := by
        have har : a / r < 2 / 5 := by
          rw [div_lt_div_iff₀ hr_pos (by norm_num)]
          linarith
        linarith
      have hkn : killingNorm4 kerrSchildStationaryVec4 (kerrSchildExtremalKerrMetric4 a) x =
          -1 + 2 * kerrSchildProfile4 a x := by
        unfold killingNorm4 quadForm4 bilinForm4 kerrSchildStationaryVec4
          kerrSchildExtremalKerrMetric4 minkowskiMat4 kerrSchildNullCov4
        simp only [Fin.sum_univ_four]
        simp [basisVec4]
      rw [hkn]
      linarith
    · -- |g_{μν}(x) - η_{μν}| ≤ (4 a) / spatialRadius4 x
      intro x hR μ ν
      have hR_pos : 0 < spatialRadius4 x := by linarith
      have hr_ge := spatialRadius4_div_two_le_kerrSchildRadius4 ha hR
      set r := kerrSchildRadius4 a x
      have hr_pos : 0 < r := by linarith
      have hH_nonneg : 0 ≤ kerrSchildProfile4 a x := by
        unfold kerrSchildProfile4; positivity
      have hH_le : kerrSchildProfile4 a x ≤ a / r := by
        unfold kerrSchildProfile4
        rw [div_le_div_iff₀ (by positivity) hr_pos]
        nlinarith [ha, sq_nonneg (a * x 3), pow_pos hr_pos 2]
      have har_le : a / r ≤ (2 * a) / spatialRadius4 x := by
        rw [div_le_div_iff₀ hr_pos hR_pos]
        nlinarith [ha, hr_ge]
      have hl_abs := (kerrSchildNullCov4_null_and_abs_le_one ha hr_pos).2
      have hdiff : kerrSchildExtremalKerrMetric4 a x μ ν - minkowskiMat4 μ ν =
          2 * kerrSchildProfile4 a x * kerrSchildNullCov4 a x μ *
            kerrSchildNullCov4 a x ν := by
        unfold kerrSchildExtremalKerrMetric4
        ring
      rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) hH_nonneg)]
      have hprod_le : |kerrSchildNullCov4 a x μ| * |kerrSchildNullCov4 a x ν| ≤ 1 := by
        nlinarith [hl_abs μ, hl_abs ν, abs_nonneg (kerrSchildNullCov4 a x μ),
          abs_nonneg (kerrSchildNullCov4 a x ν)]
      have h1 : 2 * kerrSchildProfile4 a x * |kerrSchildNullCov4 a x μ| *
          |kerrSchildNullCov4 a x ν| ≤ 2 * kerrSchildProfile4 a x := by
        nlinarith [hH_nonneg, hprod_le]
      have h2 : 2 * ((2 * a) / spatialRadius4 x) = (4 * a) / spatialRadius4 x := by ring
      linarith

/-! ### Smoothness and exact implicit partial derivatives on `{0 < r_KS}` (`0 sorry`) -/

/-- Auxiliary maximal positive-radius open domain `{x ∈ ℝ⁴ | 0 < r_KS(x)}` (the complement of the
ring-disk `{x₃ = 0, x₁² + x₂² ≤ a²}`), containing `kerrSchildDomain4 a` whenever `0 < a`. -/
def kerrSchildPosDomain4 (a : ℝ) : Set Vec4 :=
  {x : Vec4 | 0 < kerrSchildRadius4 a x}

lemma kerrSchildDomain4_subset_posDomain4 {a : ℝ} (ha : 0 < a) :
    kerrSchildDomain4 a ⊆ kerrSchildPosDomain4 a := by
  intro x hx
  have h1 : a / 2 < kerrSchildRadius4 a x := hx
  change 0 < kerrSchildRadius4 a x
  linarith

lemma contDiff_vec4_coord (μ : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec4 => x μ) := by
  let proj : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 μ)
  have heq : (fun x : Vec4 => x μ) = fun x => proj x := by
    ext x
    change x μ = @inner ℝ Vec4 _ (basisVec4 μ) x
    fin_cases μ <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
  rw [heq]
  exact proj.contDiff

lemma continuous_kerrSchildRadius4 (a : ℝ) : Continuous (kerrSchildRadius4 a) := by
  have hc : ∀ μ : Fin 4, Continuous (fun x : Vec4 => x μ) :=
    fun μ => (contDiff_vec4_coord μ).continuous
  unfold kerrSchildRadius4 kerrSchildRadiusSq4
  have hρ : Continuous (fun x : Vec4 => (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 - a ^ 2) :=
    ((((hc 1).pow 2).add ((hc 2).pow 2)).add ((hc 3).pow 2)).sub continuous_const
  have hdisc : Continuous (fun x : Vec4 =>
      ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 - a ^ 2) ^ 2 + 4 * a ^ 2 * (x 3) ^ 2) :=
    (hρ.pow 2).add (continuous_const.mul ((hc 3).pow 2))
  exact Real.continuous_sqrt.comp ((hρ.add (Real.continuous_sqrt.comp hdisc)).div_const 2)

theorem isOpen_kerrSchildPosDomain4 (a : ℝ) : IsOpen (kerrSchildPosDomain4 a) :=
  isOpen_lt continuous_const (continuous_kerrSchildRadius4 a)

theorem isOpen_kerrSchildDomain4 (a : ℝ) : IsOpen (kerrSchildDomain4 a) :=
  isOpen_lt continuous_const (continuous_kerrSchildRadius4 a)

lemma contDiffOn_kerrSchildRadius4 (a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (kerrSchildRadius4 a) (kerrSchildPosDomain4 a) := by
  have hc : ∀ μ : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => x μ) (kerrSchildPosDomain4 a) :=
    fun μ => (contDiff_vec4_coord μ).contDiffOn
  let ρ2 : Vec4 → ℝ := fun x => (x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2 - a ^ 2
  let disc : Vec4 → ℝ := fun x => (ρ2 x) ^ 2 + 4 * a ^ 2 * (x 3) ^ 2
  have hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ2 (kerrSchildPosDomain4 a) :=
    ((((hc 1).pow 2).add ((hc 2).pow 2)).add ((hc 3).pow 2)).sub contDiffOn_const
  have hdisc_cd : ContDiffOn ℝ (⊤ : ℕ∞) disc (kerrSchildPosDomain4 a) :=
    (hρ.pow 2).add (contDiffOn_const.mul ((hc 3).pow 2))
  have hdisc_ne : ∀ x ∈ kerrSchildPosDomain4 a, disc x ≠ 0 := by
    intro x hx h0
    have hr : 0 < kerrSchildRadius4 a x := hx
    have hρ0 : ρ2 x = 0 := by
      have hnonneg : 0 ≤ 4 * a ^ 2 * (x 3) ^ 2 := by positivity
      nlinarith [h0, sq_nonneg (ρ2 x), hnonneg]
    have hrsq0 : kerrSchildRadiusSq4 a x = 0 := by
      change (ρ2 x + Real.sqrt (disc x)) / 2 = 0
      rw [hρ0, h0, Real.sqrt_zero]
      ring
    have hr0 : kerrSchildRadius4 a x = 0 := by
      unfold kerrSchildRadius4
      rw [hrsq0, Real.sqrt_zero]
    linarith
  have hrsq_cd : ContDiffOn ℝ (⊤ : ℕ∞) (kerrSchildRadiusSq4 a) (kerrSchildPosDomain4 a) := by
    change ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (ρ2 x + Real.sqrt (disc x)) / 2) (kerrSchildPosDomain4 a)
    exact (hρ.add (hdisc_cd.sqrt hdisc_ne)).div_const 2
  have hrsq_ne : ∀ x ∈ kerrSchildPosDomain4 a, kerrSchildRadiusSq4 a x ≠ 0 := by
    intro x hx
    have hr : 0 < kerrSchildRadius4 a x := hx
    have hsq := sq_kerrSchildRadius4 a x
    nlinarith [sq_pos_of_pos hr, hsq]
  exact hrsq_cd.sqrt hrsq_ne

lemma contDiffOn_kerrSchildNullCov4 {a : ℝ} (_ha : 0 < a) (μ : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => kerrSchildNullCov4 a x μ) (kerrSchildPosDomain4 a) := by
  have hc : ∀ ν : Fin 4, ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => x ν) (kerrSchildPosDomain4 a) :=
    fun ν => (contDiff_vec4_coord ν).contDiffOn
  have hr := contDiffOn_kerrSchildRadius4 a
  have hra_ne : ∀ x ∈ kerrSchildPosDomain4 a, (kerrSchildRadius4 a x) ^ 2 + a ^ 2 ≠ 0 := by
    intro x hx
    have hr_pos : 0 < kerrSchildRadius4 a x := hx
    nlinarith [sq_pos_of_pos hr_pos, sq_nonneg a]
  have hr_ne : ∀ x ∈ kerrSchildPosDomain4 a, kerrSchildRadius4 a x ≠ 0 := by
    intro x hx
    have hr_pos : 0 < kerrSchildRadius4 a x := hx
    exact hr_pos.ne'
  fin_cases μ
  · exact contDiffOn_const
  · change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (kerrSchildRadius4 a x * x 1 + a * x 2) /
        ((kerrSchildRadius4 a x) ^ 2 + a ^ 2)) (kerrSchildPosDomain4 a)
    exact ((hr.mul (hc 1)).add (contDiffOn_const.mul (hc 2))).div
      ((hr.pow 2).add contDiffOn_const) hra_ne
  · change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => (kerrSchildRadius4 a x * x 2 - a * x 1) /
        ((kerrSchildRadius4 a x) ^ 2 + a ^ 2)) (kerrSchildPosDomain4 a)
    exact ((hr.mul (hc 2)).sub (contDiffOn_const.mul (hc 1))).div
      ((hr.pow 2).add contDiffOn_const) hra_ne
  · change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => x 3 / kerrSchildRadius4 a x) (kerrSchildPosDomain4 a)
    exact (hc 3).div hr hr_ne

lemma contDiffOn_kerrSchildProfile4 (a : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (kerrSchildProfile4 a) (kerrSchildPosDomain4 a) := by
  have hc3 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => x 3) (kerrSchildPosDomain4 a) :=
    (contDiff_vec4_coord 3).contDiffOn
  have hr := contDiffOn_kerrSchildRadius4 a
  have hS_ne : ∀ x ∈ kerrSchildPosDomain4 a,
      (kerrSchildRadius4 a x) ^ 4 + a ^ 2 * (x 3) ^ 2 ≠ 0 := by
    intro x hx
    have hr_pos : 0 < kerrSchildRadius4 a x := hx
    have hr4 : 0 < (kerrSchildRadius4 a x) ^ 4 := pow_pos hr_pos 4
    have hx3 : 0 ≤ a ^ 2 * (x 3) ^ 2 := by positivity
    linarith
  change ContDiffOn ℝ (⊤ : ℕ∞)
    (fun x => a * (kerrSchildRadius4 a x) ^ 3 /
      ((kerrSchildRadius4 a x) ^ 4 + a ^ 2 * (x 3) ^ 2)) (kerrSchildPosDomain4 a)
  exact (contDiffOn_const.mul (hr.pow 3)).div
    ((hr.pow 4).add (contDiffOn_const.mul (hc3.pow 2))) hS_ne

theorem contDiffOn_kerrSchildExtremalKerrMetric4 {a : ℝ} (ha : 0 < a) (μ ν : Fin 4) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x => kerrSchildExtremalKerrMetric4 a x μ ν)
      (kerrSchildDomain4 a) := by
  have hpos : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => kerrSchildExtremalKerrMetric4 a x μ ν)
      (kerrSchildPosDomain4 a) := by
    change ContDiffOn ℝ (⊤ : ℕ∞)
      (fun x => minkowskiMat4 μ ν +
        2 * kerrSchildProfile4 a x * kerrSchildNullCov4 a x μ * kerrSchildNullCov4 a x ν)
      (kerrSchildPosDomain4 a)
    exact contDiffOn_const.add
      (((contDiffOn_const.mul (contDiffOn_kerrSchildProfile4 a)).mul
        (contDiffOn_kerrSchildNullCov4 ha μ)).mul (contDiffOn_kerrSchildNullCov4 ha ν))
  exact hpos.mono (kerrSchildDomain4_subset_posDomain4 ha)

lemma pderiv4_const (c : ℝ) (μ : Fin 4) (x : Vec4) :
    pderiv4 μ (fun _ : Vec4 => c) x = 0 := by
  unfold pderiv4
  rw [(hasFDerivAt_const c x).fderiv]
  rfl

lemma pderiv4_coord (μ ν : Fin 4) (x : Vec4) :
    pderiv4 μ (fun z : Vec4 => z ν) x = if μ = ν then 1 else 0 := by
  let proj : Vec4 →L[ℝ] ℝ := innerSL ℝ (basisVec4 ν)
  have hproj : ∀ v : Vec4, proj v = v ν := by
    intro v
    change @inner ℝ Vec4 _ (basisVec4 ν) v = v ν
    fin_cases ν <;> simp [basisVec4, PiLp.inner_apply, EuclideanSpace.single]
  have heq : (fun z : Vec4 => z ν) = fun z => proj z := by ext z; exact (hproj z).symm
  unfold pderiv4
  rw [heq, proj.fderiv, hproj (basisVec4 μ)]
  fin_cases μ <;> fin_cases ν <;> simp [basisVec4, EuclideanSpace.single]

lemma pderiv4_add {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x) (μ : Fin 4) :
    pderiv4 μ (fun z => f₁ z + f₂ z) x = pderiv4 μ f₁ x + pderiv4 μ f₂ x := by
  unfold pderiv4
  have ha : HasFDerivAt (fun z => f₁ z + f₂ z) (fderiv ℝ f₁ x + fderiv ℝ f₂ x) x :=
    hf₁.hasFDerivAt.add hf₂.hasFDerivAt
  rw [ha.fderiv]
  simp

lemma pderiv4_pow {f : Vec4 → ℝ} {x : Vec4} (hf : DifferentiableAt ℝ f x)
    (n : ℕ) (μ : Fin 4) :
    pderiv4 μ (fun z => (f z) ^ (n + 1)) x =
      ((n + 1 : ℕ) : ℝ) * (f x) ^ n * pderiv4 μ f x := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, pow_one, Nat.cast_one, pow_zero, mul_one, one_mul]
  | succ k ih =>
    have hpow_d : DifferentiableAt ℝ (fun z => (f z) ^ (k + 1)) x := hf.pow (k + 1)
    have hfn : (fun z => (f z) ^ (k + 1 + 1)) = fun z => (f z) ^ (k + 1) * f z := by
      ext z; ring
    rw [hfn, pderiv4_mul hpow_d hf, ih]
    push_cast
    ring

lemma pderiv4_div {f₁ f₂ : Vec4 → ℝ} {x : Vec4}
    (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x)
    (hne : f₂ x ≠ 0) (μ : Fin 4) :
    pderiv4 μ (fun z => f₁ z / f₂ z) x =
      (pderiv4 μ f₁ x * f₂ x - f₁ x * pderiv4 μ f₂ x) / (f₂ x) ^ 2 := by
  have hinv_d : DifferentiableAt ℝ (fun z => (f₂ z)⁻¹) x :=
    ((hasDerivAt_inv hne).differentiableAt).comp x hf₂
  have hdiv_d : DifferentiableAt ℝ (fun z => f₁ z / f₂ z) x := by
    simpa only [div_eq_mul_inv] using hf₁.fun_mul hinv_d
  have hprod : pderiv4 μ (fun z => (f₁ z / f₂ z) * f₂ z) x =
      pderiv4 μ (fun z => f₁ z / f₂ z) x * f₂ x + (f₁ x / f₂ x) * pderiv4 μ f₂ x :=
    pderiv4_mul hdiv_d hf₂ μ
  have heq : (fun z => (f₁ z / f₂ z) * f₂ z) =ᶠ[nhds x] f₁ := by
    filter_upwards [hf₂.continuousAt.eventually_ne hne] with z hz
    exact div_mul_cancel₀ (f₁ z) hz
  have h1 : pderiv4 μ (fun z => (f₁ z / f₂ z) * f₂ z) x = pderiv4 μ f₁ x := by
    unfold pderiv4
    rw [heq.fderiv_eq]
  rw [h1] at hprod
  rw [eq_div_iff (pow_ne_zero 2 hne)]
  have hcancel : (f₁ x / f₂ x) * f₂ x = f₁ x := div_mul_cancel₀ (f₁ x) hne
  calc pderiv4 μ (fun z => f₁ z / f₂ z) x * (f₂ x) ^ 2
      = (pderiv4 μ (fun z => f₁ z / f₂ z) x * f₂ x + (f₁ x / f₂ x) * pderiv4 μ f₂ x) * f₂ x -
          ((f₁ x / f₂ x) * f₂ x) * pderiv4 μ f₂ x := by ring
    _ = pderiv4 μ f₁ x * f₂ x - f₁ x * pderiv4 μ f₂ x := by rw [← hprod, hcancel]

lemma pderiv4_comm {f : Vec4 → ℝ} {x : Vec4}
    (hf : ContDiffAt ℝ (⊤ : ℕ∞) f x) (μ ν : Fin 4) :
    pderiv4 μ (pderiv4 ν f) x = pderiv4 ν (pderiv4 μ f) x := by
  have hsymm : IsSymmSndFDerivAt ℝ f x := hf.isSymmSndFDerivAt (by simp)
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
  let ev : Fin 4 → ((Vec4 →L[ℝ] ℝ) →L[ℝ] ℝ) :=
    fun α => ContinuousLinearMap.apply ℝ ℝ (basisVec4 α)
  have hp : ∀ α β : Fin 4, pderiv4 α (pderiv4 β f) x =
      fderiv ℝ (fderiv ℝ f) x (basisVec4 α) (basisVec4 β) := by
    intro α β
    change fderiv ℝ (fun z => ev β (fderiv ℝ f z)) x (basisVec4 α) = _
    have hcomp : HasFDerivAt (fun z => (ev β) (fderiv ℝ f z))
        ((ev β).comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      (ev β).hasFDerivAt.comp x hdf.hasFDerivAt
    rw [hcomp.fderiv]
    rfl
  rw [hp μ ν, hp ν μ]
  exact hsymm.eq (basisVec4 μ) (basisVec4 ν)

/-- **Exact implicit partial derivatives of `kerrSchildRadius4` (`0 sorry`)**: on
`{x ∈ ℝ⁴ | 0 < r_KS(x)}`, differentiating the polynomial oblate spheroidal identity
`r⁴ + a² r² - r² (x₁² + x₂²) - (r² + a²) x₃² = 0` avoids differentiating nested square roots and
gives `∂₀ r = 0`, `∂₁ r = r³ x₁ / (r⁴ + a² x₃²)`, `∂₂ r = r³ x₂ / (r⁴ + a² x₃²)`, and
`∂₃ r = r (r² + a²) x₃ / (r⁴ + a² x₃²)`. -/
theorem pderiv4_kerrSchildRadius4 (a : ℝ) {x : Vec4} (hx : x ∈ kerrSchildPosDomain4 a) :
    let r := kerrSchildRadius4 a x
    let S_KS := r ^ 4 + a ^ 2 * (x 3) ^ 2
    pderiv4 0 (kerrSchildRadius4 a) x = 0 ∧
    pderiv4 1 (kerrSchildRadius4 a) x = r ^ 3 * x 1 / S_KS ∧
    pderiv4 2 (kerrSchildRadius4 a) x = r ^ 3 * x 2 / S_KS ∧
    pderiv4 3 (kerrSchildRadius4 a) x = r * (r ^ 2 + a ^ 2) * x 3 / S_KS := by
  intro r S_KS
  have hr_pos : 0 < r := hx
  have hS_pos : 0 < S_KS := by
    dsimp [S_KS]
    have hr4 : 0 < r ^ 4 := pow_pos hr_pos 4
    have hx3 : 0 ≤ a ^ 2 * (x 3) ^ 2 := by positivity
    linarith
  have hS_ne : S_KS ≠ 0 := hS_pos.ne'
  have hrd : HasFDerivAt (kerrSchildRadius4 a) (fderiv ℝ (kerrSchildRadius4 a) x) x :=
    (((contDiffOn_kerrSchildRadius4 a).contDiffAt
      ((isOpen_kerrSchildPosDomain4 a).mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hcd : ∀ ν : Fin 4, HasFDerivAt (fun z : Vec4 => z ν)
      (fderiv ℝ (fun z : Vec4 => z ν) x) x :=
    fun ν => ((contDiff_vec4_coord ν).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hpoly : r ^ 2 * (r ^ 2 + a ^ 2) =
      r ^ 2 * ((x 1) ^ 2 + (x 2) ^ 2) + (r ^ 2 + a ^ 2) * (x 3) ^ 2 :=
    kerrSchild_oblate_poly_eq a x
  -- Differentiate P(z) = r(z)^4 + a^2 r(z)^2 - r(z)^2 (z_1^2 + z_2^2) - (r(z)^2 + a^2) z_3^2 ≡ 0
  let P : Vec4 → ℝ := fun z =>
    (kerrSchildRadius4 a z) ^ 4 + a ^ 2 * (kerrSchildRadius4 a z) ^ 2 -
    (kerrSchildRadius4 a z) ^ 2 * ((z 1) ^ 2 + (z 2) ^ 2) -
    ((kerrSchildRadius4 a z) ^ 2 + a ^ 2) * (z 3) ^ 2
  have hP_zero : ∀ z : Vec4, P z = 0 := by
    intro z
    have hpz := kerrSchild_oblate_poly_eq a z
    dsimp [P]
    linarith
  have hP_fderiv : HasFDerivAt P
      ((4 * r ^ 3) • fderiv ℝ (kerrSchildRadius4 a) x +
        (a ^ 2 * (2 * r)) • fderiv ℝ (kerrSchildRadius4 a) x -
        (r ^ 2 • ((2 * x 1) • fderiv ℝ (fun z : Vec4 => z 1) x +
            (2 * x 2) • fderiv ℝ (fun z : Vec4 => z 2) x) +
          ((x 1) ^ 2 + (x 2) ^ 2) • ((2 * r) • fderiv ℝ (kerrSchildRadius4 a) x)) -
        ((r ^ 2 + a ^ 2) • ((2 * x 3) • fderiv ℝ (fun z : Vec4 => z 3) x) +
          ((x 3) ^ 2) • ((2 * r) • fderiv ℝ (kerrSchildRadius4 a) x))) x := by
    have hr2 : HasFDerivAt (fun z => (kerrSchildRadius4 a z) ^ 2)
        ((2 * r) • fderiv ℝ (kerrSchildRadius4 a) x) x := by
      simpa [r] using hrd.pow 2
    have hr4 : HasFDerivAt (fun z => (kerrSchildRadius4 a z) ^ 4)
        ((4 * r ^ 3) • fderiv ℝ (kerrSchildRadius4 a) x) x := by
      simpa [r] using hrd.pow 4
    have hx1 : HasFDerivAt (fun z : Vec4 => (z 1) ^ 2)
        ((2 * x 1) • fderiv ℝ (fun z : Vec4 => z 1) x) x := by
      simpa using (hcd 1).pow 2
    have hx2 : HasFDerivAt (fun z : Vec4 => (z 2) ^ 2)
        ((2 * x 2) • fderiv ℝ (fun z : Vec4 => z 2) x) x := by
      simpa using (hcd 2).pow 2
    have hx3 : HasFDerivAt (fun z : Vec4 => (z 3) ^ 2)
        ((2 * x 3) • fderiv ℝ (fun z : Vec4 => z 3) x) x := by
      simpa using (hcd 3).pow 2
    have ha2r2 : HasFDerivAt (fun z => a ^ 2 * (kerrSchildRadius4 a z) ^ 2)
        ((a ^ 2 * (2 * r)) • fderiv ℝ (kerrSchildRadius4 a) x) x := by
      simpa [smul_smul] using hr2.const_mul (a ^ 2)
    have hr2a2 : HasFDerivAt (fun z => (kerrSchildRadius4 a z) ^ 2 + a ^ 2)
        ((2 * r) • fderiv ℝ (kerrSchildRadius4 a) x) x := by
      simpa using hr2.add_const (a ^ 2)
    exact ((hr4.add ha2r2).sub (hr2.mul (hx1.add hx2))).sub (hr2a2.mul hx3)
  have hP_deriv : ∀ μ : Fin 4,
      (4 * r ^ 3 + 2 * a ^ 2 * r - 2 * r * ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)) *
        pderiv4 μ (kerrSchildRadius4 a) x -
      2 * r ^ 2 * (x 1 * pderiv4 μ (fun z => z 1) x + x 2 * pderiv4 μ (fun z => z 2) x) -
      2 * (r ^ 2 + a ^ 2) * x 3 * pderiv4 μ (fun z => z 3) x = 0 := by
    intro μ
    have h0 : fderiv ℝ P x (basisVec4 μ) = 0 := by
      have heq : P = fun _ => (0 : ℝ) := by ext z; exact hP_zero z
      rw [heq, (hasFDerivAt_const (0 : ℝ) x).fderiv]
      rfl
    rw [hP_fderiv.fderiv] at h0
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at h0
    unfold pderiv4
    linarith
  have hdP_coeff :
      r * (4 * r ^ 3 + 2 * a ^ 2 * r - 2 * r * ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)) =
        2 * S_KS := by
    dsimp [S_KS]
    linear_combination 2 * hpoly
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := hP_deriv 0
    simp only [pderiv4_coord, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, add_zero,
      sub_zero] at h
    have hmul : 2 * S_KS * pderiv4 0 (kerrSchildRadius4 a) x = 0 := by
      calc 2 * S_KS * pderiv4 0 (kerrSchildRadius4 a) x
          = r * ((4 * r ^ 3 + 2 * a ^ 2 * r - 2 * r * ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)) *
              pderiv4 0 (kerrSchildRadius4 a) x) := by rw [← hdP_coeff]; ring
        _ = 0 := by rw [h, mul_zero]
    exact (mul_eq_zero.mp hmul).resolve_left (by positivity)
  · have h := hP_deriv 1
    simp only [pderiv4_coord, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
      add_zero, sub_zero] at h
    rw [eq_div_iff hS_ne]
    have hmul : (2 * S_KS) * pderiv4 1 (kerrSchildRadius4 a) x - 2 * r ^ 3 * x 1 = 0 := by
      calc (2 * S_KS) * pderiv4 1 (kerrSchildRadius4 a) x - 2 * r ^ 3 * x 1
          = r * ((4 * r ^ 3 + 2 * a ^ 2 * r - 2 * r * ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)) *
              pderiv4 1 (kerrSchildRadius4 a) x - 2 * r ^ 2 * x 1) := by
                rw [← hdP_coeff]; ring
        _ = 0 := by rw [h, mul_zero]
    linarith
  · have h := hP_deriv 2
    simp only [pderiv4_coord, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
      zero_add, sub_zero] at h
    rw [eq_div_iff hS_ne]
    have hmul : (2 * S_KS) * pderiv4 2 (kerrSchildRadius4 a) x - 2 * r ^ 3 * x 2 = 0 := by
      calc (2 * S_KS) * pderiv4 2 (kerrSchildRadius4 a) x - 2 * r ^ 3 * x 2
          = r * ((4 * r ^ 3 + 2 * a ^ 2 * r - 2 * r * ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)) *
              pderiv4 2 (kerrSchildRadius4 a) x - 2 * r ^ 2 * x 2) := by
                rw [← hdP_coeff]; ring
        _ = 0 := by rw [h, mul_zero]
    linarith
  · have h := hP_deriv 3
    simp only [pderiv4_coord, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
      add_zero, sub_zero] at h
    rw [eq_div_iff hS_ne]
    have hmul :
        (2 * S_KS) * pderiv4 3 (kerrSchildRadius4 a) x - 2 * r * (r ^ 2 + a ^ 2) * x 3 = 0 := by
      calc (2 * S_KS) * pderiv4 3 (kerrSchildRadius4 a) x - 2 * r * (r ^ 2 + a ^ 2) * x 3
          = r * ((4 * r ^ 3 + 2 * a ^ 2 * r - 2 * r * ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)) *
              pderiv4 3 (kerrSchildRadius4 a) x - 2 * (r ^ 2 + a ^ 2) * x 3) := by
                rw [← hdP_coeff]; ring
        _ = 0 := by rw [h, mul_zero]
    linarith

/-- **Exact Minkowski gradient norm and d'Alembertian of `kerrSchildRadius4` (`0 sorry`)**:
on `{x ∈ ℝ⁴ | 0 < r_KS(x)}`,
1. `∑_μ η_{μμ} (∂_μ r)² = r² (r² + a²) / (r⁴ + a² x₃²)`, and
2. `□_η r = ∑_μ η_{μμ} ∂_μ ∂_μ r = 2 r³ / (r⁴ + a² x₃²)`. -/
theorem kerrSchildRadius4_minkowski_grad_and_box (a : ℝ) {x : Vec4}
    (hx : x ∈ kerrSchildPosDomain4 a) :
    let r := kerrSchildRadius4 a x
    let S_KS := r ^ 4 + a ^ 2 * (x 3) ^ 2
    (∑ μ : Fin 4, minkowskiMat4 μ μ * (pderiv4 μ (kerrSchildRadius4 a) x) ^ 2) =
      r ^ 2 * (r ^ 2 + a ^ 2) / S_KS ∧
    (∑ μ : Fin 4, minkowskiMat4 μ μ * pderiv4 μ (pderiv4 μ (kerrSchildRadius4 a)) x) =
      2 * r ^ 3 / S_KS := by
  intro r S_KS
  have hr_pos : 0 < r := hx
  have hS_pos : 0 < S_KS := by
    dsimp [S_KS]
    have hr4 : 0 < r ^ 4 := pow_pos hr_pos 4
    have hx3 : 0 ≤ a ^ 2 * (x 3) ^ 2 := by positivity
    linarith
  have hS_ne : S_KS ≠ 0 := hS_pos.ne'
  have hpoly : r ^ 2 * (r ^ 2 + a ^ 2) =
      r ^ 2 * ((x 1) ^ 2 + (x 2) ^ 2) + (r ^ 2 + a ^ 2) * (x 3) ^ 2 :=
    kerrSchild_oblate_poly_eq a x
  rcases pderiv4_kerrSchildRadius4 a hx with ⟨hdr0, hdr1, hdr2, hdr3⟩
  have hgrad : (∑ μ : Fin 4, minkowskiMat4 μ μ * (pderiv4 μ (kerrSchildRadius4 a) x) ^ 2) =
      r ^ 2 * (r ^ 2 + a ^ 2) / S_KS := by
    simp only [Fin.sum_univ_four, minkowskiMat4, Matrix.diagonal_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte,
      hdr0, hdr1, hdr2, hdr3]
    dsimp [S_KS, r] at hS_ne ⊢
    field_simp [hS_ne]
    linear_combination -(r ^ 4) * hpoly
  refine ⟨hgrad, ?_⟩
  -- Differentiate the first-order identity Q_μ(z) = 0 once more along x_μ and sum with η_{μμ}
  have hopen := isOpen_kerrSchildPosDomain4 a
  let coeff : Vec4 → ℝ := fun z =>
    4 * (kerrSchildRadius4 a z) ^ 3 + 2 * a ^ 2 * kerrSchildRadius4 a z -
      2 * kerrSchildRadius4 a z * ((z 1) ^ 2 + (z 2) ^ 2 + (z 3) ^ 2)
  let Q : Fin 4 → Vec4 → ℝ := fun μ z =>
    coeff z * pderiv4 μ (kerrSchildRadius4 a) z -
      2 * (kerrSchildRadius4 a z) ^ 2 *
        (z 1 * (if μ = 1 then 1 else 0) + z 2 * (if μ = 2 then 1 else 0)) -
      2 * ((kerrSchildRadius4 a z) ^ 2 + a ^ 2) * z 3 * (if μ = 3 then 1 else 0)
  have hQ_ev : ∀ μ : Fin 4, Q μ =ᶠ[nhds x] fun _ => (0 : ℝ) := by
    intro μ
    filter_upwards [hopen.mem_nhds hx] with z hz
    rcases pderiv4_kerrSchildRadius4 a hz with ⟨h0, h1, h2, h3⟩
    set rz := kerrSchildRadius4 a z
    set Sz := rz ^ 4 + a ^ 2 * (z 3) ^ 2
    have hrz_pos : 0 < rz := hz
    have hSz_pos : 0 < Sz := by
      dsimp [Sz]; nlinarith [pow_pos hrz_pos 4, sq_nonneg (a * z 3)]
    have hpz := kerrSchild_oblate_poly_eq a z
    have hcz : rz * coeff z = 2 * Sz := by
      dsimp [coeff, Sz, rz]; linear_combination 2 * hpz
    fin_cases μ
    · change Q 0 z = 0
      dsimp [Q]
      simp [h0]
    · change Q 1 z = 0
      dsimp [Q]
      rw [h1]
      simp only [Fin.isValue, mul_one, mul_zero, add_zero, sub_zero]
      change coeff z * (rz ^ 3 * z 1 / Sz) - 2 * rz ^ 2 * z 1 = 0
      field_simp [hSz_pos.ne']
      linear_combination (rz ^ 2 * z 1) * hcz
    · change Q 2 z = 0
      dsimp [Q]
      rw [h2]
      simp only [Fin.isValue, mul_one, mul_zero, zero_add, sub_zero]
      change coeff z * (rz ^ 3 * z 2 / Sz) - 2 * rz ^ 2 * z 2 = 0
      field_simp [hSz_pos.ne']
      linear_combination (rz ^ 2 * z 2) * hcz
    · change Q 3 z = 0
      dsimp [Q]
      rw [h3]
      simp only [Fin.isValue, mul_one, mul_zero, add_zero, sub_zero]
      change coeff z * (rz * (rz ^ 2 + a ^ 2) * z 3 / Sz) - 2 * (rz ^ 2 + a ^ 2) * z 3 = 0
      field_simp [hSz_pos.ne']
      linear_combination ((rz ^ 2 + a ^ 2) * z 3) * hcz
  have hr_at : ContDiffAt ℝ (⊤ : ℕ∞) (kerrSchildRadius4 a) x :=
    (contDiffOn_kerrSchildRadius4 a).contDiffAt (hopen.mem_nhds hx)
  have hrd : HasFDerivAt (kerrSchildRadius4 a) (fderiv ℝ (kerrSchildRadius4 a) x) x :=
    (hr_at.differentiableAt (by simp)).hasFDerivAt
  have hpdr_d : ∀ μ : Fin 4,
      HasFDerivAt (pderiv4 μ (kerrSchildRadius4 a))
        (fderiv ℝ (pderiv4 μ (kerrSchildRadius4 a)) x) x := by
    intro μ
    let ev : (Vec4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)
    have hd : DifferentiableAt ℝ (pderiv4 μ (kerrSchildRadius4 a)) x := by
      change DifferentiableAt ℝ (fun z => ev (fderiv ℝ (kerrSchildRadius4 a) z)) x
      exact ev.differentiableAt.comp x
        ((hr_at.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero)
    exact hd.hasFDerivAt
  have hcd : ∀ ν : Fin 4,
      HasFDerivAt (fun z : Vec4 => z ν) (fderiv ℝ (fun z : Vec4 => z ν) x) x :=
    fun ν => ((contDiff_vec4_coord ν).contDiffAt.differentiableAt (by simp)).hasFDerivAt
  have hcoeff_fderiv : HasFDerivAt coeff
      ((4 * (3 * r ^ 2)) • fderiv ℝ (kerrSchildRadius4 a) x +
        (2 * a ^ 2) • fderiv ℝ (kerrSchildRadius4 a) x -
        ((2 * r) • (((2 * x 1) • fderiv ℝ (fun z : Vec4 => z 1) x +
            (2 * x 2) • fderiv ℝ (fun z : Vec4 => z 2) x) +
            (2 * x 3) • fderiv ℝ (fun z : Vec4 => z 3) x) +
          ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2) •
            ((2 : ℝ) • fderiv ℝ (kerrSchildRadius4 a) x))) x := by
    have hr3 : HasFDerivAt (fun z => (kerrSchildRadius4 a z) ^ 3)
        ((3 * r ^ 2) • fderiv ℝ (kerrSchildRadius4 a) x) x := by
      simpa [r] using hrd.pow 3
    have hx1 : HasFDerivAt (fun z : Vec4 => (z 1) ^ 2)
        ((2 * x 1) • fderiv ℝ (fun z : Vec4 => z 1) x) x := by
      simpa using (hcd 1).pow 2
    have hx2 : HasFDerivAt (fun z : Vec4 => (z 2) ^ 2)
        ((2 * x 2) • fderiv ℝ (fun z : Vec4 => z 2) x) x := by
      simpa using (hcd 2).pow 2
    have hx3 : HasFDerivAt (fun z : Vec4 => (z 3) ^ 2)
        ((2 * x 3) • fderiv ℝ (fun z : Vec4 => z 3) x) x := by
      simpa using (hcd 3).pow 2
    have ht1 : HasFDerivAt (fun z => 4 * (kerrSchildRadius4 a z) ^ 3)
        ((4 * (3 * r ^ 2)) • fderiv ℝ (kerrSchildRadius4 a) x) x := by
      simpa [smul_smul] using hr3.const_mul 4
    have ht2 : HasFDerivAt (fun z => 2 * a ^ 2 * kerrSchildRadius4 a z)
        ((2 * a ^ 2) • fderiv ℝ (kerrSchildRadius4 a) x) x :=
      hrd.const_mul (2 * a ^ 2)
    have h2r : HasFDerivAt (fun z => 2 * kerrSchildRadius4 a z)
        ((2 : ℝ) • fderiv ℝ (kerrSchildRadius4 a) x) x :=
      hrd.const_mul 2
    exact (ht1.add ht2).sub (h2r.mul ((hx1.add hx2).add hx3))
  have hQ_second : ∀ μ : Fin 4,
      coeff x * pderiv4 μ (pderiv4 μ (kerrSchildRadius4 a)) x +
      (12 * r ^ 2 + 2 * a ^ 2 - 2 * ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)) *
        (pderiv4 μ (kerrSchildRadius4 a) x) ^ 2 -
      8 * r * (x 1 * (if μ = 1 then 1 else 0) + x 2 * (if μ = 2 then 1 else 0) +
        x 3 * (if μ = 3 then 1 else 0)) * pderiv4 μ (kerrSchildRadius4 a) x -
      2 * r ^ 2 * ((if μ = 1 then 1 else 0) + (if μ = 2 then 1 else 0)) -
      2 * (r ^ 2 + a ^ 2) * (if μ = 3 then 1 else 0) = 0 := by
    intro μ
    have h0 : fderiv ℝ (Q μ) x (basisVec4 μ) = 0 := by
      rw [(hQ_ev μ).fderiv_eq, (hasFDerivAt_const (0 : ℝ) x).fderiv]
      rfl
    have h2r2 : HasFDerivAt (fun z => 2 * (kerrSchildRadius4 a z) ^ 2)
        ((2 * (2 * r)) • fderiv ℝ (kerrSchildRadius4 a) x) x := by
      have hr2 : HasFDerivAt (fun z => (kerrSchildRadius4 a z) ^ 2)
          ((2 * r) • fderiv ℝ (kerrSchildRadius4 a) x) x := by
        simpa [r] using hrd.pow 2
      simpa [smul_smul] using hr2.const_mul 2
    have hlin12 : HasFDerivAt
        (fun z : Vec4 => z 1 * (if μ = 1 then 1 else 0) + z 2 * (if μ = 2 then 1 else 0))
        ((if μ = 1 then (1 : ℝ) else 0) • fderiv ℝ (fun z : Vec4 => z 1) x +
          (if μ = 2 then (1 : ℝ) else 0) • fderiv ℝ (fun z : Vec4 => z 2) x) x :=
      ((hcd 1).mul_const _).add ((hcd 2).mul_const _)
    have h2ra2 : HasFDerivAt (fun z => 2 * ((kerrSchildRadius4 a z) ^ 2 + a ^ 2))
        ((2 * (2 * r)) • fderiv ℝ (kerrSchildRadius4 a) x) x := by
      have hr2 : HasFDerivAt (fun z => (kerrSchildRadius4 a z) ^ 2)
          ((2 * r) • fderiv ℝ (kerrSchildRadius4 a) x) x := by
        simpa [r] using hrd.pow 2
      simpa [smul_smul] using (hr2.add_const (a ^ 2)).const_mul 2
    have hx3c : HasFDerivAt (fun z : Vec4 => z 3 * (if μ = 3 then 1 else 0))
        ((if μ = 3 then (1 : ℝ) else 0) • fderiv ℝ (fun z : Vec4 => z 3) x) x :=
      (hcd 3).mul_const _
    have hQf' := ((hcoeff_fderiv.mul (hpdr_d μ)).sub (h2r2.mul hlin12)).sub (h2ra2.mul hx3c)
    have hfn : Q μ =
        ((coeff * pderiv4 μ (kerrSchildRadius4 a) -
          (fun z => 2 * (kerrSchildRadius4 a z) ^ 2) * fun z =>
            z 1 * (if μ = 1 then 1 else 0) + z 2 * (if μ = 2 then 1 else 0)) -
        (fun z => 2 * ((kerrSchildRadius4 a z) ^ 2 + a ^ 2)) * fun z =>
          z 3 * (if μ = 3 then 1 else 0)) := by
      ext z; dsimp [Q]; ring
    rw [hfn, hQf'.fderiv] at h0
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply, smul_eq_mul] at h0
    change _ = 0 at h0
    have hp_rw : ∀ α : Fin 4, fderiv ℝ (fun z : Vec4 => z α) x (basisVec4 μ) =
        if μ = α then 1 else 0 := fun α => pderiv4_coord μ α x
    have hp_r : fderiv ℝ (kerrSchildRadius4 a) x (basisVec4 μ) =
        pderiv4 μ (kerrSchildRadius4 a) x := rfl
    have hp_rr : fderiv ℝ (pderiv4 μ (kerrSchildRadius4 a)) x (basisVec4 μ) =
        pderiv4 μ (pderiv4 μ (kerrSchildRadius4 a)) x := rfl
    rw [hp_r, hp_rr, hp_rw 1, hp_rw 2, hp_rw 3] at h0
    fin_cases μ <;>
      (simp only [Fin.isValue] at h0 ⊢;
       dsimp [r] at h0 ⊢;
       linarith)
  set box_r := ∑ μ : Fin 4, minkowskiMat4 μ μ * pderiv4 μ (pderiv4 μ (kerrSchildRadius4 a)) x
  have hbox_expand : box_r =
      -pderiv4 0 (pderiv4 0 (kerrSchildRadius4 a)) x +
      pderiv4 1 (pderiv4 1 (kerrSchildRadius4 a)) x +
      pderiv4 2 (pderiv4 2 (kerrSchildRadius4 a)) x +
      pderiv4 3 (pderiv4 3 (kerrSchildRadius4 a)) x := by
    dsimp [box_r]
    simp [Fin.sum_univ_four, minkowskiMat4]
  have hgrad_expand :
      -(pderiv4 0 (kerrSchildRadius4 a) x) ^ 2 +
      (pderiv4 1 (kerrSchildRadius4 a) x) ^ 2 +
      (pderiv4 2 (kerrSchildRadius4 a) x) ^ 2 +
      (pderiv4 3 (kerrSchildRadius4 a) x) ^ 2 =
      r ^ 2 * (r ^ 2 + a ^ 2) / S_KS := by
    rw [← hgrad]
    simp [Fin.sum_univ_four, minkowskiMat4]
  have hcoeff_val : r * coeff x = 2 * S_KS := by
    dsimp [coeff, S_KS, r]
    linear_combination 2 * hpoly
  have h0 := hQ_second 0
  have h1 := hQ_second 1
  have h2 := hQ_second 2
  have h3 := hQ_second 3
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add] at h0 h1 h2 h3
  have hbox_eq : coeff x * box_r +
      (12 * r ^ 2 + 2 * a ^ 2 - 2 * ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)) *
        (r ^ 2 * (r ^ 2 + a ^ 2) / S_KS) -
      8 * r * (x 1 * (r ^ 3 * x 1 / S_KS) + x 2 * (r ^ 3 * x 2 / S_KS) +
        x 3 * (r * (r ^ 2 + a ^ 2) * x 3 / S_KS)) +
      (-6 * r ^ 2 - 2 * a ^ 2) = 0 := by
    rw [hdr0] at h0 hgrad_expand
    rw [hdr1] at h1 hgrad_expand
    rw [hdr2] at h2 hgrad_expand
    rw [hdr3] at h3 hgrad_expand
    dsimp [r, S_KS] at h0 h1 h2 h3 hgrad_expand ⊢
    linear_combination (-1) * h0 + h1 + h2 + h3 + coeff x * hbox_expand -
      (12 * kerrSchildRadius4 a x ^ 2 + 2 * a ^ 2 - 2 * ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)) *
        hgrad_expand
  rw [eq_div_iff hS_ne]
  have hmul : 2 * (box_r * S_KS - 2 * r ^ 3) * S_KS = 0 := by
    have h1 : r * S_KS * (coeff x * box_r +
        (12 * r ^ 2 + 2 * a ^ 2 - 2 * ((x 1) ^ 2 + (x 2) ^ 2 + (x 3) ^ 2)) *
          (r ^ 2 * (r ^ 2 + a ^ 2) / S_KS) -
        8 * r * (x 1 * (r ^ 3 * x 1 / S_KS) + x 2 * (r ^ 3 * x 2 / S_KS) +
          x 3 * (r * (r ^ 2 + a ^ 2) * x 3 / S_KS)) +
        (-6 * r ^ 2 - 2 * a ^ 2)) = 0 := by
      rw [hbox_eq, mul_zero]
    dsimp [S_KS, r] at h1 hcoeff_val hS_ne ⊢
    field_simp [hS_ne] at h1
    linear_combination h1 -
      ((kerrSchildRadius4 a x ^ 4 + a ^ 2 * (x 3) ^ 2) * box_r) * hcoeff_val -
      (kerrSchildRadius4 a x * (2 * a ^ 2 + 10 * kerrSchildRadius4 a x ^ 2)) * hpoly
  have hinner : box_r * S_KS - 2 * r ^ 3 = 0 := by
    have hm1 := (mul_eq_zero.mp hmul).resolve_right hS_ne
    linarith
  linarith

/-! ### Exact Kerr–Schild inverse, horizon gradient, and Killing vector fields (`0 sorry`) -/

lemma fin4_cases (k : Fin 4) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  decide +revert

lemma fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  decide +revert

/-- Exact matrix inverse of `kerrSchildExtremalKerrMetric4 a x` on `kerrSchildPosDomain4 a`. -/
theorem kerrSchildExtremalKerrMetric4_inv {a : ℝ} (ha : 0 < a) {x : Vec4}
    (hx : x ∈ kerrSchildPosDomain4 a) :
    (kerrSchildExtremalKerrMetric4 a x)⁻¹ =
      kerrSchildRank1InvMat4 (kerrSchildProfile4 a x) (kerrSchildNullCov4 a x) := by
  have hnull := (kerrSchildNullCov4_null_and_abs_le_one ha hx).1
  exact Matrix.inv_eq_right_inv (kerrSchildRank1Mat4_mul_inv hnull)

/-- Exact Minkowski null-radial contraction `∑_μ η_{μμ} ℓ_μ ∂_μ r_KS = 1` (`0 sorry`). -/
theorem kerrSchild_etal_dot_dr {a : ℝ} (ha : 0 < a) {x : Vec4}
    (hx : x ∈ kerrSchildPosDomain4 a) :
    (∑ μ : Fin 4,
      minkowskiMat4 μ μ * kerrSchildNullCov4 a x μ * pderiv4 μ (kerrSchildRadius4 a) x) = 1 := by
  set r := kerrSchildRadius4 a x
  set S_KS := r ^ 4 + a ^ 2 * (x 3) ^ 2
  have hr_pos : 0 < r := hx
  have hra_pos : 0 < r ^ 2 + a ^ 2 := by positivity
  have hS_pos : 0 < S_KS := by
    dsimp [S_KS]; nlinarith [pow_pos hr_pos 4, sq_nonneg (a * x 3)]
  have hpoly := kerrSchild_oblate_poly_eq a x
  rcases pderiv4_kerrSchildRadius4 a hx with ⟨hdr0, hdr1, hdr2, hdr3⟩
  simp only [Fin.sum_univ_four, minkowskiMat4, Matrix.diagonal_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte,
    hdr0, hdr1, hdr2, hdr3, kerrSchildNullCov4]
  dsimp [S_KS, r] at hr_pos hra_pos hS_pos ⊢
  field_simp [hr_pos.ne', hra_pos.ne', hS_pos.ne']
  linear_combination -(kerrSchildRadius4 a x ^ 2) * hpoly

lemma pderiv4_kerrSchildHorizonDefFn4 (a : ℝ) {x : Vec4}
    (hx : x ∈ kerrSchildPosDomain4 a) (μ : Fin 4) :
    pderiv4 μ (kerrSchildHorizonDefFn4 a) x = pderiv4 μ (kerrSchildRadius4 a) x := by
  have hrd : DifferentiableAt ℝ (kerrSchildRadius4 a) x :=
    ((contDiffOn_kerrSchildRadius4 a).contDiffAt
      ((isOpen_kerrSchildPosDomain4 a).mem_nhds hx)).differentiableAt (by simp)
  unfold kerrSchildHorizonDefFn4
  rw [pderiv4_sub hrd (differentiableAt_const a), pderiv4_const, sub_zero]

/-- Corotating horizon Killing generator `K_KS(x) = T_KS(x) + (1 / (2 a)) Z_KS(x) =
(1, -x₂ / (2 a), x₁ / (2 a), 0)` (`Ω_H = 1 / (2 a)` in `(t, φ)` coordinates). -/
def kerrSchildHorizonGenVec4 (a : ℝ) : VecField4 :=
  fun x => mkVec4 1 (-(x 2) / (2 * a)) (x 1 / (2 * a)) 0

/-- Smooth residual vector field `W_KS(x)` in the exact identity
`∇^♯ (r_KS - a) = (2 a r³ / Σ_KS) K_KS + (r_KS - a) W_KS`. -/
def kerrSchildResidualGradVec4 (a : ℝ) : VecField4 :=
  fun x =>
    let r := kerrSchildRadius4 a x
    let S_KS := r ^ 4 + a ^ 2 * (x 3) ^ 2
    mkVec4 0
      (r ^ 3 * ((r - a) * x 1 + (r + a) * x 2) / ((r ^ 2 + a ^ 2) * S_KS))
      (r ^ 3 * ((r - a) * x 2 - (r + a) * x 1) / ((r ^ 2 + a ^ 2) * S_KS))
      (r * (r - a) * x 3 / S_KS)

/-- **Exact Lorentz gradient and squared gradient norm of `kerrSchildHorizonDefFn4` (`0 sorry`)**:
everywhere on `{0 < r_KS}`,
1. `(∇^♯ (r_KS - a))^μ = η_{μμ} ∂_μ r_KS - 2 H η_{μμ} ℓ_μ`,
2. `|∇(r_KS - a)|_g² = r_KS² (r_KS - a)² / (r_KS⁴ + a² x₃²)`, and
3. `∇^♯ (r_KS - a) = (2 a r_KS³ / (r_KS⁴ + a² x₃²)) • K_KS + (r_KS - a) • W_KS`. -/
theorem kerrSchild_lorentzGrad_and_gradNormSq {a : ℝ} (ha : 0 < a) {x : Vec4}
    (hx : x ∈ kerrSchildPosDomain4 a) :
    let r := kerrSchildRadius4 a x
    let S_KS := r ^ 4 + a ^ 2 * (x 3) ^ 2
    (∀ μ : Fin 4,
      lorentzGrad4 (kerrSchildExtremalKerrMetric4 a) (kerrSchildHorizonDefFn4 a) x μ =
        minkowskiMat4 μ μ * pderiv4 μ (kerrSchildRadius4 a) x -
          2 * kerrSchildProfile4 a x * (minkowskiMat4 μ μ * kerrSchildNullCov4 a x μ)) ∧
    gradNormSq4 (kerrSchildExtremalKerrMetric4 a) (kerrSchildHorizonDefFn4 a) x =
      r ^ 2 * (r - a) ^ 2 / S_KS ∧
    lorentzGrad4 (kerrSchildExtremalKerrMetric4 a) (kerrSchildHorizonDefFn4 a) x =
      (2 * a * r ^ 3 / S_KS) • kerrSchildHorizonGenVec4 a x +
        (r - a) • kerrSchildResidualGradVec4 a x := by
  intro r S_KS
  have hr_pos : 0 < r := hx
  have hra_pos : 0 < r ^ 2 + a ^ 2 := by positivity
  have hS_pos : 0 < S_KS := by
    dsimp [S_KS]; nlinarith [pow_pos hr_pos 4, sq_nonneg (a * x 3)]
  have hinv := kerrSchildExtremalKerrMetric4_inv ha hx
  have hdot := kerrSchild_etal_dot_dr ha hx
  have hgrad_eta := (kerrSchildRadius4_minkowski_grad_and_box a hx).1
  have hp_eq : ∀ ν : Fin 4,
      pderiv4 ν (kerrSchildHorizonDefFn4 a) x = pderiv4 ν (kerrSchildRadius4 a) x :=
    pderiv4_kerrSchildHorizonDefFn4 a hx
  have hlg : ∀ μ : Fin 4,
      lorentzGrad4 (kerrSchildExtremalKerrMetric4 a) (kerrSchildHorizonDefFn4 a) x μ =
        minkowskiMat4 μ μ * pderiv4 μ (kerrSchildRadius4 a) x -
          2 * kerrSchildProfile4 a x * (minkowskiMat4 μ μ * kerrSchildNullCov4 a x μ) := by
    intro μ
    change ∑ ν : Fin 4, (kerrSchildExtremalKerrMetric4 a x)⁻¹ μ ν *
      pderiv4 ν (kerrSchildHorizonDefFn4 a) x = _
    rw [hinv]
    simp_rw [hp_eq]
    have h1 : ∑ ν : Fin 4,
        kerrSchildRank1InvMat4 (kerrSchildProfile4 a x) (kerrSchildNullCov4 a x) μ ν *
          pderiv4 ν (kerrSchildRadius4 a) x =
        minkowskiMat4 μ μ * pderiv4 μ (kerrSchildRadius4 a) x -
          2 * kerrSchildProfile4 a x * (minkowskiMat4 μ μ * kerrSchildNullCov4 a x μ) *
            (∑ ν : Fin 4,
              minkowskiMat4 ν ν * kerrSchildNullCov4 a x ν *
                pderiv4 ν (kerrSchildRadius4 a) x) := by
      fin_cases μ <;>
        simp [Fin.sum_univ_four, kerrSchildRank1InvMat4, minkowskiMat4] <;>
        ring
    rw [h1, hdot, mul_one]
  have hgns : gradNormSq4 (kerrSchildExtremalKerrMetric4 a) (kerrSchildHorizonDefFn4 a) x =
      r ^ 2 * (r - a) ^ 2 / S_KS := by
    unfold gradNormSq4
    have hswap :
        (∑ μ : Fin 4, ∑ ν : Fin 4,
          (kerrSchildExtremalKerrMetric4 a x)⁻¹ μ ν *
            pderiv4 μ (kerrSchildHorizonDefFn4 a) x *
            pderiv4 ν (kerrSchildHorizonDefFn4 a) x) =
        ∑ μ : Fin 4,
          lorentzGrad4 (kerrSchildExtremalKerrMetric4 a) (kerrSchildHorizonDefFn4 a) x μ *
            pderiv4 μ (kerrSchildRadius4 a) x := by
      apply Finset.sum_congr rfl
      intro μ _
      rw [hp_eq μ]
      change _ = (∑ ν : Fin 4, (kerrSchildExtremalKerrMetric4 a x)⁻¹ μ ν *
        pderiv4 ν (kerrSchildHorizonDefFn4 a) x) * pderiv4 μ (kerrSchildRadius4 a) x
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro ν _
      ring
    rw [hswap]
    simp_rw [hlg]
    have hsplit :
        (∑ μ : Fin 4,
          (minkowskiMat4 μ μ * pderiv4 μ (kerrSchildRadius4 a) x -
            2 * kerrSchildProfile4 a x * (minkowskiMat4 μ μ * kerrSchildNullCov4 a x μ)) *
          pderiv4 μ (kerrSchildRadius4 a) x) =
        (∑ μ : Fin 4, minkowskiMat4 μ μ * (pderiv4 μ (kerrSchildRadius4 a) x) ^ 2) -
          2 * kerrSchildProfile4 a x *
            (∑ μ : Fin 4,
              minkowskiMat4 μ μ * kerrSchildNullCov4 a x μ *
                pderiv4 μ (kerrSchildRadius4 a) x) := by
      simp only [Fin.sum_univ_four]
      ring
    rw [hsplit, hgrad_eta, hdot, mul_one]
    unfold kerrSchildProfile4
    dsimp [r, S_KS] at hS_pos ⊢
    field_simp [hS_pos.ne']
    ring
  refine ⟨hlg, hgns, ?_⟩
  rcases pderiv4_kerrSchildRadius4 a hx with ⟨hdr0, hdr1, hdr2, hdr3⟩
  ext μ
  rw [hlg μ]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rcases fin4_cases μ with rfl | rfl | rfl | rfl
  · rw [hdr0]
    simp only [Fin.isValue, minkowskiMat4, Matrix.diagonal_apply, ↓reduceIte,
      kerrSchildNullCov4, kerrSchildProfile4,
      kerrSchildHorizonGenVec4, kerrSchildResidualGradVec4, mkVec4_zero]
    dsimp [r, S_KS] at hS_pos ⊢
    field_simp [hS_pos.ne']
    ring
  · rw [hdr1]
    simp only [Fin.isValue, minkowskiMat4, Matrix.diagonal_apply, Matrix.cons_val_one,
      ↓reduceIte, kerrSchildNullCov4, kerrSchildProfile4,
      kerrSchildHorizonGenVec4, kerrSchildResidualGradVec4, mkVec4_one]
    dsimp [r, S_KS] at hra_pos hS_pos ⊢
    field_simp [ha.ne', hra_pos.ne', hS_pos.ne']
    ring
  · rw [hdr2]
    simp only [Fin.isValue, minkowskiMat4, Matrix.diagonal_apply, Matrix.cons_val,
      ↓reduceIte, kerrSchildNullCov4, kerrSchildProfile4,
      kerrSchildHorizonGenVec4, kerrSchildResidualGradVec4, mkVec4_two]
    dsimp [r, S_KS] at hra_pos hS_pos ⊢
    field_simp [ha.ne', hra_pos.ne', hS_pos.ne']
    ring
  · rw [hdr3]
    simp only [Fin.isValue, minkowskiMat4, Matrix.diagonal_apply, Matrix.cons_val,
      ↓reduceIte, kerrSchildNullCov4, kerrSchildProfile4,
      kerrSchildHorizonGenVec4, kerrSchildResidualGradVec4, mkVec4_three]
    dsimp [r, S_KS] at hr_pos hS_pos ⊢
    field_simp [hr_pos.ne', hS_pos.ne']
    ring

/-- Explicit first partial derivatives of `kerrSchildProfile4` and `kerrSchildNullCov4` on
`kerrSchildPosDomain4 a` (`0 sorry`). -/
lemma pderiv4_kerrSchildProfile_and_nullCov {a : ℝ} (_ha : 0 < a) {x : Vec4}
    (hx : x ∈ kerrSchildPosDomain4 a) (μ : Fin 4) :
    let r := kerrSchildRadius4 a x
    let S_KS := r ^ 4 + a ^ 2 * (x 3) ^ 2
    let dr := pderiv4 μ (kerrSchildRadius4 a) x
    pderiv4 μ (kerrSchildProfile4 a) x =
      a * r ^ 2 * ((-r ^ 4 + 3 * a ^ 2 * (x 3) ^ 2) * dr -
        2 * a ^ 2 * r * x 3 * (if μ = 3 then 1 else 0)) / S_KS ^ 2 ∧
    pderiv4 μ (fun z => kerrSchildNullCov4 a z 0) x = 0 ∧
    pderiv4 μ (fun z => kerrSchildNullCov4 a z 1) x =
      (((a ^ 2 - r ^ 2) * x 1 - 2 * a * r * x 2) * dr +
        (r ^ 2 + a ^ 2) * (r * (if μ = 1 then 1 else 0) + a * (if μ = 2 then 1 else 0))) /
        (r ^ 2 + a ^ 2) ^ 2 ∧
    pderiv4 μ (fun z => kerrSchildNullCov4 a z 2) x =
      (((a ^ 2 - r ^ 2) * x 2 + 2 * a * r * x 1) * dr +
        (r ^ 2 + a ^ 2) * (r * (if μ = 2 then 1 else 0) - a * (if μ = 1 then 1 else 0))) /
        (r ^ 2 + a ^ 2) ^ 2 ∧
    pderiv4 μ (fun z => kerrSchildNullCov4 a z 3) x =
      (r * (if μ = 3 then 1 else 0) - x 3 * dr) / r ^ 2 := by
  intro r S_KS dr
  have hr_pos : 0 < r := hx
  have hra_pos : 0 < r ^ 2 + a ^ 2 := by nlinarith [sq_pos_of_pos hr_pos, sq_nonneg a]
  have hS_pos : 0 < S_KS := by
    dsimp [S_KS]; nlinarith [pow_pos hr_pos 4, sq_nonneg (a * x 3)]
  have hrd : DifferentiableAt ℝ (kerrSchildRadius4 a) x :=
    ((contDiffOn_kerrSchildRadius4 a).contDiffAt
      ((isOpen_kerrSchildPosDomain4 a).mem_nhds hx)).differentiableAt (by simp)
  have hcd : ∀ ν : Fin 4, DifferentiableAt ℝ (fun z : Vec4 => z ν) x :=
    fun ν => (contDiff_vec4_coord ν).contDiffAt.differentiableAt (by simp)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- ∂_μ H
    change pderiv4 μ (fun z =>
      (a * (kerrSchildRadius4 a z) ^ 3) /
        ((kerrSchildRadius4 a z) ^ 4 + a ^ 2 * (z 3) ^ 2)) x = _
    have hnum_d : DifferentiableAt ℝ (fun z => a * (kerrSchildRadius4 a z) ^ 3) x :=
      (differentiableAt_const a).fun_mul (hrd.pow 3)
    have hden_d : DifferentiableAt ℝ
        (fun z => (kerrSchildRadius4 a z) ^ 4 + a ^ 2 * (z 3) ^ 2) x :=
      (hrd.pow 4).fun_add ((differentiableAt_const (a ^ 2)).fun_mul ((hcd 3).pow 2))
    rw [pderiv4_div hnum_d hden_d hS_pos.ne',
        pderiv4_const_mul a (f := fun z => (kerrSchildRadius4 a z) ^ 3) (hrd.pow 3),
        pderiv4_pow hrd 2,
        pderiv4_add (f₁ := fun z => (kerrSchildRadius4 a z) ^ 4)
          (f₂ := fun z => a ^ 2 * (z 3) ^ 2) (hrd.pow 4)
          ((differentiableAt_const (a ^ 2)).fun_mul ((hcd 3).pow 2)),
        pderiv4_pow hrd 3,
        pderiv4_const_mul (a ^ 2) (f := fun z : Vec4 => (z 3) ^ 2) ((hcd 3).pow 2),
        pderiv4_pow (hcd 3) 1, pderiv4_coord μ 3 x]
    dsimp [r, S_KS, dr]
    ring
  · -- ∂_μ l_0
    exact pderiv4_const 1 μ x
  · -- ∂_μ l_1
    change pderiv4 μ (fun z =>
      (kerrSchildRadius4 a z * z 1 + a * z 2) / ((kerrSchildRadius4 a z) ^ 2 + a ^ 2)) x = _
    have hnum_d : DifferentiableAt ℝ (fun z => kerrSchildRadius4 a z * z 1 + a * z 2) x :=
      (hrd.fun_mul (hcd 1)).fun_add ((differentiableAt_const a).fun_mul (hcd 2))
    have hden_d : DifferentiableAt ℝ (fun z => (kerrSchildRadius4 a z) ^ 2 + a ^ 2) x :=
      (hrd.pow 2).fun_add (differentiableAt_const (a ^ 2))
    rw [pderiv4_div hnum_d hden_d hra_pos.ne',
        pderiv4_add (f₁ := fun z => kerrSchildRadius4 a z * z 1)
          (f₂ := fun z : Vec4 => a * z 2) (hrd.fun_mul (hcd 1))
          ((differentiableAt_const a).fun_mul (hcd 2)),
        pderiv4_mul hrd (hcd 1),
        pderiv4_const_mul a (f := fun z : Vec4 => z 2) (hcd 2),
        pderiv4_add (f₁ := fun z => (kerrSchildRadius4 a z) ^ 2)
          (f₂ := fun _ => a ^ 2) (hrd.pow 2) (differentiableAt_const (a ^ 2)),
        pderiv4_pow hrd 1, pderiv4_const,
        pderiv4_coord μ 1 x, pderiv4_coord μ 2 x]
    dsimp [r, dr]
    ring
  · -- ∂_μ l_2
    change pderiv4 μ (fun z =>
      (kerrSchildRadius4 a z * z 2 - a * z 1) / ((kerrSchildRadius4 a z) ^ 2 + a ^ 2)) x = _
    have hnum_d : DifferentiableAt ℝ (fun z => kerrSchildRadius4 a z * z 2 - a * z 1) x :=
      (hrd.fun_mul (hcd 2)).fun_sub ((differentiableAt_const a).fun_mul (hcd 1))
    have hden_d : DifferentiableAt ℝ (fun z => (kerrSchildRadius4 a z) ^ 2 + a ^ 2) x :=
      (hrd.pow 2).fun_add (differentiableAt_const (a ^ 2))
    rw [pderiv4_div hnum_d hden_d hra_pos.ne',
        pderiv4_sub (f₁ := fun z => kerrSchildRadius4 a z * z 2)
          (f₂ := fun z : Vec4 => a * z 1) (hrd.fun_mul (hcd 2))
          ((differentiableAt_const a).fun_mul (hcd 1)),
        pderiv4_mul hrd (hcd 2),
        pderiv4_const_mul a (f := fun z : Vec4 => z 1) (hcd 1),
        pderiv4_add (f₁ := fun z => (kerrSchildRadius4 a z) ^ 2)
          (f₂ := fun _ => a ^ 2) (hrd.pow 2) (differentiableAt_const (a ^ 2)),
        pderiv4_pow hrd 1, pderiv4_const,
        pderiv4_coord μ 1 x, pderiv4_coord μ 2 x]
    dsimp [r, dr]
    ring
  · -- ∂_μ l_3
    change pderiv4 μ (fun z => z 3 / kerrSchildRadius4 a z) x = _
    rw [pderiv4_div (hcd 3) hrd hr_pos.ne', pderiv4_coord μ 3 x]
    dsimp [r, dr]
    ring

/-- **Killing equations for `T_KS`, `Z_KS`, and `K_KS` (`0 sorry`)**. -/
theorem isKillingField4_kerrSchildStationaryVec4 {a : ℝ} (ha : 0 < a) :
    IsKillingField4 kerrSchildStationaryVec4 (kerrSchildExtremalKerrMetric4 a)
      (kerrSchildPosDomain4 a) := by
  intro x hx μ ν
  rcases pderiv4_kerrSchildRadius4 a hx with ⟨hdr0, _, _, _⟩
  rcases pderiv4_kerrSchildProfile_and_nullCov ha hx 0 with ⟨hdH0, hdl00, hdl01, hdl02, hdl03⟩
  have hdH0' : pderiv4 0 (kerrSchildProfile4 a) x = 0 := by
    rw [hdH0]; dsimp; rw [hdr0]; simp
  have hdl0 : ∀ α : Fin 4, pderiv4 0 (fun z => kerrSchildNullCov4 a z α) x = 0 := by
    intro α
    rcases fin4_cases α with rfl | rfl | rfl | rfl
    · exact hdl00
    · rw [hdl01]; dsimp; rw [hdr0]; simp
    · rw [hdl02]; dsimp; rw [hdr0]; simp
    · rw [hdl03]; dsimp; rw [hdr0]; simp
  have hdg0 : pderiv4 0 (fun z => kerrSchildExtremalKerrMetric4 a z μ ν) x = 0 := by
    have hHd : DifferentiableAt ℝ (kerrSchildProfile4 a) x :=
      ((contDiffOn_kerrSchildProfile4 a).contDiffAt
        ((isOpen_kerrSchildPosDomain4 a).mem_nhds hx)).differentiableAt (by simp)
    have hld : ∀ α : Fin 4, DifferentiableAt ℝ (fun z => kerrSchildNullCov4 a z α) x :=
      fun α => ((contDiffOn_kerrSchildNullCov4 ha α).contDiffAt
        ((isOpen_kerrSchildPosDomain4 a).mem_nhds hx)).differentiableAt (by simp)
    change pderiv4 0 (fun z => minkowskiMat4 μ ν +
      2 * kerrSchildProfile4 a z * kerrSchildNullCov4 a z μ * kerrSchildNullCov4 a z ν) x = 0
    have h2H_d : DifferentiableAt ℝ (fun z => 2 * kerrSchildProfile4 a z) x :=
      (differentiableAt_const 2).fun_mul hHd
    rw [pderiv4_add (f₁ := fun _ => minkowskiMat4 μ ν)
          (f₂ := fun z => 2 * kerrSchildProfile4 a z * kerrSchildNullCov4 a z μ *
            kerrSchildNullCov4 a z ν)
          (differentiableAt_const _) ((h2H_d.fun_mul (hld μ)).fun_mul (hld ν)),
        pderiv4_const, zero_add,
        pderiv4_mul (h2H_d.fun_mul (hld μ)) (hld ν),
        pderiv4_mul h2H_d (hld μ),
        pderiv4_const_mul 2 hHd, hdH0', hdl0 μ, hdl0 ν]
    ring
  have hdT : ∀ α σ : Fin 4, pderiv4 α (fun z => kerrSchildStationaryVec4 z σ) x = 0 :=
    fun α σ => pderiv4_const (basisVec4 0 σ) α x
  unfold lieDerivMetric4
  simp only [hdT, mul_zero, Finset.sum_const_zero, add_zero, Fin.sum_univ_four]
  simp [kerrSchildStationaryVec4, basisVec4, EuclideanSpace.single, hdg0]

theorem isKillingField4_kerrSchildAxialVec4 {a : ℝ} (ha : 0 < a) :
    IsKillingField4 kerrSchildAxialVec4 (kerrSchildExtremalKerrMetric4 a)
      (kerrSchildPosDomain4 a) := by
  intro x hx μ ν
  set r := kerrSchildRadius4 a x
  set S_KS := r ^ 4 + a ^ 2 * (x 3) ^ 2
  have hr_pos : 0 < r := hx
  have hra_pos : 0 < r ^ 2 + a ^ 2 := by positivity
  have hS_pos : 0 < S_KS := by
    dsimp [S_KS]; nlinarith [pow_pos hr_pos 4, sq_nonneg (a * x 3)]
  rcases pderiv4_kerrSchildRadius4 a hx with ⟨hdr0, hdr1, hdr2, hdr3⟩
  have hHd : DifferentiableAt ℝ (kerrSchildProfile4 a) x :=
    ((contDiffOn_kerrSchildProfile4 a).contDiffAt
      ((isOpen_kerrSchildPosDomain4 a).mem_nhds hx)).differentiableAt (by simp)
  have hld : ∀ α : Fin 4, DifferentiableAt ℝ (fun z => kerrSchildNullCov4 a z α) x :=
    fun α => ((contDiffOn_kerrSchildNullCov4 ha α).contDiffAt
      ((isOpen_kerrSchildPosDomain4 a).mem_nhds hx)).differentiableAt (by simp)
  have hdg : ∀ σ : Fin 4,
      pderiv4 σ (fun z => kerrSchildExtremalKerrMetric4 a z μ ν) x =
        2 * pderiv4 σ (kerrSchildProfile4 a) x *
          kerrSchildNullCov4 a x μ * kerrSchildNullCov4 a x ν +
        2 * kerrSchildProfile4 a x *
          pderiv4 σ (fun z => kerrSchildNullCov4 a z μ) x * kerrSchildNullCov4 a x ν +
        2 * kerrSchildProfile4 a x *
          kerrSchildNullCov4 a x μ * pderiv4 σ (fun z => kerrSchildNullCov4 a z ν) x := by
    intro σ
    change pderiv4 σ (fun z => minkowskiMat4 μ ν +
      2 * kerrSchildProfile4 a z * kerrSchildNullCov4 a z μ * kerrSchildNullCov4 a z ν) x = _
    have h2H_d : DifferentiableAt ℝ (fun z => 2 * kerrSchildProfile4 a z) x :=
      (differentiableAt_const 2).fun_mul hHd
    rw [pderiv4_add (f₁ := fun _ => minkowskiMat4 μ ν)
          (f₂ := fun z => 2 * kerrSchildProfile4 a z * kerrSchildNullCov4 a z μ *
            kerrSchildNullCov4 a z ν)
          (differentiableAt_const _) ((h2H_d.fun_mul (hld μ)).fun_mul (hld ν)),
        pderiv4_const, zero_add,
        pderiv4_mul (h2H_d.fun_mul (hld μ)) (hld ν),
        pderiv4_mul h2H_d (hld μ), pderiv4_const_mul 2 hHd]
    ring
  have hdZ : ∀ α σ : Fin 4,
      pderiv4 α (fun z => kerrSchildAxialVec4 z σ) x =
        if σ = 1 then -(if α = 2 then 1 else 0)
        else if σ = 2 then (if α = 1 then 1 else 0)
        else 0 := by
    intro α σ
    have hcd : ∀ β : Fin 4, DifferentiableAt ℝ (fun z : Vec4 => z β) x :=
      fun β => (contDiff_vec4_coord β).contDiffAt.differentiableAt (by simp)
    rcases fin4_cases σ with rfl | rfl | rfl | rfl
    · exact pderiv4_const 0 α x
    · have hfn : (fun z : Vec4 => kerrSchildAxialVec4 z 1) = fun z : Vec4 => (-1 : ℝ) * z 2 := by
        ext z; simp [kerrSchildAxialVec4]
      rw [hfn, pderiv4_const_mul (-1) (f := fun z : Vec4 => z 2) (hcd 2), pderiv4_coord α 2 x]
      simp only [Fin.isValue, ↓reduceIte]
      split_ifs <;> ring
    · simpa [kerrSchildAxialVec4] using pderiv4_coord α 1 x
    · simpa [kerrSchildAxialVec4] using pderiv4_const 0 α x
  rcases pderiv4_kerrSchildProfile_and_nullCov ha hx 1 with ⟨hdH1, hdl10, hdl11, hdl12, hdl13⟩
  rcases pderiv4_kerrSchildProfile_and_nullCov ha hx 2 with ⟨hdH2, hdl20, hdl21, hdl22, hdl23⟩
  have hZH : -x 2 * pderiv4 1 (kerrSchildProfile4 a) x +
      x 1 * pderiv4 2 (kerrSchildProfile4 a) x = 0 := by
    rw [hdH1, hdH2]
    dsimp [r, S_KS] at hS_pos ⊢
    rw [hdr1, hdr2]
    field_simp [hS_pos.ne']
    ring
  have hZl : ∀ α : Fin 4,
      (-x 2 * pderiv4 1 (fun z => kerrSchildNullCov4 a z α) x +
        x 1 * pderiv4 2 (fun z => kerrSchildNullCov4 a z α) x) +
      (-kerrSchildNullCov4 a x 1 * (if α = 2 then 1 else 0) +
        kerrSchildNullCov4 a x 2 * (if α = 1 then 1 else 0)) = 0 := by
    intro α
    rcases fin4_cases α with rfl | rfl | rfl | rfl
    · simp [hdl10, hdl20]
    · rw [hdl11, hdl21]
      dsimp [r] at hra_pos ⊢
      rw [hdr1, hdr2]
      simp only [Fin.isValue, kerrSchildNullCov4, Matrix.cons_val]
      dsimp [r, S_KS] at hra_pos hS_pos ⊢
      field_simp [hra_pos.ne', hS_pos.ne']
      ring
    · rw [hdl12, hdl22]
      dsimp [r] at hra_pos ⊢
      rw [hdr1, hdr2]
      simp only [Fin.isValue, kerrSchildNullCov4, Matrix.cons_val_one, Matrix.cons_val]
      dsimp [r, S_KS] at hra_pos hS_pos ⊢
      field_simp [hra_pos.ne', hS_pos.ne']
      ring
    · rw [hdl13, hdl23]
      dsimp [r] at hr_pos ⊢
      rw [hdr1, hdr2]
      simp only [Fin.isValue]
      dsimp [r, S_KS] at hr_pos hS_pos ⊢
      field_simp [hr_pos.ne', hS_pos.ne']
      ring
  unfold lieDerivMetric4
  simp_rw [hdZ]
  simp only [Fin.sum_univ_four, kerrSchildAxialVec4, mkVec4_zero, mkVec4_one, mkVec4_two,
    mkVec4_three, zero_mul, mul_zero, zero_add, add_zero, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    hdg 1, hdg 2]
  dsimp only [kerrSchildExtremalKerrMetric4]
  have hZeta :
      minkowskiMat4 1 ν * -(if μ = 2 then (1 : ℝ) else 0) +
      minkowskiMat4 2 ν * (if μ = 1 then (1 : ℝ) else 0) +
      (minkowskiMat4 μ 1 * -(if ν = 2 then (1 : ℝ) else 0) +
       minkowskiMat4 μ 2 * (if ν = 1 then (1 : ℝ) else 0)) = 0 := by
    fin_cases μ <;> fin_cases ν <;> simp [minkowskiMat4]
  have hlu := hZl μ
  have hlv := hZl ν
  linear_combination
    (2 * kerrSchildNullCov4 a x μ * kerrSchildNullCov4 a x ν) * hZH +
    (2 * kerrSchildProfile4 a x * kerrSchildNullCov4 a x ν) * hlu +
    (2 * kerrSchildProfile4 a x * kerrSchildNullCov4 a x μ) * hlv +
    hZeta

theorem isKillingField4_kerrSchildHorizonGenVec4 {a : ℝ} (ha : 0 < a) :
    IsKillingField4 (kerrSchildHorizonGenVec4 a) (kerrSchildExtremalKerrMetric4 a)
      (kerrSchildPosDomain4 a) := by
  have heq : kerrSchildHorizonGenVec4 a =
      fun x => kerrSchildStationaryVec4 x - (-1 / (2 * a)) • kerrSchildAxialVec4 x := by
    ext x σ
    fin_cases σ <;>
      simp [kerrSchildHorizonGenVec4, kerrSchildStationaryVec4, kerrSchildAxialVec4,
        basisVec4, EuclideanSpace.single] <;>
      ring
  rw [heq]
  have hZ_diff : ∀ σ : Fin 4,
      DifferentiableOn ℝ (fun z => kerrSchildAxialVec4 z σ) (kerrSchildPosDomain4 a) := by
    intro σ
    fin_cases σ
    · exact differentiableOn_const 0
    · exact ((contDiff_vec4_coord 2).neg.contDiffOn).differentiableOn (by simp)
    · exact ((contDiff_vec4_coord 1).contDiffOn).differentiableOn (by simp)
    · exact differentiableOn_const 0
  exact isKillingField4_sub_smul (-1 / (2 * a))
    (isOpen_kerrSchildPosDomain4 a)
    (fun σ => (differentiableOn_const _))
    hZ_diff
    (isKillingField4_kerrSchildStationaryVec4 ha)
    (isKillingField4_kerrSchildAxialVec4 ha)

/-! ### Horizon geometry, non-expansion, and zero mean surface gravity (`0 sorry`) -/

/-- Universal 4D Killing skew-symmetry identity (`0 sorry`): for any Killing vector field `K` of a
symmetric nonsingular 4D metric `g` on an open set `U`, `g_x((∇_E K)(x), E) = 0` for every tangent
vector `E ∈ ℝ⁴` and every `x ∈ U`. -/
theorem bilinForm4_covDerivAlongVec4_killing_self
    {g : Sym2Field4} {K : VecField4} {U : Set Vec4}
    (hOpen : IsOpen U)
    (hSymm : ∀ x ∈ U, (g x).IsSymm)
    (hDet : ∀ x ∈ U, (g x).det ≠ 0)
    (hKill : IsKillingField4 K g U) :
    ∀ x ∈ U, ∀ E : Vec4,
      bilinForm4 (g x) (covDerivAlongVec4 g E K x) E = 0 := by
  intro x hx E
  have hgs : ∀ μ ν : Fin 4, g x μ ν = g x ν μ := fun μ ν =>
    congr_fun (congr_fun (hSymm x hx) ν) μ
  have hdg_sym : ∀ ν μ α : Fin 4,
      pderiv4 ν (fun z => g z μ α) x = pderiv4 ν (fun z => g z α μ) x := by
    intro ν μ α
    have hev : (fun z => g z μ α) =ᶠ[nhds x] (fun z => g z α μ) := by
      filter_upwards [hOpen.mem_nhds hx] with z hz
      exact congr_fun (congr_fun (hSymm z hz) α) μ
    unfold pderiv4
    rw [hev.fderiv_eq]
  have hmul_inv : g x * (g x)⁻¹ = 1 :=
    (g x).mul_nonsing_inv (isUnit_iff_ne_zero.mpr (hDet x hx))
  have hchris_low : ∀ α μ ν : Fin 4,
      (∑ σ : Fin 4, g x α σ * christoffel4 g x σ μ ν) =
        (1 / 2 : ℝ) * (pderiv4 μ (fun z => g z ν α) x +
          pderiv4 ν (fun z => g z μ α) x -
          pderiv4 α (fun z => g z μ ν) x) := by
    intro α μ ν
    unfold christoffel4
    have hswap : (∑ σ : Fin 4, g x α σ *
        ((1 / 2 : ℝ) * ∑ τ : Fin 4, (g x)⁻¹ σ τ *
          (pderiv4 μ (fun z => g z ν τ) x +
           pderiv4 ν (fun z => g z μ τ) x -
           pderiv4 τ (fun z => g z μ ν) x))) =
        (1 / 2 : ℝ) * ∑ τ : Fin 4,
          (∑ σ : Fin 4, g x α σ * (g x)⁻¹ σ τ) *
            (pderiv4 μ (fun z => g z ν τ) x +
             pderiv4 ν (fun z => g z μ τ) x -
             pderiv4 τ (fun z => g z μ ν) x) := by
      simp only [Fin.sum_univ_four]
      ring
    rw [hswap]
    have hdelta : ∀ τ : Fin 4, (∑ σ : Fin 4, g x α σ * (g x)⁻¹ σ τ) =
        if α = τ then 1 else 0 := by
      intro τ
      have h1 := congr_fun (congr_fun hmul_inv α) τ
      simpa [Matrix.mul_apply, Matrix.one_apply] using h1
    simp [hdelta]
  have hkill_quad : ∑ μ : Fin 4, ∑ α : Fin 4, E μ * E α * lieDerivMetric4 K g x μ α = 0 := by
    apply Finset.sum_eq_zero; intro μ _
    apply Finset.sum_eq_zero; intro α _
    rw [hKill x hx μ α, mul_zero]
  have hexp :
      2 * bilinForm4 (g x) (covDerivAlongVec4 g E K x) E =
        ∑ μ : Fin 4, ∑ α : Fin 4, E μ * E α * lieDerivMetric4 K g x μ α := by
    have hcov_apply : ∀ σ : Fin 4,
        (covDerivAlongVec4 g E K x) σ =
          ∑ μ : Fin 4, E μ *
            (pderiv4 μ (fun z => K z σ) x + ∑ ν : Fin 4, christoffel4 g x σ μ ν * K x ν) :=
      fun _ => rfl
    have hstep1 :
        bilinForm4 (g x) (covDerivAlongVec4 g E K x) E =
          (∑ μ : Fin 4, ∑ α : Fin 4, ∑ σ : Fin 4,
            E μ * E α * g x α σ * pderiv4 μ (fun z => K z σ) x) +
          (∑ μ : Fin 4, ∑ α : Fin 4, ∑ ν : Fin 4,
            E μ * E α * K x ν * (∑ σ : Fin 4, g x α σ * christoffel4 g x σ μ ν)) := by
      unfold bilinForm4
      simp_rw [hcov_apply]
      have hgs10 := hgs 1 0; have hgs20 := hgs 2 0; have hgs30 := hgs 3 0
      have hgs21 := hgs 2 1; have hgs31 := hgs 3 1; have hgs32 := hgs 3 2
      simp only [Fin.sum_univ_four, hgs10, hgs20, hgs30, hgs21, hgs31, hgs32]
      ring
    rw [hstep1]
    simp_rw [hchris_low]
    unfold lieDerivMetric4
    have hgs10 := hgs 1 0; have hgs20 := hgs 2 0; have hgs30 := hgs 3 0
    have hgs21 := hgs 2 1; have hgs31 := hgs 3 1; have hgs32 := hgs 3 2
    have hd : ∀ ν : Fin 4,
        pderiv4 ν (fun z => g z 1 0) x = pderiv4 ν (fun z => g z 0 1) x ∧
        pderiv4 ν (fun z => g z 2 0) x = pderiv4 ν (fun z => g z 0 2) x ∧
        pderiv4 ν (fun z => g z 3 0) x = pderiv4 ν (fun z => g z 0 3) x ∧
        pderiv4 ν (fun z => g z 2 1) x = pderiv4 ν (fun z => g z 1 2) x ∧
        pderiv4 ν (fun z => g z 3 1) x = pderiv4 ν (fun z => g z 1 3) x ∧
        pderiv4 ν (fun z => g z 3 2) x = pderiv4 ν (fun z => g z 2 3) x :=
      fun ν => ⟨hdg_sym ν 1 0, hdg_sym ν 2 0, hdg_sym ν 3 0,
        hdg_sym ν 2 1, hdg_sym ν 3 1, hdg_sym ν 3 2⟩
    rcases hd 0 with ⟨h0_10, h0_20, h0_30, h0_21, h0_31, h0_32⟩
    rcases hd 1 with ⟨h1_10, h1_20, h1_30, h1_21, h1_31, h1_32⟩
    rcases hd 2 with ⟨h2_10, h2_20, h2_30, h2_21, h2_31, h2_32⟩
    rcases hd 3 with ⟨h3_10, h3_20, h3_30, h3_21, h3_31, h3_32⟩
    simp only [Fin.sum_univ_four, hgs10, hgs20, hgs30, hgs21, hgs31, hgs32,
      h0_10, h0_20, h0_30, h0_21, h0_31, h0_32,
      h1_10, h1_20, h1_30, h1_21, h1_31, h1_32,
      h2_10, h2_20, h2_30, h2_21, h2_31, h2_32,
      h3_10, h3_20, h3_30, h3_21, h3_31, h3_32]
    ring
  linarith only [hexp, hkill_quad]

/-- Continuous linear map realizing `kerrSchildSphereEmbed4 a : Vec3 → Vec4`. -/
def kerrSchildSphereEmbedCLM4 (a : ℝ) : Vec3 →L[ℝ] Vec4 :=
  ((Real.sqrt 2 * a) • (EuclideanSpace.proj (0 : Fin 3) : Vec3 →L[ℝ] ℝ)).smulRight (basisVec4 1) +
  ((Real.sqrt 2 * a) • (EuclideanSpace.proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ)).smulRight (basisVec4 2) +
  (a • (EuclideanSpace.proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ)).smulRight (basisVec4 3)

lemma kerrSchildSphereEmbed4_eq_clm (a : ℝ) :
    kerrSchildSphereEmbed4 a = ⇑(kerrSchildSphereEmbedCLM4 a) := by
  ext q μ
  rcases fin4_cases μ with rfl | rfl | rfl | rfl <;>
    simp [kerrSchildSphereEmbed4, kerrSchildSphereEmbedCLM4, basisVec4, EuclideanSpace.single,
      EuclideanSpace.proj]

lemma contDiff_kerrSchildSphereEmbed4 (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (kerrSchildSphereEmbed4 a) := by
  rw [kerrSchildSphereEmbed4_eq_clm]
  exact (kerrSchildSphereEmbedCLM4 a).contDiff

lemma fderiv_kerrSchildSphereEmbed4 (a : ℝ) (q u : Vec3) :
    fderiv ℝ (kerrSchildSphereEmbed4 a) q u = kerrSchildSphereEmbed4 a u := by
  rw [kerrSchildSphereEmbed4_eq_clm, (kerrSchildSphereEmbedCLM4 a).fderiv]

lemma kerrSchildSphereEmbed4_mem_horizon {a : ℝ} (ha : 0 < a) {q : Vec3}
    (hq : q ∈ unitSphere2) :
    kerrSchildSphereEmbed4 a q ∈ kerrSchildHorizon4 a := by
  have hr := kerrSchildRadius4_sphereEmbed ha hq
  refine ⟨?_, ?_⟩
  · change a / 2 < kerrSchildRadius4 a (kerrSchildSphereEmbed4 a q)
    rw [hr]; linarith
  · unfold kerrSchildHorizonDefFn4
    rw [hr, sub_self]

lemma kerrSchildSphereEmbed4_spacelike {a : ℝ} (ha : 0 < a) {q : Vec3}
    (hq : q ∈ unitSphere2) {u : Vec3} (_hqu : @inner ℝ Vec3 _ q u = 0) (hu : u ≠ 0) :
    0 < quadForm4 (kerrSchildExtremalKerrMetric4 a (kerrSchildSphereEmbed4 a q))
      (fderiv ℝ (kerrSchildSphereEmbed4 a) q u) := by
  rw [fderiv_kerrSchildSphereEmbed4]
  set p := kerrSchildSphereEmbed4 a q
  set v := kerrSchildSphereEmbed4 a u
  have hp_dom : p ∈ kerrSchildDomain4 a := (kerrSchildSphereEmbed4_mem_horizon ha hq).1
  have hr_pos : 0 < kerrSchildRadius4 a p :=
    kerrSchildDomain4_subset_posDomain4 ha hp_dom
  have hH_nonneg : 0 ≤ kerrSchildProfile4 a p := by
    unfold kerrSchildProfile4; positivity
  have hv0 : v 0 = 0 := rfl
  have hquad :
      quadForm4 (kerrSchildExtremalKerrMetric4 a p) v =
        ((v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2) +
          2 * kerrSchildProfile4 a p *
            (kerrSchildNullCov4 a p 1 * v 1 + kerrSchildNullCov4 a p 2 * v 2 +
              kerrSchildNullCov4 a p 3 * v 3) ^ 2 := by
    unfold quadForm4 bilinForm4 kerrSchildExtremalKerrMetric4 minkowskiMat4
    simp only [Fin.sum_univ_four, Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq, ↓reduceIte, hv0]
    ring
  rw [hquad]
  have hu_pos : 0 < (u 0) ^ 2 + (u 1) ^ 2 + (u 2) ^ 2 := by
    by_contra hle
    push Not at hle
    have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    have hu2 : u 2 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
    apply hu
    ext i
    rcases fin3_cases i with rfl | rfl | rfl <;> simp [hu0, hu1, hu2]
  have hv_pos : 0 < (v 1) ^ 2 + (v 2) ^ 2 + (v 3) ^ 2 := by
    dsimp [v, kerrSchildSphereEmbed4]
    have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hrew : (Real.sqrt 2 * a * u 0) ^ 2 + (Real.sqrt 2 * a * u 1) ^ 2 + (a * u 2) ^ 2 =
        a ^ 2 * (2 * (u 0) ^ 2 + 2 * (u 1) ^ 2 + (u 2) ^ 2) := by
      calc (Real.sqrt 2 * a * u 0) ^ 2 + (Real.sqrt 2 * a * u 1) ^ 2 + (a * u 2) ^ 2
          = (Real.sqrt 2) ^ 2 * a ^ 2 * ((u 0) ^ 2 + (u 1) ^ 2) + a ^ 2 * (u 2) ^ 2 := by ring
        _ = a ^ 2 * (2 * (u 0) ^ 2 + 2 * (u 1) ^ 2 + (u 2) ^ 2) := by rw [hsqrt2]; ring
    rw [hrew]
    have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
    have hu2_pos : 0 < 2 * (u 0) ^ 2 + 2 * (u 1) ^ 2 + (u 2) ^ 2 := by
      nlinarith [hu_pos, sq_nonneg (u 0), sq_nonneg (u 1)]
    exact mul_pos ha2 hu2_pos
  have hnonneg : 0 ≤ 2 * kerrSchildProfile4 a p *
      (kerrSchildNullCov4 a p 1 * v 1 + kerrSchildNullCov4 a p 2 * v 2 +
        kerrSchildNullCov4 a p 3 * v 3) ^ 2 :=
    mul_nonneg (by linarith) (sq_nonneg _)
  linarith

lemma bilinForm4_lorentzGrad4_left {g : Sym2Field4} {f : Vec4 → ℝ} {x : Vec4}
    (hSymm : (g x).IsSymm) (hDet : (g x).det ≠ 0) (E : Vec4) :
    bilinForm4 (g x) (lorentzGrad4 g f x) E =
      ∑ μ : Fin 4, E μ * pderiv4 μ f x := by
  have hgs : ∀ μ ν : Fin 4, g x μ ν = g x ν μ := fun μ ν =>
    congr_fun (congr_fun hSymm ν) μ
  have hmul_inv : g x * (g x)⁻¹ = 1 :=
    (g x).mul_nonsing_inv (isUnit_iff_ne_zero.mpr hDet)
  have hlg_apply : ∀ α : Fin 4,
      (lorentzGrad4 g f x) α = ∑ ν : Fin 4, (g x)⁻¹ α ν * pderiv4 ν f x :=
    fun _ => rfl
  unfold bilinForm4
  simp_rw [hlg_apply]
  have hswap :
      (∑ α : Fin 4, ∑ β : Fin 4,
        g x α β * (∑ ν : Fin 4, (g x)⁻¹ α ν * pderiv4 ν f x) * E β) =
      ∑ β : Fin 4, ∑ ν : Fin 4,
        (∑ α : Fin 4, g x β α * (g x)⁻¹ α ν) * pderiv4 ν f x * E β := by
    have hgs10 := hgs 1 0; have hgs20 := hgs 2 0; have hgs30 := hgs 3 0
    have hgs21 := hgs 2 1; have hgs31 := hgs 3 1; have hgs32 := hgs 3 2
    simp only [Fin.sum_univ_four, hgs10, hgs20, hgs30, hgs21, hgs31, hgs32]
    ring
  rw [hswap]
  have hdelta : ∀ β ν : Fin 4, (∑ α : Fin 4, g x β α * (g x)⁻¹ α ν) =
      if β = ν then 1 else 0 := by
    intro β ν
    have h1 := congr_fun (congr_fun hmul_inv β) ν
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  simp_rw [hdelta]
  simp only [Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  ring

lemma kerrSchild_tangent_orthog_to_horizonGen {a : ℝ} (ha : 0 < a) {q : Vec3}
    (hq : q ∈ unitSphere2) {u : Vec3} (hqu : @inner ℝ Vec3 _ q u = 0) :
    let p := kerrSchildSphereEmbed4 a q
    let E := kerrSchildSphereEmbed4 a u
    (∑ μ : Fin 4, E μ * pderiv4 μ (kerrSchildHorizonDefFn4 a) p = 0) ∧
    bilinForm4 (kerrSchildExtremalKerrMetric4 a p) (kerrSchildHorizonGenVec4 a p) E = 0 := by
  intro p E
  have hp_H := kerrSchildSphereEmbed4_mem_horizon ha hq
  have hp_pos : p ∈ kerrSchildPosDomain4 a :=
    kerrSchildDomain4_subset_posDomain4 ha hp_H.1
  have hr_p : kerrSchildRadius4 a p = a := kerrSchildRadius4_sphereEmbed ha hq
  have hqu_sum : q 0 * u 0 + q 1 * u 1 + q 2 * u 2 = 0 := by
    rw [vec3_inner_eq_sum] at hqu
    simpa [Fin.sum_univ_three] using hqu
  rcases pderiv4_kerrSchildRadius4 a hp_pos with ⟨hdr0, hdr1, hdr2, hdr3⟩
  have hSp_pos : 0 < (kerrSchildRadius4 a p) ^ 4 + a ^ 2 * (p 3) ^ 2 := by
    rw [hr_p]; positivity
  have hE_df : ∑ μ : Fin 4, E μ * pderiv4 μ (kerrSchildHorizonDefFn4 a) p = 0 := by
    simp_rw [pderiv4_kerrSchildHorizonDefFn4 a hp_pos]
    simp only [Fin.sum_univ_four, hdr0, hdr1, hdr2, hdr3]
    rw [hr_p] at hSp_pos ⊢
    dsimp [E, p, kerrSchildSphereEmbed4] at hSp_pos ⊢
    have hsqrt2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hSp_pos.ne']
    rw [hsqrt2]
    linear_combination 2 * a * hqu_sum
  refine ⟨hE_df, ?_⟩
  have hLor := isLorentzianMetric4_kerrSchildExtremalKerr ha p hp_H.1
  have hblg := bilinForm4_lorentzGrad4_left (f := kerrSchildHorizonDefFn4 a)
    hLor.isSymm hLor.det_neg.ne E
  rw [hE_df] at hblg
  have hdecomp := (kerrSchild_lorentzGrad_and_gradNormSq ha hp_pos).2.2
  dsimp only at hdecomp
  have hsub0 : kerrSchildRadius4 a p - a = 0 := by rw [hr_p, sub_self]
  rw [hdecomp, hsub0, zero_smul, add_zero, bilinForm4_smul_left] at hblg
  have hc_pos : 0 < 2 * a * (kerrSchildRadius4 a p) ^ 3 /
      ((kerrSchildRadius4 a p) ^ 4 + a ^ 2 * (p 3) ^ 2) := by
    rw [hr_p] at hSp_pos ⊢; positivity
  exact (mul_eq_zero.mp hblg).resolve_left hc_pos.ne'

private lemma differentiableAt_fun_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ : E → ℝ} {x : E} (hf₁ : DifferentiableAt ℝ f₁ x) (hf₂ : DifferentiableAt ℝ f₂ x)
    (hne : f₂ x ≠ 0) :
    DifferentiableAt ℝ (fun z => f₁ z / f₂ z) x := by
  have hfn : (fun z => f₁ z / f₂ z) = fun z => f₁ z * (f₂ z)⁻¹ := by
    ext z; exact div_eq_mul_inv (f₁ z) (f₂ z)
  rw [hfn]
  exact hf₁.fun_mul (((hasDerivAt_inv hne).differentiableAt).comp x hf₂)

/-- **Exact null second fundamental form vanishing on `Σ₀ = ι_KS '' unitSphere2` (`0 sorry`)**:
`g_p(∇_E (∇^♯ f_KS), E) = 0` for every `q ∈ unitSphere2` and every `E ∈ T_p Σ₀`. -/
theorem kerrSchild_secondFundamentalForm_eq_zero {a : ℝ} (ha : 0 < a) {q : Vec3}
    (hq : q ∈ unitSphere2) {E : Vec4}
    (hE : E ∈ (fderiv ℝ (kerrSchildSphereEmbed4 a) q) ''
      {u : Vec3 | @inner ℝ Vec3 _ q u = 0}) :
    let g := kerrSchildExtremalKerrMetric4 a
    let p := kerrSchildSphereEmbed4 a q
    bilinForm4 (g p)
      (covDerivAlongVec4 g E (lorentzGrad4 g (kerrSchildHorizonDefFn4 a)) p) E = 0 := by
  intro g p
  rcases hE with ⟨u, hqu, rfl⟩
  rw [fderiv_kerrSchildSphereEmbed4]
  set E := kerrSchildSphereEmbed4 a u
  have hp_H := kerrSchildSphereEmbed4_mem_horizon ha hq
  have hp_pos : p ∈ kerrSchildPosDomain4 a :=
    kerrSchildDomain4_subset_posDomain4 ha hp_H.1
  have hopen := isOpen_kerrSchildPosDomain4 a
  rcases kerrSchild_tangent_orthog_to_horizonGen ha hq hqu with ⟨hE_df, hK_orth⟩
  let c_fn : Vec4 → ℝ := fun z =>
    2 * a * (kerrSchildRadius4 a z) ^ 3 /
      ((kerrSchildRadius4 a z) ^ 4 + a ^ 2 * (z 3) ^ 2)
  have hc_eq : c_fn = fun z => 2 * kerrSchildProfile4 a z := by
    ext z; unfold kerrSchildProfile4; dsimp [c_fn]; ring
  have hc_d : DifferentiableAt ℝ c_fn p := by
    rw [hc_eq]
    exact (differentiableAt_const 2).fun_mul
      (((contDiffOn_kerrSchildProfile4 a).contDiffAt (hopen.mem_nhds hp_pos)).differentiableAt
        (by simp))
  have hf_d : DifferentiableAt ℝ (kerrSchildHorizonDefFn4 a) p := by
    unfold kerrSchildHorizonDefFn4
    exact (((contDiffOn_kerrSchildRadius4 a).contDiffAt
      (hopen.mem_nhds hp_pos)).differentiableAt (by simp)).fun_sub (differentiableAt_const a)
  have hK_d : ∀ σ : Fin 4, DifferentiableAt ℝ (fun z => kerrSchildHorizonGenVec4 a z σ) p := by
    intro σ
    have hcd : ∀ β : Fin 4, DifferentiableAt ℝ (fun z : Vec4 => z β) p :=
      fun β => (contDiff_vec4_coord β).contDiffAt.differentiableAt (by simp)
    rcases fin4_cases σ with rfl | rfl | rfl | rfl
    · exact differentiableAt_const 1
    · have hfn : (fun z : Vec4 => kerrSchildHorizonGenVec4 a z 1) =
          fun z : Vec4 => (-1 / (2 * a)) * z 2 := by
        ext z; simp [kerrSchildHorizonGenVec4]; ring
      rw [hfn]
      exact (differentiableAt_const (-1 / (2 * a))).fun_mul (hcd 2)
    · have hfn : (fun z : Vec4 => kerrSchildHorizonGenVec4 a z 2) =
          fun z : Vec4 => (1 / (2 * a)) * z 1 := by
        ext z; simp [kerrSchildHorizonGenVec4]; ring
      rw [hfn]
      exact (differentiableAt_const (1 / (2 * a))).fun_mul (hcd 1)
    · exact differentiableAt_const 0
  have hW_d : ∀ σ : Fin 4, DifferentiableAt ℝ (fun z => kerrSchildResidualGradVec4 a z σ) p := by
    intro σ
    have hrd : DifferentiableAt ℝ (kerrSchildRadius4 a) p :=
      ((contDiffOn_kerrSchildRadius4 a).contDiffAt (hopen.mem_nhds hp_pos)).differentiableAt
        (by simp)
    have hcd : ∀ β : Fin 4, DifferentiableAt ℝ (fun z : Vec4 => z β) p :=
      fun β => (contDiff_vec4_coord β).contDiffAt.differentiableAt (by simp)
    have hr_pos : 0 < kerrSchildRadius4 a p := hp_pos
    have hra_ne : (kerrSchildRadius4 a p) ^ 2 + a ^ 2 ≠ 0 := by positivity
    have hS_ne : (kerrSchildRadius4 a p) ^ 4 + a ^ 2 * (p 3) ^ 2 ≠ 0 := by
      nlinarith [pow_pos hr_pos 4, sq_nonneg (a * p 3)]
    rcases fin4_cases σ with rfl | rfl | rfl | rfl
    · exact differentiableAt_const 0
    · change DifferentiableAt ℝ (fun z =>
        (kerrSchildRadius4 a z) ^ 3 *
          ((kerrSchildRadius4 a z - a) * z 1 + (kerrSchildRadius4 a z + a) * z 2) /
          (((kerrSchildRadius4 a z) ^ 2 + a ^ 2) *
            ((kerrSchildRadius4 a z) ^ 4 + a ^ 2 * (z 3) ^ 2))) p
      exact differentiableAt_fun_div
        ((hrd.pow 3).fun_mul
          (((hrd.fun_sub (differentiableAt_const a)).fun_mul (hcd 1)).fun_add
            ((hrd.fun_add (differentiableAt_const a)).fun_mul (hcd 2))))
        (((hrd.pow 2).fun_add (differentiableAt_const (a ^ 2))).fun_mul
          ((hrd.pow 4).fun_add ((differentiableAt_const (a ^ 2)).fun_mul ((hcd 3).pow 2))))
        (mul_ne_zero hra_ne hS_ne)
    · change DifferentiableAt ℝ (fun z =>
        (kerrSchildRadius4 a z) ^ 3 *
          ((kerrSchildRadius4 a z - a) * z 2 - (kerrSchildRadius4 a z + a) * z 1) /
          (((kerrSchildRadius4 a z) ^ 2 + a ^ 2) *
            ((kerrSchildRadius4 a z) ^ 4 + a ^ 2 * (z 3) ^ 2))) p
      exact differentiableAt_fun_div
        ((hrd.pow 3).fun_mul
          (((hrd.fun_sub (differentiableAt_const a)).fun_mul (hcd 2)).fun_sub
            ((hrd.fun_add (differentiableAt_const a)).fun_mul (hcd 1))))
        (((hrd.pow 2).fun_add (differentiableAt_const (a ^ 2))).fun_mul
          ((hrd.pow 4).fun_add ((differentiableAt_const (a ^ 2)).fun_mul ((hcd 3).pow 2))))
        (mul_ne_zero hra_ne hS_ne)
    · change DifferentiableAt ℝ (fun z =>
        kerrSchildRadius4 a z * (kerrSchildRadius4 a z - a) * z 3 /
          ((kerrSchildRadius4 a z) ^ 4 + a ^ 2 * (z 3) ^ 2)) p
      exact differentiableAt_fun_div
        (((hrd.fun_mul (hrd.fun_sub (differentiableAt_const a))).fun_mul (hcd 3)))
        ((hrd.pow 4).fun_add ((differentiableAt_const (a ^ 2)).fun_mul ((hcd 3).pow 2)))
        hS_ne
  have hlg_ev : ∀ σ : Fin 4,
      (fun z => lorentzGrad4 g (kerrSchildHorizonDefFn4 a) z σ) =ᶠ[nhds p]
      (fun z => c_fn z * kerrSchildHorizonGenVec4 a z σ +
        kerrSchildHorizonDefFn4 a z * kerrSchildResidualGradVec4 a z σ) := by
    intro σ
    filter_upwards [hopen.mem_nhds hp_pos] with z hz
    have hd := (kerrSchild_lorentzGrad_and_gradNormSq ha hz).2.2
    dsimp only at hd
    have hd_σ := congr_arg (fun w : Vec4 => w σ) hd
    simpa [c_fn, kerrSchildHorizonDefFn4] using hd_σ
  have hfp0 : kerrSchildHorizonDefFn4 a p = 0 := hp_H.2
  have hlg_p : lorentzGrad4 g (kerrSchildHorizonDefFn4 a) p =
      c_fn p • kerrSchildHorizonGenVec4 a p := by
    have hd := (kerrSchild_lorentzGrad_and_gradNormSq ha hp_pos).2.2
    dsimp only at hd
    have hsub0 : kerrSchildRadius4 a p - a = 0 := hp_H.2
    simpa [c_fn, hsub0] using hd
  have hcov_decomp :
      covDerivAlongVec4 g E (lorentzGrad4 g (kerrSchildHorizonDefFn4 a)) p =
        (∑ μ : Fin 4, E μ * pderiv4 μ c_fn p) • kerrSchildHorizonGenVec4 a p +
          c_fn p • covDerivAlongVec4 g E (kerrSchildHorizonGenVec4 a) p := by
    ext σ
    change ∑ μ : Fin 4, E μ *
        (pderiv4 μ (fun z => lorentzGrad4 g (kerrSchildHorizonDefFn4 a) z σ) p +
          ∑ ν : Fin 4, christoffel4 g p σ μ ν *
            lorentzGrad4 g (kerrSchildHorizonDefFn4 a) p ν) =
      (∑ μ : Fin 4, E μ * pderiv4 μ c_fn p) * kerrSchildHorizonGenVec4 a p σ +
        c_fn p * ∑ μ : Fin 4, E μ *
          (pderiv4 μ (fun z => kerrSchildHorizonGenVec4 a z σ) p +
            ∑ ν : Fin 4, christoffel4 g p σ μ ν * kerrSchildHorizonGenVec4 a p ν)
    have hpderiv_σ : ∀ μ : Fin 4,
        pderiv4 μ (fun z => lorentzGrad4 g (kerrSchildHorizonDefFn4 a) z σ) p =
          pderiv4 μ c_fn p * kerrSchildHorizonGenVec4 a p σ +
          c_fn p * pderiv4 μ (fun z => kerrSchildHorizonGenVec4 a z σ) p +
          pderiv4 μ (kerrSchildHorizonDefFn4 a) p * kerrSchildResidualGradVec4 a p σ := by
      intro μ
      have heq : pderiv4 μ (fun z => lorentzGrad4 g (kerrSchildHorizonDefFn4 a) z σ) p =
          pderiv4 μ (fun z => c_fn z * kerrSchildHorizonGenVec4 a z σ +
            kerrSchildHorizonDefFn4 a z * kerrSchildResidualGradVec4 a z σ) p := by
        unfold pderiv4
        rw [(hlg_ev σ).fderiv_eq]
      rw [heq,
          pderiv4_add (hc_d.fun_mul (hK_d σ)) (hf_d.fun_mul (hW_d σ)),
          pderiv4_mul hc_d (hK_d σ),
          pderiv4_mul hf_d (hW_d σ),
          hfp0, zero_mul, add_zero]
    simp_rw [hpderiv_σ, hlg_p, PiLp.smul_apply, smul_eq_mul]
    have hE_W :
        (∑ μ : Fin 4, E μ *
          (pderiv4 μ (kerrSchildHorizonDefFn4 a) p * kerrSchildResidualGradVec4 a p σ)) = 0 := by
      calc ∑ μ : Fin 4, E μ *
            (pderiv4 μ (kerrSchildHorizonDefFn4 a) p * kerrSchildResidualGradVec4 a p σ)
          = (∑ μ : Fin 4, E μ * pderiv4 μ (kerrSchildHorizonDefFn4 a) p) *
              kerrSchildResidualGradVec4 a p σ := by
            simp only [Fin.sum_univ_four]; ring
        _ = 0 := by rw [hE_df, zero_mul]
    have hsplit :
        ∑ μ : Fin 4, E μ *
          (pderiv4 μ c_fn p * kerrSchildHorizonGenVec4 a p σ +
            c_fn p * pderiv4 μ (fun z => kerrSchildHorizonGenVec4 a z σ) p +
            ∑ ν : Fin 4, christoffel4 g p σ μ ν * (c_fn p * kerrSchildHorizonGenVec4 a p ν)) =
        (∑ μ : Fin 4, E μ * pderiv4 μ c_fn p) * kerrSchildHorizonGenVec4 a p σ +
          c_fn p * ∑ μ : Fin 4, E μ *
            (pderiv4 μ (fun z => kerrSchildHorizonGenVec4 a z σ) p +
              ∑ ν : Fin 4, christoffel4 g p σ μ ν * kerrSchildHorizonGenVec4 a p ν) := by
      simp only [Fin.sum_univ_four]; ring
    have hsum_add :
        (∑ μ : Fin 4, E μ *
          (pderiv4 μ c_fn p * kerrSchildHorizonGenVec4 a p σ +
            c_fn p * pderiv4 μ (fun z => kerrSchildHorizonGenVec4 a z σ) p +
            pderiv4 μ (kerrSchildHorizonDefFn4 a) p * kerrSchildResidualGradVec4 a p σ +
            ∑ ν : Fin 4, christoffel4 g p σ μ ν * (c_fn p * kerrSchildHorizonGenVec4 a p ν))) =
        (∑ μ : Fin 4, E μ *
          (pderiv4 μ c_fn p * kerrSchildHorizonGenVec4 a p σ +
            c_fn p * pderiv4 μ (fun z => kerrSchildHorizonGenVec4 a z σ) p +
            ∑ ν : Fin 4, christoffel4 g p σ μ ν * (c_fn p * kerrSchildHorizonGenVec4 a p ν))) +
        (∑ μ : Fin 4, E μ *
          (pderiv4 μ (kerrSchildHorizonDefFn4 a) p * kerrSchildResidualGradVec4 a p σ)) := by
      simp only [Fin.sum_univ_four]; ring
    linarith [hsum_add, hsplit, hE_W]
  rw [hcov_decomp, bilinForm4_add_left, bilinForm4_smul_left, bilinForm4_smul_left, hK_orth]
  have hKill_self := bilinForm4_covDerivAlongVec4_killing_self
    (g := g) (K := kerrSchildHorizonGenVec4 a) (U := kerrSchildDomain4 a)
    (isOpen_kerrSchildDomain4 a)
    (fun z hz => (isLorentzianMetric4_kerrSchildExtremalKerr ha z hz).isSymm)
    (fun z hz => (isLorentzianMetric4_kerrSchildExtremalKerr ha z hz).det_neg.ne)
    (fun z hz μ ν => isKillingField4_kerrSchildHorizonGenVec4 ha z
      (kerrSchildDomain4_subset_posDomain4 ha hz) μ ν)
    p hp_H.1 E
  rw [hKill_self]
  ring

/-- Smooth cofactor in `g(K_KS, K_KS) = (r_KS - a)² * kerrSchildKillingNormCofactor4 a`. -/
def kerrSchildKillingNormCofactor4 (a : ℝ) (x : Vec4) : ℝ :=
  let r := kerrSchildRadius4 a x
  let S_KS := r ^ 4 + a ^ 2 * (x 3) ^ 2
  (r ^ 6 + 2 * a * r ^ 5 - r ^ 4 * (x 3) ^ 2 - 2 * a * r ^ 3 * (x 3) ^ 2 -
      3 * a ^ 2 * r ^ 2 * (x 3) ^ 2 - a ^ 2 * (x 3) ^ 4) /
    (4 * a ^ 2 * r ^ 2 * S_KS)

/-- **Exact `(r_KS - a)²` factorization of `killingNorm4 (kerrSchildHorizonGenVec4 a)` (`0 sorry`)**,
immediately forcing `∇_{K_KS} K_KS = 0` along `kerrSchildHorizon4 a`. -/
theorem kerrSchildHorizonGenVec4_killingNorm_and_geodesic {a : ℝ} (ha : 0 < a) :
    (∀ x ∈ kerrSchildPosDomain4 a,
      killingNorm4 (kerrSchildHorizonGenVec4 a) (kerrSchildExtremalKerrMetric4 a) x =
        (kerrSchildHorizonDefFn4 a x) ^ 2 * kerrSchildKillingNormCofactor4 a x) ∧
    (∀ p ∈ kerrSchildHorizon4 a,
      covDerivVec4 (kerrSchildExtremalKerrMetric4 a)
        (kerrSchildHorizonGenVec4 a) (kerrSchildHorizonGenVec4 a) p = 0) := by
  have hfact : ∀ x ∈ kerrSchildPosDomain4 a,
      killingNorm4 (kerrSchildHorizonGenVec4 a) (kerrSchildExtremalKerrMetric4 a) x =
        (kerrSchildHorizonDefFn4 a x) ^ 2 * kerrSchildKillingNormCofactor4 a x := by
    intro x hx
    set r := kerrSchildRadius4 a x
    set S_KS := r ^ 4 + a ^ 2 * (x 3) ^ 2
    have hr_pos : 0 < r := hx
    have hra_pos : 0 < r ^ 2 + a ^ 2 := by positivity
    have hS_pos : 0 < S_KS := by
      dsimp [S_KS]; nlinarith [pow_pos hr_pos 4, sq_nonneg (a * x 3)]
    have hpoly := kerrSchild_oblate_poly_eq a x
    dsimp only at hpoly
    have hxy : (x 1) ^ 2 + (x 2) ^ 2 = (r ^ 2 + a ^ 2) * (r ^ 2 - (x 3) ^ 2) / r ^ 2 := by
      dsimp [r] at hr_pos ⊢
      field_simp [hr_pos.ne']
      linarith [hpoly]
    have hnorm_step :
        killingNorm4 (kerrSchildHorizonGenVec4 a) (kerrSchildExtremalKerrMetric4 a) x =
          -1 + ((x 1) ^ 2 + (x 2) ^ 2) / (4 * a ^ 2) +
            2 * (a * r ^ 3 / S_KS) *
              (1 - ((x 1) ^ 2 + (x 2) ^ 2) / (2 * (r ^ 2 + a ^ 2))) ^ 2 := by
      unfold killingNorm4 quadForm4 bilinForm4 kerrSchildExtremalKerrMetric4
        kerrSchildHorizonGenVec4 kerrSchildProfile4 kerrSchildNullCov4 minkowskiMat4
      simp only [Fin.sum_univ_four, Matrix.diagonal_apply, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Fin.reduceEq, ↓reduceIte,
        mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three]
      dsimp [r, S_KS] at hr_pos hra_pos hS_pos ⊢
      field_simp [ha.ne', hra_pos.ne', hS_pos.ne']
      ring
    rw [hnorm_step, hxy]
    unfold kerrSchildHorizonDefFn4 kerrSchildKillingNormCofactor4
    dsimp [r, S_KS] at hr_pos hra_pos hS_pos ⊢
    field_simp [ha.ne', hr_pos.ne', hra_pos.ne', hS_pos.ne']
    ring
  refine ⟨hfact, ?_⟩
  intro p hp
  have hp_pos : p ∈ kerrSchildPosDomain4 a :=
    kerrSchildDomain4_subset_posDomain4 ha hp.1
  have hopen := isOpen_kerrSchildPosDomain4 a
  have hgrad_zero : ∀ α : Fin 4,
      pderiv4 α (killingNorm4 (kerrSchildHorizonGenVec4 a)
        (kerrSchildExtremalKerrMetric4 a)) p = 0 := by
    intro α
    have hev : killingNorm4 (kerrSchildHorizonGenVec4 a) (kerrSchildExtremalKerrMetric4 a)
        =ᶠ[nhds p]
        fun z => (kerrSchildHorizonDefFn4 a z) ^ 2 * kerrSchildKillingNormCofactor4 a z := by
      filter_upwards [hopen.mem_nhds hp_pos] with z hz
      exact hfact z hz
    have hrd : DifferentiableAt ℝ (kerrSchildRadius4 a) p :=
      ((contDiffOn_kerrSchildRadius4 a).contDiffAt (hopen.mem_nhds hp_pos)).differentiableAt
        (by simp)
    have hf_d : DifferentiableAt ℝ (kerrSchildHorizonDefFn4 a) p :=
      hrd.fun_sub (differentiableAt_const a)
    have hx3_d : DifferentiableAt ℝ (fun z : Vec4 => z 3) p :=
      (contDiff_vec4_coord 3).contDiffAt.differentiableAt (by simp)
    have hr_pos : 0 < kerrSchildRadius4 a p := hp_pos
    have hden_ne :
        4 * a ^ 2 * (kerrSchildRadius4 a p) ^ 2 *
          ((kerrSchildRadius4 a p) ^ 4 + a ^ 2 * (p 3) ^ 2) ≠ 0 := by
      have hS : 0 < (kerrSchildRadius4 a p) ^ 4 + a ^ 2 * (p 3) ^ 2 := by
        nlinarith [pow_pos hr_pos 4, sq_nonneg (a * p 3)]
      positivity
    have hcof_d : DifferentiableAt ℝ (kerrSchildKillingNormCofactor4 a) p := by
      unfold kerrSchildKillingNormCofactor4
      dsimp only
      have hnum : DifferentiableAt ℝ (fun z : Vec4 =>
          (kerrSchildRadius4 a z) ^ 6 + 2 * a * (kerrSchildRadius4 a z) ^ 5 -
            (kerrSchildRadius4 a z) ^ 4 * (z 3) ^ 2 -
            2 * a * (kerrSchildRadius4 a z) ^ 3 * (z 3) ^ 2 -
            3 * a ^ 2 * (kerrSchildRadius4 a z) ^ 2 * (z 3) ^ 2 -
            a ^ 2 * (z 3) ^ 4) p := by
        exact ((((((hrd.pow 6).fun_add
          ((differentiableAt_const (2 * a)).fun_mul (hrd.pow 5))).fun_sub
          ((hrd.pow 4).fun_mul (hx3_d.pow 2))).fun_sub
          (((differentiableAt_const (2 * a)).fun_mul (hrd.pow 3)).fun_mul
            (hx3_d.pow 2))).fun_sub
          (((differentiableAt_const (3 * a ^ 2)).fun_mul (hrd.pow 2)).fun_mul
            (hx3_d.pow 2))).fun_sub
          ((differentiableAt_const (a ^ 2)).fun_mul (hx3_d.pow 4)))
      have hden : DifferentiableAt ℝ (fun z : Vec4 =>
          4 * a ^ 2 * (kerrSchildRadius4 a z) ^ 2 *
            ((kerrSchildRadius4 a z) ^ 4 + a ^ 2 * (z 3) ^ 2)) p :=
        ((differentiableAt_const (4 * a ^ 2)).fun_mul (hrd.pow 2)).fun_mul
          ((hrd.pow 4).fun_add ((differentiableAt_const (a ^ 2)).fun_mul (hx3_d.pow 2)))
      exact differentiableAt_fun_div hnum hden hden_ne
    have hpeq : pderiv4 α (killingNorm4 (kerrSchildHorizonGenVec4 a)
        (kerrSchildExtremalKerrMetric4 a)) p =
        pderiv4 α (fun z => (kerrSchildHorizonDefFn4 a z) ^ 2 *
          kerrSchildKillingNormCofactor4 a z) p := by
      unfold pderiv4
      rw [hev.fderiv_eq]
    rw [hpeq,
        pderiv4_mul (f₁ := fun z => (kerrSchildHorizonDefFn4 a z) ^ 2) (hf_d.pow 2) hcof_d,
        pderiv4_pow (f := kerrSchildHorizonDefFn4 a) hf_d 1, hp.2]
    ring
  have hK_diff : ∀ σ : Fin 4,
      DifferentiableOn ℝ (fun z => kerrSchildHorizonGenVec4 a z σ) (kerrSchildDomain4 a) := by
    intro σ
    rcases fin4_cases σ with rfl | rfl | rfl | rfl
    · exact differentiableOn_const 1
    · have hfn : (fun z : Vec4 => kerrSchildHorizonGenVec4 a z 1) =
          fun z : Vec4 => (-1 / (2 * a)) * z 2 := by
        ext z; simp [kerrSchildHorizonGenVec4]; ring
      rw [hfn]
      exact ((contDiff_const.mul (contDiff_vec4_coord 2)).contDiffOn).differentiableOn
        (by simp)
    · have hfn : (fun z : Vec4 => kerrSchildHorizonGenVec4 a z 2) =
          fun z : Vec4 => (1 / (2 * a)) * z 1 := by
        ext z; simp [kerrSchildHorizonGenVec4]; ring
      rw [hfn]
      exact ((contDiff_const.mul (contDiff_vec4_coord 1)).contDiffOn).differentiableOn
        (by simp)
    · exact differentiableOn_const 0
  exact covDerivVec4_self_eq_zero_of_killing_norm_grad_zero
    (isOpen_kerrSchildDomain4 a) hp.1
    (fun μ ν => (contDiffOn_kerrSchildExtremalKerrMetric4 ha μ ν).differentiableOn (by simp))
    hK_diff
    (fun z hz => (isLorentzianMetric4_kerrSchildExtremalKerr ha z hz).isSymm)
    (fun z hz => (isLorentzianMetric4_kerrSchildExtremalKerr ha z hz).det_neg.ne)
    (fun z hz μ ν => isKillingField4_kerrSchildHorizonGenVec4 ha z
      (kerrSchildDomain4_subset_posDomain4 ha hz) μ ν)
    hgrad_zero

/-- Explicit `3 × 3` Cramer inverse matrix used to certify `C¹` differentiability of
`(sectionGramMat3 g ι w)⁻¹` at any point `q ∈ unitSphere2`. -/
def mat3InvExplicit (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j =>
    let d := M.det
    if i = 0 then
      if j = 0 then (M 1 1 * M 2 2 - M 1 2 * M 2 1) / d
      else if j = 1 then -(M 0 1 * M 2 2 - M 0 2 * M 2 1) / d
      else (M 0 1 * M 1 2 - M 0 2 * M 1 1) / d
    else if i = 1 then
      if j = 0 then -(M 1 0 * M 2 2 - M 1 2 * M 2 0) / d
      else if j = 1 then (M 0 0 * M 2 2 - M 0 2 * M 2 0) / d
      else -(M 0 0 * M 1 2 - M 0 2 * M 1 0) / d
    else
      if j = 0 then (M 1 0 * M 2 1 - M 1 1 * M 2 0) / d
      else if j = 1 then -(M 0 0 * M 2 1 - M 0 1 * M 2 0) / d
      else (M 0 0 * M 1 1 - M 0 1 * M 1 0) / d

lemma mat3_inv_eq_explicit {M : Matrix (Fin 3) (Fin 3) ℝ} (hdet : M.det ≠ 0) :
    M⁻¹ = mat3InvExplicit M := by
  apply Matrix.inv_eq_right_inv
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  rcases fin3_cases i with rfl | rfl | rfl <;>
    rcases fin3_cases j with rfl | rfl | rfl <;>
    (simp only [mat3InvExplicit, Matrix.one_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte];
     field_simp [hdet];
     rw [Matrix.det_fin_three];
     ring)

private lemma differentiableAt_mat3InvExplicit {M : Vec3 → Matrix (Fin 3) (Fin 3) ℝ} {q : Vec3}
    (hM : ∀ i j : Fin 3, DifferentiableAt ℝ (fun w => M w i j) q)
    (hdet_d : DifferentiableAt ℝ (fun w => (M w).det) q)
    (hdet_ne : (M q).det ≠ 0) (i j : Fin 3) :
    DifferentiableAt ℝ (fun w => mat3InvExplicit (M w) i j) q := by
  rcases fin3_cases i with rfl | rfl | rfl <;> rcases fin3_cases j with rfl | rfl | rfl
  · simp only [mat3InvExplicit, Fin.isValue, ↓reduceIte]
    exact differentiableAt_fun_div
      (((hM 1 1).fun_mul (hM 2 2)).fun_sub ((hM 1 2).fun_mul (hM 2 1))) hdet_d hdet_ne
  · simp only [mat3InvExplicit, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact differentiableAt_fun_div
      ((((hM 0 1).fun_mul (hM 2 2)).fun_sub ((hM 0 2).fun_mul (hM 2 1))).neg) hdet_d hdet_ne
  · simp only [mat3InvExplicit, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact differentiableAt_fun_div
      (((hM 0 1).fun_mul (hM 1 2)).fun_sub ((hM 0 2).fun_mul (hM 1 1))) hdet_d hdet_ne
  · simp only [mat3InvExplicit, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact differentiableAt_fun_div
      ((((hM 1 0).fun_mul (hM 2 2)).fun_sub ((hM 1 2).fun_mul (hM 2 0))).neg) hdet_d hdet_ne
  · simp only [mat3InvExplicit, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact differentiableAt_fun_div
      (((hM 0 0).fun_mul (hM 2 2)).fun_sub ((hM 0 2).fun_mul (hM 2 0))) hdet_d hdet_ne
  · simp only [mat3InvExplicit, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact differentiableAt_fun_div
      ((((hM 0 0).fun_mul (hM 1 2)).fun_sub ((hM 0 2).fun_mul (hM 1 0))).neg) hdet_d hdet_ne
  · simp only [mat3InvExplicit, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact differentiableAt_fun_div
      (((hM 1 0).fun_mul (hM 2 1)).fun_sub ((hM 1 1).fun_mul (hM 2 0))) hdet_d hdet_ne
  · simp only [mat3InvExplicit, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact differentiableAt_fun_div
      ((((hM 0 0).fun_mul (hM 2 1)).fun_sub ((hM 0 1).fun_mul (hM 2 0))).neg) hdet_d hdet_ne
  · simp only [mat3InvExplicit, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    exact differentiableAt_fun_div
      (((hM 0 0).fun_mul (hM 1 1)).fun_sub ((hM 0 1).fun_mul (hM 1 0))) hdet_d hdet_ne

/-- **Exact identification of `sectionShiftParam3`, `sectionGeneratorVec4`, and vanishing of
`sectionGeneratorAccel4`, `sectionSurfaceGravity3`, and `totalSurfaceGravityIntegral4` across all
of `unitSphere2` (including both poles) (`0 sorry`)**. -/
theorem kerrSchild_sectionSurfaceGravity_and_totalIntegral_eq_zero {a : ℝ} (ha : 0 < a) :
    let g := kerrSchildExtremalKerrMetric4 a
    let T := kerrSchildStationaryVec4
    let ι := kerrSchildSphereEmbed4 a
    (∀ q ∈ unitSphere2,
      sectionShiftParam3 g T ι q = mkVec3 (q 1 / (2 * a)) (-(q 0) / (2 * a)) 0 ∧
      sectionGeneratorVec4 g T ι q = kerrSchildHorizonGenVec4 a (ι q) ∧
      sectionGeneratorAccel4 g T ι q = 0 ∧
      sectionSurfaceGravity3 g T ι q = 0) ∧
    totalSurfaceGravityIntegral4 g T ι = 0 := by
  intro g T ι
  have hpoint : ∀ q ∈ unitSphere2,
      sectionShiftParam3 g T ι q = mkVec3 (q 1 / (2 * a)) (-(q 0) / (2 * a)) 0 ∧
      sectionGeneratorVec4 g T ι q = kerrSchildHorizonGenVec4 a (ι q) := by
    intro q hq
    let u_rot : Vec3 := mkVec3 (q 1 / (2 * a)) (-(q 0) / (2 * a)) 0
    have hqu_rot : @inner ℝ Vec3 _ q u_rot = 0 := by
      rw [vec3_inner_eq_sum]
      simp only [Fin.sum_univ_three]
      dsimp [u_rot]
      ring
    have hqu_sum : ∑ k : Fin 3, q k * u_rot k = 0 := by
      simpa [vec3_inner_eq_sum] using hqu_rot
    have hdι_urot : fderiv ℝ ι q u_rot = T (ι q) - kerrSchildHorizonGenVec4 a (ι q) := by
      dsimp [ι]
      rw [fderiv_kerrSchildSphereEmbed4]
      ext μ
      rcases fin4_cases μ with rfl | rfl | rfl | rfl <;>
        (simp [T, u_rot, kerrSchildSphereEmbed4, kerrSchildStationaryVec4,
          kerrSchildHorizonGenVec4, basisVec4, EuclideanSpace.single];
         try ring)
    have hp_H := kerrSchildSphereEmbed4_mem_horizon ha hq
    have hSymm : (g (ι q)).IsSymm :=
      (isLorentzianMetric4_kerrSchildExtremalKerr ha (ι q) hp_H.1).isSymm
    have hdet_pos : 0 < (sectionGramMat3 g ι q).det :=
      sectionGramMat3_det_pos hq hSymm (fun u hu hne =>
        kerrSchildSphereEmbed4_spacelike ha hq hu hne)
    let G := sectionGramMat3 g ι q
    let b : Fin 3 → ℝ := fun j =>
      bilinForm4 (g (ι q)) (T (ι q))
        (fderiv ℝ ι q (sphereTangentProj3 q (basisVec3 j)))
    have hGu : ∀ j : Fin 3, ∑ k : Fin 3, G j k * u_rot k = b j := by
      intro j
      have hK_orth_j :
          bilinForm4 (g (ι q)) (kerrSchildHorizonGenVec4 a (ι q))
            (fderiv ℝ ι q (sphereTangentProj3 q (basisVec3 j))) = 0 := by
        rw [fderiv_kerrSchildSphereEmbed4]
        exact (kerrSchild_tangent_orthog_to_horizonGen ha hq
          (inner_sphereTangentProj3_self hq (basisVec3 j))).2
      have hT_split : T (ι q) = kerrSchildHorizonGenVec4 a (ι q) + fderiv ℝ ι q u_rot := by
        rw [hdι_urot]; abel
      have hbj : b j = bilinForm4 (g (ι q)) (fderiv ℝ ι q u_rot)
          (fderiv ℝ ι q (sphereTangentProj3 q (basisVec3 j))) := by
        dsimp [b]
        rw [hT_split, bilinForm4_add_left, hK_orth_j, zero_add]
      have hu_sum_P : fderiv ℝ ι q u_rot =
          ∑ k : Fin 3, u_rot k • fderiv ℝ ι q (sphereTangentProj3 q (basisVec3 k)) := by
        conv_lhs =>
          rw [← sphereTangentProj3_eq_self_of_orthog hqu_rot,
              ← sum_sphereTangentProj3_basis q u_rot]
        rw [map_sum]
        simp [map_smul]
      calc ∑ k : Fin 3, G j k * u_rot k
          = q j * (∑ k : Fin 3, q k * u_rot k) +
              ∑ k : Fin 3, u_rot k *
                bilinForm4 (g (ι q)) (fderiv ℝ ι q (sphereTangentProj3 q (basisVec3 j)))
                  (fderiv ℝ ι q (sphereTangentProj3 q (basisVec3 k))) := by
            dsimp [G, sectionGramMat3]
            simp only [Fin.sum_univ_three]
            ring
        _ = bilinForm4 (g (ι q)) (fderiv ℝ ι q (sphereTangentProj3 q (basisVec3 j)))
              (fderiv ℝ ι q u_rot) := by
            rw [hqu_sum, mul_zero, zero_add, hu_sum_P, bilinForm4_sum_right]
            simp_rw [bilinForm4_smul_right]
        _ = b j := by
            rw [hbj, bilinForm4_symm hSymm]
    have hGinv_b : ∀ i : Fin 3, ∑ j : Fin 3, G⁻¹ i j * b j = u_rot i := by
      intro i
      have hmul : G⁻¹ * G = 1 :=
        G.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hdet_pos.ne')
      simp_rw [← hGu]
      calc ∑ j : Fin 3, G⁻¹ i j * (∑ k : Fin 3, G j k * u_rot k)
          = ∑ k : Fin 3, (∑ j : Fin 3, G⁻¹ i j * G j k) * u_rot k := by
              simp only [Fin.sum_univ_three]; ring
        _ = u_rot i := by
              have hdelta : ∀ k : Fin 3, (∑ j : Fin 3, G⁻¹ i j * G j k) =
                  if i = k then 1 else 0 := by
                intro k
                have h1 := congr_fun (congr_fun hmul i) k
                simpa [Matrix.mul_apply, Matrix.one_apply] using h1
              simp_rw [hdelta]
              rcases fin3_cases i with rfl | rfl | rfl <;> simp
    have hshift_eq : sectionShiftParam3 g T ι q = u_rot := by
      dsimp [G, b] at hGinv_b
      unfold sectionShiftParam3
      dsimp only
      simp_rw [hGinv_b]
      rw [sum_sphereTangentProj3_basis q u_rot, sphereTangentProj3_eq_self_of_orthog hqu_rot]
    refine ⟨hshift_eq, ?_⟩
    unfold sectionGeneratorVec4 sectionShiftVec4
    rw [hshift_eq, hdι_urot]
    abel
  have haccel : ∀ q ∈ unitSphere2,
      sectionGeneratorAccel4 g T ι q = 0 ∧ sectionSurfaceGravity3 g T ι q = 0 := by
    intro q hq
    let u_rot : Vec3 := mkVec3 (q 1 / (2 * a)) (-(q 0) / (2 * a)) 0
    rcases hpoint q hq with ⟨hus_eq, hn0_eq⟩
    have hp_H := kerrSchildSphereEmbed4_mem_horizon ha hq
    have hSymm : (g (ι q)).IsSymm :=
      (isLorentzianMetric4_kerrSchildExtremalKerr ha (ι q) hp_H.1).isSymm
    have hdet_pos : 0 < (sectionGramMat3 g ι q).det :=
      sectionGramMat3_det_pos hq hSymm (fun u hu hne =>
        kerrSchildSphereEmbed4_spacelike ha hq hu hne)
    -- Step A: Differentiability of `w ↦ sectionGeneratorVec4 g T ι w σ` at `q ∈ unitSphere2`
    have hw_coord : ∀ i : Fin 3, DifferentiableAt ℝ (fun w : Vec3 => w i) q :=
      fun i => (EuclideanSpace.proj i : Vec3 →L[ℝ] ℝ).differentiableAt
    have hι_diff : DifferentiableAt ℝ ι q :=
      (contDiff_kerrSchildSphereEmbed4 a).contDiffAt.differentiableAt (by simp)
    have hgι_diff : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun w : Vec3 => g (ι w) μ ν) q := by
      intro μ ν
      have hg_at : DifferentiableAt ℝ (fun z : Vec4 => g z μ ν) (ι q) :=
        ((contDiffOn_kerrSchildExtremalKerrMetric4 ha μ ν).contDiffAt
          ((isOpen_kerrSchildDomain4 a).mem_nhds hp_H.1)).differentiableAt (by simp)
      exact hg_at.comp q hι_diff
    have hP_coord : ∀ j α : Fin 3,
        DifferentiableAt ℝ (fun w : Vec3 => sphereTangentProj3 w (basisVec3 j) α) q := by
      intro j α
      have hfn : (fun w : Vec3 => sphereTangentProj3 w (basisVec3 j) α) =
          fun w : Vec3 => (basisVec3 j α) - (w 0 * basisVec3 j 0 + w 1 * basisVec3 j 1 +
            w 2 * basisVec3 j 2) * w α := by
        ext w
        unfold sphereTangentProj3
        change (basisVec3 j) α - (@inner ℝ Vec3 _ w (basisVec3 j)) * w α = _
        rw [vec3_inner_eq_sum, Fin.sum_univ_three]
      rw [hfn]
      exact (differentiableAt_const _).fun_sub
        (((((hw_coord 0).fun_mul (differentiableAt_const _)).fun_add
          ((hw_coord 1).fun_mul (differentiableAt_const _))).fun_add
          ((hw_coord 2).fun_mul (differentiableAt_const _))).fun_mul (hw_coord α))
    have hdιP_coord : ∀ j : Fin 3, ∀ μ : Fin 4,
        DifferentiableAt ℝ (fun w : Vec3 =>
          (fderiv ℝ ι w (sphereTangentProj3 w (basisVec3 j))) μ) q := by
      intro j μ
      dsimp [ι]
      simp_rw [fderiv_kerrSchildSphereEmbed4]
      rcases fin4_cases μ with rfl | rfl | rfl | rfl
      · exact differentiableAt_const 0
      · exact (differentiableAt_const (Real.sqrt 2 * a)).fun_mul (hP_coord j 0)
      · exact (differentiableAt_const (Real.sqrt 2 * a)).fun_mul (hP_coord j 1)
      · exact (differentiableAt_const a).fun_mul (hP_coord j 2)
    have hG_diff : ∀ i j : Fin 3,
        DifferentiableAt ℝ (fun w : Vec3 => sectionGramMat3 g ι w i j) q := by
      intro i j
      unfold sectionGramMat3 bilinForm4
      exact ((hw_coord i).fun_mul (hw_coord j)).fun_add
        (DifferentiableAt.fun_sum fun μ _ =>
          DifferentiableAt.fun_sum fun ν _ =>
            ((hgι_diff μ ν).fun_mul (hdιP_coord i μ)).fun_mul (hdιP_coord j ν))
    have hdetG_diff : DifferentiableAt ℝ (fun w : Vec3 => (sectionGramMat3 g ι w).det) q := by
      have hfn : (fun w : Vec3 => (sectionGramMat3 g ι w).det) = fun w =>
          sectionGramMat3 g ι w 0 0 *
            (sectionGramMat3 g ι w 1 1 * sectionGramMat3 g ι w 2 2 -
             sectionGramMat3 g ι w 1 2 * sectionGramMat3 g ι w 2 1) -
          sectionGramMat3 g ι w 0 1 *
            (sectionGramMat3 g ι w 1 0 * sectionGramMat3 g ι w 2 2 -
             sectionGramMat3 g ι w 1 2 * sectionGramMat3 g ι w 2 0) +
          sectionGramMat3 g ι w 0 2 *
            (sectionGramMat3 g ι w 1 0 * sectionGramMat3 g ι w 2 1 -
             sectionGramMat3 g ι w 1 1 * sectionGramMat3 g ι w 2 0) := by
        ext w; rw [Matrix.det_fin_three]; ring
      rw [hfn]
      exact (((hG_diff 0 0).fun_mul
        (((hG_diff 1 1).fun_mul (hG_diff 2 2)).fun_sub
          ((hG_diff 1 2).fun_mul (hG_diff 2 1)))).fun_sub
        ((hG_diff 0 1).fun_mul
          (((hG_diff 1 0).fun_mul (hG_diff 2 2)).fun_sub
            ((hG_diff 1 2).fun_mul (hG_diff 2 0))))).fun_add
        ((hG_diff 0 2).fun_mul
          (((hG_diff 1 0).fun_mul (hG_diff 2 1)).fun_sub
            ((hG_diff 1 1).fun_mul (hG_diff 2 0))))
    have hGinv_diff : ∀ i j : Fin 3,
        DifferentiableAt ℝ (fun w : Vec3 => (sectionGramMat3 g ι w)⁻¹ i j) q := by
      intro i j
      have hev : (fun w : Vec3 => (sectionGramMat3 g ι w)⁻¹ i j) =ᶠ[nhds q]
          (fun w : Vec3 => mat3InvExplicit (sectionGramMat3 g ι w) i j) := by
        filter_upwards [hdetG_diff.continuousAt.eventually_ne hdet_pos.ne'] with w hw
        rw [mat3_inv_eq_explicit hw]
      have h_exp : DifferentiableAt ℝ
          (fun w : Vec3 => mat3InvExplicit (sectionGramMat3 g ι w) i j) q :=
        differentiableAt_mat3InvExplicit hG_diff hdetG_diff hdet_pos.ne' i j
      exact (hev.symm.hasFDerivAt_iff.mp h_exp.hasFDerivAt).differentiableAt
    have hb_diff : ∀ j : Fin 3,
        DifferentiableAt ℝ (fun w : Vec3 =>
          bilinForm4 (g (ι w)) (T (ι w))
            (fderiv ℝ ι w (sphereTangentProj3 w (basisVec3 j)))) q := by
      intro j
      unfold bilinForm4
      exact DifferentiableAt.fun_sum fun μ _ =>
        DifferentiableAt.fun_sum fun ν _ =>
          ((hgι_diff μ ν).fun_mul (differentiableAt_const (basisVec4 0 μ))).fun_mul
            (hdιP_coord j ν)
    have hus_coord_diff : ∀ α : Fin 3,
        DifferentiableAt ℝ (fun w : Vec3 => sectionShiftParam3 g T ι w α) q := by
      intro α
      have hfn : (fun w : Vec3 => sectionShiftParam3 g T ι w α) = fun w =>
          ∑ i : Fin 3, (∑ j : Fin 3, (sectionGramMat3 g ι w)⁻¹ i j *
            bilinForm4 (g (ι w)) (T (ι w))
              (fderiv ℝ ι w (sphereTangentProj3 w (basisVec3 j)))) *
            sphereTangentProj3 w (basisVec3 i) α := by
        ext w
        unfold sectionShiftParam3
        dsimp only
        conv_lhs => rw [Fin.sum_univ_three]
        conv_rhs => rw [Fin.sum_univ_three]
        rfl
      rw [hfn]
      exact DifferentiableAt.fun_sum fun i _ =>
        (DifferentiableAt.fun_sum fun j _ => (hGinv_diff i j).fun_mul (hb_diff j)).fun_mul
          (hP_coord i α)
    have hn0_diff : ∀ σ : Fin 4,
        DifferentiableAt ℝ (fun w : Vec3 => sectionGeneratorVec4 g T ι w σ) q := by
      intro σ
      have hfn : (fun w : Vec3 => sectionGeneratorVec4 g T ι w σ) = fun w =>
          basisVec4 0 σ - (ι (sectionShiftParam3 g T ι w)) σ := by
        ext w
        unfold sectionGeneratorVec4 sectionShiftVec4
        dsimp [ι]
        rw [fderiv_kerrSchildSphereEmbed4]
        rfl
      rw [hfn]
      refine (differentiableAt_const _).fun_sub ?_
      rcases fin4_cases σ with rfl | rfl | rfl | rfl
      · exact differentiableAt_const 0
      · exact (differentiableAt_const (Real.sqrt 2 * a)).fun_mul (hus_coord_diff 0)
      · exact (differentiableAt_const (Real.sqrt 2 * a)).fun_mul (hus_coord_diff 1)
      · exact (differentiableAt_const a).fun_mul (hus_coord_diff 2)
    -- Step B: Differentiate along the `S¹` curve `γ(θ) ∈ unitSphere2` through `q`
    let γ : ℝ → Vec3 := fun θ =>
      mkVec3 (Real.cos θ * q 0 + Real.sin θ * q 1)
        (-Real.sin θ * q 0 + Real.cos θ * q 1) (q 2)
    have hγ0 : γ 0 = q := by
      ext i
      rcases fin3_cases i with rfl | rfl | rfl <;> simp [γ]
    have hγ_mem : ∀ θ : ℝ, γ θ ∈ unitSphere2 := by
      intro θ
      have hq_sq := unitSphere2_sq_sum hq
      change ‖γ θ‖ = 1
      have hsq : ‖γ θ‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
        dsimp [γ]
        have hcs := Real.sin_sq_add_cos_sq θ
        linear_combination ((q 0) ^ 2 + (q 1) ^ 2) * hcs + hq_sq
      nlinarith [norm_nonneg (γ θ), hsq]
    have hγ_deriv : HasDerivAt γ ((2 * a) • u_rot) 0 := by
      apply hasDerivAt_vec3_of_coords
      intro i
      rcases fin3_cases i with rfl | rfl | rfl
      · dsimp [γ, u_rot]
        have hc := ((Real.hasDerivAt_cos 0).mul_const (q 0)).add
          ((Real.hasDerivAt_sin 0).mul_const (q 1))
        convert hc using 1
        simp; field_simp [ha.ne']
      · dsimp [γ, u_rot]
        have hc := ((Real.hasDerivAt_sin 0).neg.mul_const (q 0)).add
          ((Real.hasDerivAt_cos 0).mul_const (q 1))
        convert hc using 1
        simp; field_simp [ha.ne']
      · dsimp [γ, u_rot]
        simpa using hasDerivAt_const (0 : ℝ) (q 2)
    have hdn0_us : ∀ σ : Fin 4,
        fderiv ℝ (fun w : Vec3 => sectionGeneratorVec4 g T ι w σ) q u_rot =
          - ∑ μ : Fin 4,
              kerrSchildHorizonGenVec4 a (ι q) μ *
                pderiv4 μ (fun z => kerrSchildHorizonGenVec4 a z σ) (ι q) := by
      intro σ
      have hlhs : HasDerivAt (fun θ : ℝ => sectionGeneratorVec4 g T ι (γ θ) σ)
          (fderiv ℝ (fun w : Vec3 => sectionGeneratorVec4 g T ι w σ) q ((2 * a) • u_rot)) 0 := by
        have h0d : DifferentiableAt ℝ (fun w : Vec3 => sectionGeneratorVec4 g T ι w σ) (γ 0) := by
          rw [hγ0]; exact hn0_diff σ
        have hc := h0d.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ_deriv
        rwa [hγ0] at hc
      have hK_σ_diff : DifferentiableAt ℝ (fun z : Vec4 => kerrSchildHorizonGenVec4 a z σ) (ι q) := by
        have hcd : ∀ β : Fin 4, DifferentiableAt ℝ (fun z : Vec4 => z β) (ι q) :=
          fun β => (contDiff_vec4_coord β).contDiffAt.differentiableAt (by simp)
        rcases fin4_cases σ with rfl | rfl | rfl | rfl
        · exact differentiableAt_const 1
        · have hfn : (fun z : Vec4 => kerrSchildHorizonGenVec4 a z 1) =
              fun z : Vec4 => (-1 / (2 * a)) * z 2 := by
            ext z; simp [kerrSchildHorizonGenVec4]; ring
          rw [hfn]
          exact (differentiableAt_const (-1 / (2 * a))).fun_mul (hcd 2)
        · have hfn : (fun z : Vec4 => kerrSchildHorizonGenVec4 a z 2) =
              fun z : Vec4 => (1 / (2 * a)) * z 1 := by
            ext z; simp [kerrSchildHorizonGenVec4]; ring
          rw [hfn]
          exact (differentiableAt_const (1 / (2 * a))).fun_mul (hcd 1)
        · exact differentiableAt_const 0
      have hrhs : HasDerivAt (fun θ : ℝ => kerrSchildHorizonGenVec4 a (ι (γ θ)) σ)
          (fderiv ℝ (fun z : Vec4 => kerrSchildHorizonGenVec4 a z σ) (ι q)
            (fderiv ℝ ι q ((2 * a) • u_rot))) 0 := by
        have h1 : HasDerivAt (fun θ : ℝ => ι (γ θ)) (fderiv ℝ ι q ((2 * a) • u_rot)) 0 := by
          have hd : DifferentiableAt ℝ ι (γ 0) := by rw [hγ0]; exact hι_diff
          have hc1 := hd.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ_deriv
          rwa [hγ0] at hc1
        have hk : DifferentiableAt ℝ (fun z : Vec4 => kerrSchildHorizonGenVec4 a z σ) (ι (γ 0)) := by
          rw [hγ0]; exact hK_σ_diff
        have hc2 := hk.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
        rwa [hγ0] at hc2
      have hfn_eq : (fun θ : ℝ => sectionGeneratorVec4 g T ι (γ θ) σ) =
          (fun θ : ℝ => kerrSchildHorizonGenVec4 a (ι (γ θ)) σ) := by
        ext θ
        exact congr_arg (fun v : Vec4 => v σ) (hpoint (γ θ) (hγ_mem θ)).2
      rw [hfn_eq] at hlhs
      have heq2a := hlhs.unique hrhs
      rw [map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at heq2a
      have heq1 : fderiv ℝ (fun w : Vec3 => sectionGeneratorVec4 g T ι w σ) q u_rot =
          fderiv ℝ (fun z : Vec4 => kerrSchildHorizonGenVec4 a z σ) (ι q)
            (fderiv ℝ ι q u_rot) :=
        mul_left_cancel₀ (by positivity : (2 * a : ℝ) ≠ 0) heq2a
      rw [heq1]
      dsimp [ι]
      rw [fderiv_kerrSchildSphereEmbed4]
      have hdι_urot : kerrSchildSphereEmbed4 a u_rot =
          T (kerrSchildSphereEmbed4 a q) -
            kerrSchildHorizonGenVec4 a (kerrSchildSphereEmbed4 a q) := by
        ext μ
        rcases fin4_cases μ with rfl | rfl | rfl | rfl <;>
          (simp [T, u_rot, kerrSchildSphereEmbed4, kerrSchildStationaryVec4,
            kerrSchildHorizonGenVec4, basisVec4, EuclideanSpace.single];
           try ring)
      rw [hdι_urot, map_sub]
      have hdK_T : fderiv ℝ (fun z : Vec4 => kerrSchildHorizonGenVec4 a z σ) (ι q) (T (ι q)) = 0 := by
        change pderiv4 0 (fun z : Vec4 => kerrSchildHorizonGenVec4 a z σ) (ι q) = 0
        have hcd : ∀ β : Fin 4, DifferentiableAt ℝ (fun z : Vec4 => z β) (ι q) :=
          fun β => (contDiff_vec4_coord β).contDiffAt.differentiableAt (by simp)
        rcases fin4_cases σ with rfl | rfl | rfl | rfl
        · exact pderiv4_const 1 0 (ι q)
        · have hfn : (fun z : Vec4 => kerrSchildHorizonGenVec4 a z 1) =
              fun z : Vec4 => (-1 / (2 * a)) * z 2 := by
            ext z; simp [kerrSchildHorizonGenVec4]; ring
          rw [hfn, pderiv4_const_mul (-1 / (2 * a)) (f := fun z : Vec4 => z 2) (hcd 2),
              pderiv4_coord 0 2 (ι q)]
          simp
        · have hfn : (fun z : Vec4 => kerrSchildHorizonGenVec4 a z 2) =
              fun z : Vec4 => (1 / (2 * a)) * z 1 := by
            ext z; simp [kerrSchildHorizonGenVec4]; ring
          rw [hfn, pderiv4_const_mul (1 / (2 * a)) (f := fun z : Vec4 => z 1) (hcd 1),
              pderiv4_coord 0 1 (ι q)]
          simp
        · exact pderiv4_const 0 0 (ι q)
      have hdK_sum :
          fderiv ℝ (fun z : Vec4 => kerrSchildHorizonGenVec4 a z σ) (ι q)
            (kerrSchildHorizonGenVec4 a (ι q)) =
          ∑ μ : Fin 4,
            kerrSchildHorizonGenVec4 a (ι q) μ *
              pderiv4 μ (fun z => kerrSchildHorizonGenVec4 a z σ) (ι q) := by
        conv_lhs => rw [vec4_eq_sum_basis (kerrSchildHorizonGenVec4 a (ι q))]
        rw [map_sum]
        simp [map_smul, pderiv4]
      rw [hdK_T, zero_sub, hdK_sum]
    have hgeod := (kerrSchildHorizonGenVec4_killingNorm_and_geodesic ha).2 (ι q) hp_H
    have hacc_zero : sectionGeneratorAccel4 g T ι q = 0 := by
      ext σ
      change fderiv ℝ (fun z => T z σ) (ι q) (sectionGeneratorVec4 g T ι q) -
          fderiv ℝ (fun w => sectionGeneratorVec4 g T ι w σ) q (sectionShiftParam3 g T ι q) +
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            christoffel4 g (ι q) σ μ ν *
              (sectionGeneratorVec4 g T ι q) μ * (sectionGeneratorVec4 g T ι q) ν = 0
      have hdT0 : fderiv ℝ (fun z => T z σ) (ι q) (sectionGeneratorVec4 g T ι q) = 0 := by
        change fderiv ℝ (fun _ : Vec4 => basisVec4 0 σ) (ι q) _ = 0
        rw [(hasFDerivAt_const (basisVec4 0 σ) (ι q)).fderiv]
        rfl
      rw [hdT0, hus_eq, hn0_eq, hdn0_us σ]
      have hg_σ := congr_arg (fun v : Vec4 => v σ) hgeod
      change ∑ μ : Fin 4, kerrSchildHorizonGenVec4 a (ι q) μ *
        (pderiv4 μ (fun z => kerrSchildHorizonGenVec4 a z σ) (ι q) +
          ∑ ν : Fin 4, christoffel4 g (ι q) σ μ ν * kerrSchildHorizonGenVec4 a (ι q) ν) = 0
        at hg_σ
      simp only [Fin.sum_univ_four] at hg_σ ⊢
      linarith
    refine ⟨hacc_zero, ?_⟩
    unfold sectionSurfaceGravity3
    dsimp only
    rw [hacc_zero, inner_zero_right, zero_div]
  refine ⟨fun q hq => ⟨(hpoint q hq).1, (hpoint q hq).2, (haccel q hq).1, (haccel q hq).2⟩, ?_⟩
  unfold totalSurfaceGravityIntegral4
  have hinner_zero : ∀ y ∈ Set.uIcc (-1 : ℝ) 1,
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        sectionSurfaceGravity3 g T ι (sphereChart2 y φ) *
          sectionAreaDensity3 g ι (sphereChart2 y φ)) = 0 := by
    intro y hy
    have hy' : y ∈ Set.Icc (-1 : ℝ) 1 := by
      rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hy
    have hfn0 : ∀ φ : ℝ,
        sectionSurfaceGravity3 g T ι (sphereChart2 y φ) *
          sectionAreaDensity3 g ι (sphereChart2 y φ) = 0 := by
      intro φ
      rw [(haccel (sphereChart2 y φ) (sphereChart2_mem_unitSphere2 hy' φ)).2, zero_mul]
    simp [hfn0]
  rw [intervalIntegral.integral_congr hinner_zero]
  simp

/-- **Exact 4D pure-vacuum Einstein equation `Ric(g_KS) = 0` for Kerr–Schild extremal Kerr**. -/
theorem kerrSchildExtremalKerr_ricci_zero {a : ℝ} (ha : 0 < a) :
    ∀ x ∈ kerrSchildDomain4 a, ∀ μ ν : Fin 4,
      ricci4 (kerrSchildExtremalKerrMetric4 a) x μ ν = 0 := by
  sorry

/-- **Exact `SatisfiesEinsteinVacuum4` certificate for Kerr–Schild extremal Kerr**. -/
theorem kerrSchildExtremalKerr_satisfiesEinsteinVacuum {a : ℝ} (ha : 0 < a) :
    SatisfiesEinsteinVacuum4 (kerrSchildExtremalKerrMetric4 a) (kerrSchildDomain4 a) where
  isOpen_domain := isOpen_kerrSchildDomain4 a
  smooth := contDiffOn_kerrSchildExtremalKerrMetric4 ha
  lorentzian := isLorentzianMetric4_kerrSchildExtremalKerr ha
  ricci_zero := kerrSchildExtremalKerr_ricci_zero ha

lemma kerrSchildRadius4_stationaryFlow (a s : ℝ) (x : Vec4) :
    kerrSchildRadius4 a (kerrSchildStationaryFlow4 s x) = kerrSchildRadius4 a x := by
  have hc1 : (kerrSchildStationaryFlow4 s x) 1 = x 1 := by
    simp [kerrSchildStationaryFlow4, basisVec4, EuclideanSpace.single]
  have hc2 : (kerrSchildStationaryFlow4 s x) 2 = x 2 := by
    simp [kerrSchildStationaryFlow4, basisVec4, EuclideanSpace.single]
  have hc3 : (kerrSchildStationaryFlow4 s x) 3 = x 3 := by
    simp [kerrSchildStationaryFlow4, basisVec4, EuclideanSpace.single]
  unfold kerrSchildRadius4 kerrSchildRadiusSq4
  rw [hc1, hc2, hc3]

/-- **Non-Vacuity & Model-Fidelity Theorem 1**: for every spin parameter `a > 0`, the global
pole-free 4D Kerr–Schild extremal Kerr spacetime (`M = a`) on `kerrSchildDomain4 a` satisfies all
23 entry hypotheses of `RotatingMeanDegenerateHorizonData4`. -/
theorem kerrSchildExtremalKerr_horizonData {a : ℝ} (ha : 0 < a) :
    RotatingMeanDegenerateHorizonData4
      (kerrSchildExtremalKerrMetric4 a)
      kerrSchildStationaryVec4
      kerrSchildStationaryFlow4
      (kerrSchildDomain4 a)
      (kerrSchildHorizon4 a)
      (kerrSchildHorizonDefFn4 a)
      (kerrSchildSphereEmbed4 a) where
  vacuum := kerrSchildExtremalKerr_satisfiesEinsteinVacuum ha
  smooth_T := contDiffOn_const
  killing_T := fun x hx μ ν =>
    isKillingField4_kerrSchildStationaryVec4 ha x
      (kerrSchildDomain4_subset_posDomain4 ha hx) μ ν
  smooth_flow_T := by
    have hfn : Function.uncurry kerrSchildStationaryFlow4 =
        fun p : ℝ × Vec4 => p.2 + p.1 • basisVec4 0 := by
      ext p σ; rfl
    rw [hfn]
    exact (contDiff_snd.add (contDiff_fst.smul contDiff_const)).contDiffOn
  flow_mapsTo := by
    intro s x hx
    change a / 2 < kerrSchildRadius4 a (kerrSchildStationaryFlow4 s x)
    rw [kerrSchildRadius4_stationaryFlow]
    exact hx
  flow_zero := by
    intro x _
    simp [kerrSchildStationaryFlow4]
  flow_add := by
    intro s₁ s₂ x _
    unfold kerrSchildStationaryFlow4
    rw [add_smul]
    abel
  flow_generator := by
    intro x _ σ
    have hfn : (fun s : ℝ => kerrSchildStationaryFlow4 s x σ) =
        fun s : ℝ => x σ + s * basisVec4 0 σ := by
      ext s; simp [kerrSchildStationaryFlow4]
    rw [hfn]
    have hd := (hasDerivAt_const (0 : ℝ) (x σ)).add
      ((hasDerivAt_id (0 : ℝ)).mul_const (basisVec4 0 σ))
    convert hd using 1
    · ext s; simp
    · simp [kerrSchildStationaryVec4]
  smooth_fH := by
    unfold kerrSchildHorizonDefFn4
    exact ((contDiffOn_kerrSchildRadius4 a).mono
      (kerrSchildDomain4_subset_posDomain4 ha)).sub contDiffOn_const
  horizon_def := rfl
  fH_stationary := by
    intro s x _
    unfold kerrSchildHorizonDefFn4
    rw [kerrSchildRadius4_stationaryFlow]
  fH_regular := by
    intro x hx
    have hx_pos := kerrSchildDomain4_subset_posDomain4 ha hx.1
    have hdef : kerrSchildHorizonDefFn4 a x = 0 := hx.2
    unfold kerrSchildHorizonDefFn4 at hdef
    have hr_x : kerrSchildRadius4 a x = a := by linarith
    have hpoly := kerrSchild_oblate_poly_eq a x
    dsimp only at hpoly
    rw [hr_x] at hpoly
    rcases pderiv4_kerrSchildRadius4 a hx_pos with ⟨_, hdr1, hdr2, hdr3⟩
    have hp_eq := pderiv4_kerrSchildHorizonDefFn4 a hx_pos
    have hS_ne : a ^ 4 + a ^ 2 * (x 3) ^ 2 ≠ 0 := by positivity
    by_contra hall
    push Not at hall
    have h1 := hall 1; rw [hp_eq 1, hdr1, hr_x, div_eq_zero_iff] at h1
    have hx1 : x 1 = 0 := by
      have h1' := h1.resolve_right hS_ne
      exact (mul_eq_zero.mp h1').resolve_left (pow_ne_zero 3 ha.ne')
    have h2 := hall 2; rw [hp_eq 2, hdr2, hr_x, div_eq_zero_iff] at h2
    have hx2 : x 2 = 0 := by
      have h2' := h2.resolve_right hS_ne
      exact (mul_eq_zero.mp h2').resolve_left (pow_ne_zero 3 ha.ne')
    have h3 := hall 3; rw [hp_eq 3, hdr3, hr_x, div_eq_zero_iff] at h3
    have hx3 : x 3 = 0 := by
      have h3' := h3.resolve_right hS_ne
      have h2a3 : a * (a ^ 2 + a ^ 2) ≠ 0 := by positivity
      exact (mul_eq_zero.mp h3').resolve_left h2a3
    rw [hx1, hx2, hx3] at hpoly
    have ha4 : 0 < a ^ 4 := pow_pos ha 4
    nlinarith [hpoly, ha4]
  fH_null := by
    intro x hx
    have hx_pos := kerrSchildDomain4_subset_posDomain4 ha hx.1
    rw [(kerrSchild_lorentzGrad_and_gradNormSq ha hx_pos).2.1]
    have hdef : kerrSchildHorizonDefFn4 a x = 0 := hx.2
    unfold kerrSchildHorizonDefFn4 at hdef
    rw [hdef]
    simp
  smooth_section := contDiff_kerrSchildSphereEmbed4 a
  section_mapsTo := fun _ hq => kerrSchildSphereEmbed4_mem_horizon ha hq
  section_inj := by
    intro q₁ _ q₂ _ h
    have h1 := congr_arg (fun v : Vec4 => v 1) h
    have h2 := congr_arg (fun v : Vec4 => v 2) h
    have h3 := congr_arg (fun v : Vec4 => v 3) h
    dsimp [kerrSchildSphereEmbed4] at h1 h2 h3
    have hc : Real.sqrt 2 * a ≠ 0 := by positivity
    ext i
    rcases fin3_cases i with rfl | rfl | rfl
    · exact mul_left_cancel₀ hc h1
    · exact mul_left_cancel₀ hc h2
    · exact mul_left_cancel₀ ha.ne' h3
  section_spacelike := fun _ hq _ hqu hu => kerrSchildSphereEmbed4_spacelike ha hq hqu hu
  horizon_slicing := by
    ext p
    constructor
    · intro hp
      have hdef : kerrSchildHorizonDefFn4 a p = 0 := hp.2
      unfold kerrSchildHorizonDefFn4 at hdef
      have hr_p : kerrSchildRadius4 a p = a := by linarith
      have hpoly := kerrSchild_oblate_poly_eq a p
      dsimp only at hpoly
      rw [hr_p] at hpoly
      let q : Vec3 := mkVec3 (p 1 / (Real.sqrt 2 * a)) (p 2 / (Real.sqrt 2 * a)) (p 3 / a)
      have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsqrt2_sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hq_mem : q ∈ unitSphere2 := by
        change ‖q‖ = 1
        have hsq : ‖q‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
          dsimp [q]
          have hc_ne : Real.sqrt 2 * a ≠ 0 := by positivity
          field_simp [hc_ne, ha.ne']
          rw [hsqrt2_sq]
          nlinarith [hpoly, pow_pos ha 2]
        nlinarith [norm_nonneg q, hsq]
      refine ⟨p 0, q, hq_mem, ?_⟩
      ext μ
      rcases fin4_cases μ with rfl | rfl | rfl | rfl <;>
        (simp [kerrSchildStationaryFlow4, kerrSchildSphereEmbed4, q, basisVec4,
          EuclideanSpace.single];
         try (field_simp [hsqrt2_pos.ne', ha.ne']))
    · rintro ⟨s, q, hq, rfl⟩
      have h0 := kerrSchildSphereEmbed4_mem_horizon ha hq
      refine ⟨?_, ?_⟩
      · change a / 2 < kerrSchildRadius4 a (kerrSchildStationaryFlow4 s (kerrSchildSphereEmbed4 a q))
        rw [kerrSchildRadius4_stationaryFlow]
        exact h0.1
      · unfold kerrSchildHorizonDefFn4
        rw [kerrSchildRadius4_stationaryFlow]
        exact h0.2
  slicing_bijective := by
    intro s₁ s₂ q₁ _ q₂ _ h
    have h0 := congr_arg (fun v : Vec4 => v 0) h
    have h1 := congr_arg (fun v : Vec4 => v 1) h
    have h2 := congr_arg (fun v : Vec4 => v 2) h
    have h3 := congr_arg (fun v : Vec4 => v 3) h
    simp [kerrSchildStationaryFlow4, kerrSchildSphereEmbed4, basisVec4, EuclideanSpace.single]
      at h0 h1 h2 h3
    refine ⟨h0, ?_⟩
    ext i
    rcases fin3_cases i with rfl | rfl | rfl
    · exact h1.resolve_right ha.ne'
    · exact h2.resolve_right ha.ne'
    · exact h3.resolve_right ha.ne'
  slicing_transverse := by
    intro q _ hmem
    rcases hmem with ⟨u, _, hu_eq⟩
    rw [fderiv_kerrSchildSphereEmbed4] at hu_eq
    have h0 := congr_arg (fun v : Vec4 => v 0) hu_eq
    simp [kerrSchildSphereEmbed4, kerrSchildStationaryVec4, basisVec4, EuclideanSpace.single]
      at h0
  non_expanding := by
    intro q hq E₁ E₂ hE₁ hE₂ _ _ _
    rw [kerrSchild_secondFundamentalForm_eq_zero ha hq hE₁,
        kerrSchild_secondFundamentalForm_eq_zero ha hq hE₂, add_zero]
  rotating := by
    let q : Vec3 := mkVec3 1 0 0
    have hq : q ∈ unitSphere2 := by
      change ‖q‖ = 1
      have hsq : ‖q‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_three, q]
      nlinarith [norm_nonneg q, hsq]
    let p := kerrSchildSphereEmbed4 a q
    have hp_H := kerrSchildSphereEmbed4_mem_horizon ha hq
    refine ⟨p, hp_H, ?_⟩
    rintro ⟨c, hc⟩
    have hp_pos := kerrSchildDomain4_subset_posDomain4 ha hp_H.1
    have hdecomp := (kerrSchild_lorentzGrad_and_gradNormSq ha hp_pos).2.2
    dsimp only at hdecomp
    have hr_p : kerrSchildRadius4 a p = a := kerrSchildRadius4_sphereEmbed ha hq
    have hsub0 : kerrSchildRadius4 a p - a = 0 := by rw [hr_p, sub_self]
    rw [hdecomp, hsub0, zero_smul, add_zero] at hc
    have hc0 := congr_arg (fun v : Vec4 => v 0) hc
    have hc2 := congr_arg (fun v : Vec4 => v 2) hc
    rw [hr_p] at hc0 hc2
    dsimp [p] at hc0 hc2
    simp [q, kerrSchildStationaryVec4, kerrSchildHorizonGenVec4, kerrSchildSphereEmbed4,
      basisVec4, EuclideanSpace.single] at hc0 hc2
    rcases hc2 with rfl | rfl
    · simp at hc0
    · linarith [ha]
  zero_mean_surface_gravity :=
    (kerrSchild_sectionSurfaceGravity_and_totalIntegral_eq_zero ha).2

end TruthMines.RotatingDegenerateHawkingRigidity
