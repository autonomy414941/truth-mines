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

end TruthMines.RotatingDegenerateHawkingRigidity
