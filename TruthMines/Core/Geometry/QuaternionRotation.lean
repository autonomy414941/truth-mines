module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Hamilton Quaternion Rotations on `ℝ³`/`ℝ⁴` and Exact `B⁴` Spherical-Cap Volumes

Reusable low-dimensional Euclidean coordinate helpers (`mk2`, `mk3`, `mk4`, `norm_sq_eq_*`,
`inner_eq_three`, `inner_eq_four`), explicit Lebesgue closed-ball volume formulas in dimensions
`2`, `3`, and `4`, Hamilton quaternion multiplication/conjugation linear isometries on `ℝ⁴`
(`qmul`, `qconj`, `leftMulIsometry`, `rightMulIsometry`), the `SO(3)` unit-quaternion rotation map
`quatRotMap : ℝ⁴ → ℝ³ → ℝ³`, and the measure-preserving `ℝ⁴ ≃ᵐ ℝ² × ℝ²` layer-cake proof of the
exact 4D spherical-cap volume theorem `volume_b4_cap_eq`, shared across
`TruthMines.BorsukLowDimension`, `TruthMines.UnitDistanceDensity3D`,
`TruthMines.UnitDistanceDensity4D`, `TruthMines.RadoDiskCovering`, `TruthMines.RadoBallCovering`,
and `TruthMines.RadoLatticeCovering`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Geometry.QuaternionRotation

open MeasureTheory Set

/-- Construct a vector in `EuclideanSpace ℝ (Fin 2)` from its two coordinates. -/
noncomputable def mk2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x, y]

/-- Construct a vector in `EuclideanSpace ℝ (Fin 3)` from its three coordinates. -/
noncomputable def mk3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

/-- Construct a vector in `EuclideanSpace ℝ (Fin 4)` from its four coordinates. -/
noncomputable def mk4 (a b c d : ℝ) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![a, b, c, d]

@[simp] theorem mk2_0 (x y : ℝ) : mk2 x y 0 = x := rfl
@[simp] theorem mk2_1 (x y : ℝ) : mk2 x y 1 = y := rfl

@[simp] theorem mk3_0 (x y z : ℝ) : mk3 x y z 0 = x := rfl
@[simp] theorem mk3_1 (x y z : ℝ) : mk3 x y z 1 = y := rfl
@[simp] theorem mk3_2 (x y z : ℝ) : mk3 x y z 2 = z := rfl

@[simp] theorem mk4_0 (a b c d : ℝ) : mk4 a b c d 0 = a := rfl
@[simp] theorem mk4_1 (a b c d : ℝ) : mk4 a b c d 1 = b := rfl
@[simp] theorem mk4_2 (a b c d : ℝ) : mk4 a b c d 2 = c := rfl
@[simp] theorem mk4_3 (a b c d : ℝ) : mk4 a b c d 3 = d := rfl

theorem eq_of_coords3 {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

theorem eq_of_coords4 {u v : EuclideanSpace ℝ (Fin 4)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v := by
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem norm_sq_eq_two (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

theorem norm_sq_eq_three (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

theorem norm_sq_eq_four (q : EuclideanSpace ℝ (Fin 4)) :
    ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [Real.norm_eq_abs, sq_abs]

theorem inner_eq_three (a b : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
  simp [mul_comm]

theorem inner_eq_four (a b : EuclideanSpace ℝ (Fin 4)) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
  simp [mul_comm]

/-- The planar Lebesgue measure of a closed disk of radius `r ≥ 0` in `ℝ²` is `r² * π`. -/
theorem volume_closedBall_two (c : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall c r) = ENNReal.ofReal (r ^ 2 * Real.pi) := by
  rw [EuclideanSpace.volume_closedBall]
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hgamma : Real.Gamma ((2 : ℝ) / 2 + 1) = 1 := by
    have : (2 : ℝ) / 2 + 1 = ((1 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]
    norm_num
  simp only [Fintype.card_fin, Nat.cast_ofNat, hgamma, div_one, Real.sq_sqrt hpi]
  rw [← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 2)]

/-- The planar Lebesgue measure of a closed unit disk in `ℝ²` is `π`. -/
theorem volume_closedBall_two_one (c : EuclideanSpace ℝ (Fin 2)) :
    volume (Metric.closedBall c 1) = ENNReal.ofReal Real.pi := by
  rw [volume_closedBall_two c zero_le_one]
  norm_num

/-- The 3D Lebesgue measure of a closed ball of radius `r ≥ 0` in `ℝ³` is `(4 / 3) * r^3 * π`. -/
theorem volume_closedBall_three (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall c r) = ENNReal.ofReal (4 / 3 * r ^ 3 * Real.pi) := by
  rw [EuclideanSpace.volume_closedBall]
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hgamma : Real.Gamma ((3 : ℝ) / 2 + 1) = 3 / 4 * √Real.pi := by
    have h1 : (3 : ℝ) / 2 + 1 = (3 / 2 : ℝ) + 1 := rfl
    rw [h1, Real.Gamma_add_one (by norm_num : (3 : ℝ) / 2 ≠ 0)]
    have h2 : (3 : ℝ) / 2 = (1 / 2 : ℝ) + 1 := by norm_num
    rw [h2, Real.Gamma_add_one (by norm_num : (1 : ℝ) / 2 ≠ 0), Real.Gamma_one_half_eq]
    ring
  simp only [Fintype.card_fin, Nat.cast_ofNat, hgamma]
  have hsqrt_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hrat : √Real.pi ^ 3 / (3 / 4 * √Real.pi) = 4 / 3 * Real.pi := by
    have hsq : √Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi
    have hcube : √Real.pi ^ 3 = Real.pi * √Real.pi := by
      calc √Real.pi ^ 3 = √Real.pi ^ 2 * √Real.pi := by ring
        _ = Real.pi * √Real.pi := by rw [hsq]
    rw [hcube]
    field_simp [hsqrt_ne]
  rw [hrat, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 3)]
  congr 1
  ring

/-- The 3D Lebesgue measure of a closed unit ball in `ℝ³` is `(4 / 3) * π`. -/
theorem volume_closedBall_three_one (c : EuclideanSpace ℝ (Fin 3)) :
    volume (Metric.closedBall c 1) = ENNReal.ofReal (4 / 3 * Real.pi) := by
  rw [volume_closedBall_three c zero_le_one]
  norm_num

/-- The 4D Lebesgue measure of a closed ball of radius `r ≥ 0` in `ℝ⁴` is `(1 / 2) * r^4 * π^2`. -/
theorem volume_closedBall_four (c : EuclideanSpace ℝ (Fin 4)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall c r) = ENNReal.ofReal (1 / 2 * r ^ 4 * Real.pi ^ 2) := by
  rw [EuclideanSpace.volume_closedBall]
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hgamma : Real.Gamma ((4 : ℝ) / 2 + 1) = 2 := by
    have : (4 : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]
    norm_num
  simp only [Fintype.card_fin, Nat.cast_ofNat, hgamma]
  have hpow : √Real.pi ^ 4 = Real.pi ^ 2 := by
    calc √Real.pi ^ 4 = (√Real.pi ^ 2) ^ 2 := by ring
      _ = Real.pi ^ 2 := by rw [Real.sq_sqrt hpi]
  rw [hpow, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_mul (pow_nonneg hr 4)]
  congr 1
  ring

/-- The 4D Lebesgue measure of a closed unit ball in `ℝ⁴` is `π^2 / 2`. -/
theorem volume_closedBall_four_one (c : EuclideanSpace ℝ (Fin 4)) :
    volume (Metric.closedBall c 1) = ENNReal.ofReal (Real.pi ^ 2 / 2) := by
  rw [volume_closedBall_four c zero_le_one]
  congr 1
  ring

/-- Third standard basis vector `e₃ = (0, 0, 1)` in `ℝ³`. -/
noncomputable def e3 : EuclideanSpace ℝ (Fin 3) := mk3 0 0 1

theorem norm_e3 : ‖e3‖ = 1 := by
  have hsq : ‖e3‖ ^ 2 = 1 := by
    rw [norm_sq_eq_three]
    norm_num [e3]
  nlinarith [norm_nonneg e3]

/-! ## Quaternion algebra on `ℝ⁴` -/

/-- Hamilton quaternion product on `ℝ⁴`. -/
noncomputable def qmul (p q : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  mk4
    (p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3)
    (p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2)
    (p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1)
    (p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0)

/-- Quaternion conjugation `(q₀, q₁, q₂, q₃) ↦ (q₀, -q₁, -q₂, -q₃)`. -/
noncomputable def qconj (q : EuclideanSpace ℝ (Fin 4)) : EuclideanSpace ℝ (Fin 4) :=
  mk4 (q 0) (-q 1) (-q 2) (-q 3)

/-- Euler's four-square identity: `‖p * q‖² = ‖p‖² * ‖q‖²`. -/
theorem qmul_norm_sq (p q : EuclideanSpace ℝ (Fin 4)) :
    ‖qmul p q‖ ^ 2 = ‖p‖ ^ 2 * ‖q‖ ^ 2 := by
  rw [norm_sq_eq_four, norm_sq_eq_four, norm_sq_eq_four]
  simp only [qmul, mk4_0, mk4_1, mk4_2, mk4_3]
  ring

theorem qmul_norm (p q : EuclideanSpace ℝ (Fin 4)) :
    ‖qmul p q‖ = ‖p‖ * ‖q‖ := by
  have hsq := qmul_norm_sq p q
  have h1 : 0 ≤ ‖qmul p q‖ := norm_nonneg _
  have h2 : 0 ≤ ‖p‖ * ‖q‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

theorem qconj_norm_sq (q : EuclideanSpace ℝ (Fin 4)) :
    ‖qconj q‖ ^ 2 = ‖q‖ ^ 2 := by
  rw [norm_sq_eq_four, norm_sq_eq_four]
  simp only [qconj, mk4_0, mk4_1, mk4_2, mk4_3]
  ring

theorem qconj_norm (q : EuclideanSpace ℝ (Fin 4)) :
    ‖qconj q‖ = ‖q‖ := by
  have hsq := qconj_norm_sq q
  nlinarith [norm_nonneg (qconj q), norm_nonneg q]

theorem qmul_qconj_cancel_left {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ = 1)
    (q : EuclideanSpace ℝ (Fin 4)) :
    qmul (qconj p) (qmul p q) = q := by
  have hsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by
    rw [← norm_sq_eq_four, hp]; norm_num
  refine eq_of_coords4 ?_ ?_ ?_ ?_ <;>
    simp only [qmul, qconj, mk4_0, mk4_1, mk4_2, mk4_3]
  · linear_combination q 0 * hsq
  · linear_combination q 1 * hsq
  · linear_combination q 2 * hsq
  · linear_combination q 3 * hsq

theorem qmul_qconj_cancel_right {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ = 1)
    (q : EuclideanSpace ℝ (Fin 4)) :
    qmul (qmul q p) (qconj p) = q := by
  have hsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by
    rw [← norm_sq_eq_four, hp]; norm_num
  refine eq_of_coords4 ?_ ?_ ?_ ?_ <;>
    simp only [qmul, qconj, mk4_0, mk4_1, mk4_2, mk4_3]
  · linear_combination q 0 * hsq
  · linear_combination q 1 * hsq
  · linear_combination q 2 * hsq
  · linear_combination q 3 * hsq

/-- Left multiplication by a unit quaternion is a linear isometry equivalence of `ℝ⁴`. -/
noncomputable def leftMulIsometry (p : EuclideanSpace ℝ (Fin 4)) (hp : ‖p‖ = 1) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun := qmul p
  invFun := qmul (qconj p)
  left_inv := qmul_qconj_cancel_left hp
  right_inv q := by
    have hpc : ‖qconj p‖ = 1 := by rw [qconj_norm, hp]
    have hcc : qconj (qconj p) = p := by
      refine eq_of_coords4 ?_ ?_ ?_ ?_ <;> simp [qconj]
    simpa [hcc] using qmul_qconj_cancel_left hpc q
  map_add' x y := by
    refine eq_of_coords4 ?_ ?_ ?_ ?_ <;>
      simp only [qmul, mk4_0, mk4_1, mk4_2, mk4_3, PiLp.add_apply] <;> ring
  map_smul' c x := by
    refine eq_of_coords4 ?_ ?_ ?_ ?_ <;>
      simp only [qmul, mk4_0, mk4_1, mk4_2, mk4_3, PiLp.smul_apply, smul_eq_mul,
        RingHom.id_apply] <;> ring
  norm_map' x := by
    change ‖qmul p x‖ = ‖x‖
    rw [qmul_norm, hp, one_mul]

/-- Right multiplication by a unit quaternion is a linear isometry equivalence of `ℝ⁴`. -/
noncomputable def rightMulIsometry (p : EuclideanSpace ℝ (Fin 4)) (hp : ‖p‖ = 1) :
    EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun q := qmul q p
  invFun q := qmul q (qconj p)
  left_inv := qmul_qconj_cancel_right hp
  right_inv q := by
    have hpc : ‖qconj p‖ = 1 := by rw [qconj_norm, hp]
    have hcc : qconj (qconj p) = p := by
      refine eq_of_coords4 ?_ ?_ ?_ ?_ <;> simp [qconj]
    simpa [hcc] using qmul_qconj_cancel_right hpc q
  map_add' x y := by
    refine eq_of_coords4 ?_ ?_ ?_ ?_ <;>
      simp only [qmul, mk4_0, mk4_1, mk4_2, mk4_3, PiLp.add_apply] <;> ring
  map_smul' c x := by
    refine eq_of_coords4 ?_ ?_ ?_ ?_ <;>
      simp only [qmul, mk4_0, mk4_1, mk4_2, mk4_3, PiLp.smul_apply, smul_eq_mul,
        RingHom.id_apply] <;> ring
  norm_map' x := by
    change ‖qmul x p‖ = ‖x‖
    rw [qmul_norm, hp, mul_one]

/-! ## 3D rotations from nonzero quaternions -/

/-- Orthogonal rotation of `ℝ³` associated to `q ∈ ℝ⁴` (returning `0` at `q = 0`). -/
noncomputable def quatRotMap (q : EuclideanSpace ℝ (Fin 4)) (v : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  mk3
    (((q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2) * v 0 +
      2 * (q 1 * q 2 - q 0 * q 3) * v 1 +
      2 * (q 1 * q 3 + q 0 * q 2) * v 2) / ‖q‖ ^ 2)
    ((2 * (q 1 * q 2 + q 0 * q 3) * v 0 +
      (q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2) * v 1 +
      2 * (q 2 * q 3 - q 0 * q 1) * v 2) / ‖q‖ ^ 2)
    ((2 * (q 1 * q 3 - q 0 * q 2) * v 0 +
      2 * (q 2 * q 3 + q 0 * q 1) * v 1 +
      (q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2) * v 2) / ‖q‖ ^ 2)

theorem quatRotMap_norm_sq {q : EuclideanSpace ℝ (Fin 4)} (hq : q ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖quatRotMap q v‖ ^ 2 = ‖v‖ ^ 2 := by
  have h4 : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := norm_sq_eq_four q
  have h4ne : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 ≠ 0 := by
    rw [← h4]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)
  rw [norm_sq_eq_three, norm_sq_eq_three]
  simp only [quatRotMap, mk3_0, mk3_1, mk3_2, h4]
  field_simp [h4ne]
  ring

theorem quatRotMap_norm {q : EuclideanSpace ℝ (Fin 4)} (hq : q ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    ‖quatRotMap q v‖ = ‖v‖ := by
  have hsq := quatRotMap_norm_sq hq v
  nlinarith [norm_nonneg (quatRotMap q v), norm_nonneg v]

theorem quatRotMap_mul {p q : EuclideanSpace ℝ (Fin 4)} (hp : p ≠ 0) (hq : q ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    quatRotMap (qmul p q) v = quatRotMap p (quatRotMap q v) := by
  have hp2 : ‖p‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
  have hq2 : ‖q‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)
  have hmul_sq : ‖qmul p q‖ ^ 2 = ‖p‖ ^ 2 * ‖q‖ ^ 2 := qmul_norm_sq p q
  refine eq_of_coords3 ?_ ?_ ?_ <;>
    · simp only [quatRotMap, mk3_0, mk3_1, mk3_2]
      rw [hmul_sq]
      simp only [qmul, mk4_0, mk4_1, mk4_2, mk4_3]
      field_simp [hp2, hq2]
      ring

theorem quatRotMap_qconj_cancel {q : EuclideanSpace ℝ (Fin 4)} (hq : q ≠ 0)
    (v : EuclideanSpace ℝ (Fin 3)) :
    quatRotMap (qconj q) (quatRotMap q v) = v := by
  have h4 : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := norm_sq_eq_four q
  have h4ne : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 ≠ 0 := by
    rw [← h4]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)
  have hcq : qconj q ≠ 0 := by
    intro h; apply hq; rw [← norm_eq_zero, ← qconj_norm, h, norm_zero]
  rw [← quatRotMap_mul hcq hq v]
  have hprod : ‖qmul (qconj q) q‖ ^ 2 = (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) ^ 2 := by
    rw [qmul_norm_sq, qconj_norm_sq, h4]; ring
  refine eq_of_coords3 ?_ ?_ ?_ <;>
    · simp only [quatRotMap, mk3_0, mk3_1, mk3_2]
      rw [hprod]
      simp only [qmul, qconj, mk4_0, mk4_1, mk4_2, mk4_3]
      field_simp [h4ne]
      ring

/-- For nonzero `q ∈ ℝ⁴`, `quatRotMap q` is a linear isometry equivalence of `ℝ³`. -/
noncomputable def quatRotLinearIsometry (q : EuclideanSpace ℝ (Fin 4)) (hq : q ≠ 0) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun := quatRotMap q
  invFun := quatRotMap (qconj q)
  left_inv := quatRotMap_qconj_cancel hq
  right_inv v := by
    have hcq : qconj q ≠ 0 := by
      intro h; apply hq; rw [← norm_eq_zero, ← qconj_norm, h, norm_zero]
    have hcc : qconj (qconj q) = q := by ext k; fin_cases k <;> simp [qconj, mk4]
    simpa [hcc] using quatRotMap_qconj_cancel hcq v
  map_add' x y := by
    ext k; fin_cases k <;> dsimp only [quatRotMap, mk3] <;> simp <;> ring
  map_smul' c x := by
    ext k; fin_cases k <;> dsimp only [quatRotMap, mk3] <;> simp <;> ring
  norm_map' := quatRotMap_norm hq

theorem inner_quatRotMap {q : EuclideanSpace ℝ (Fin 4)} (hq : q ≠ 0)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (quatRotMap q u) (quatRotMap q v) = inner ℝ u v :=
  (quatRotLinearIsometry q hq).inner_map_map u v

theorem inner_quatRotMap_left_qconj {p : EuclideanSpace ℝ (Fin 4)} (hp : p ≠ 0)
    (u v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (quatRotMap p u) v = inner ℝ u (quatRotMap (qconj p) v) := by
  have h1 := inner_quatRotMap hp u (quatRotMap (qconj p) v)
  have hcq : qconj p ≠ 0 := by
    intro h; apply hp; rw [← norm_eq_zero, ← qconj_norm, h, norm_zero]
  have hcc : qconj (qconj p) = p := by ext k; fin_cases k <;> simp [qconj, mk4]
  have hinv : quatRotMap p (quatRotMap (qconj p) v) = v := by
    simpa [hcc] using quatRotMap_qconj_cancel hcq v
  rw [hinv] at h1
  exact h1

/-- Transitivity of quaternion rotations on `S²`: every unit vector in `ℝ³` is the image of `e₃`
under some unit quaternion. -/
theorem exists_unitQuat_rot_e3 (v : EuclideanSpace ℝ (Fin 3)) (hv : ‖v‖ = 1) :
    ∃ p : EuclideanSpace ℝ (Fin 4), ‖p‖ = 1 ∧ quatRotMap p e3 = v := by
  have hvsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
    rw [← norm_sq_eq_three, hv]; norm_num
  by_cases hv2 : 0 ≤ v 2
  · let d : ℝ := √(2 * (1 + v 2))
    have hd_pos : 0 < d := Real.sqrt_pos.mpr (by linarith)
    have hd_sq : d ^ 2 = 2 * (1 + v 2) := Real.sq_sqrt (by linarith)
    let p : EuclideanSpace ℝ (Fin 4) := mk4 ((1 + v 2) / d) (-v 1 / d) (v 0 / d) 0
    have hp_sq : ‖p‖ ^ 2 = 1 := by
      rw [norm_sq_eq_four]
      simp only [p, mk4_0, mk4_1, mk4_2, mk4_3]
      field_simp [hd_pos.ne']
      rw [hd_sq]
      nlinarith
    have hp_norm : ‖p‖ = 1 := by nlinarith [norm_nonneg p]
    refine ⟨p, hp_norm, ?_⟩
    refine eq_of_coords3 ?_ ?_ ?_ <;>
      · simp only [quatRotMap, p, e3, mk3_0, mk3_1, mk3_2, mk4_0, mk4_1, mk4_2, mk4_3, hp_sq]
        field_simp [hd_pos.ne']
        rw [hd_sq]
        nlinarith
  · push Not at hv2
    let d : ℝ := √(2 * (1 - v 2))
    have hd_pos : 0 < d := Real.sqrt_pos.mpr (by linarith)
    have hd_sq : d ^ 2 = 2 * (1 - v 2) := Real.sq_sqrt (by linarith)
    let p' : EuclideanSpace ℝ (Fin 4) := mk4 ((1 - v 2) / d) (v 1 / d) (v 0 / d) 0
    let i4 : EuclideanSpace ℝ (Fin 4) := mk4 0 1 0 0
    let p : EuclideanSpace ℝ (Fin 4) := qmul i4 p'
    have hi_sq : ‖i4‖ ^ 2 = 1 := by rw [norm_sq_eq_four]; norm_num [i4]
    have hi_ne : i4 ≠ 0 := by intro h; rw [h, norm_zero] at hi_sq; norm_num at hi_sq
    have hp'_sq : ‖p'‖ ^ 2 = 1 := by
      rw [norm_sq_eq_four]
      simp only [p', mk4_0, mk4_1, mk4_2, mk4_3]
      field_simp [hd_pos.ne']
      rw [hd_sq]
      nlinarith
    have hp'_ne : p' ≠ 0 := by intro h; rw [h, norm_zero] at hp'_sq; norm_num at hp'_sq
    have hp_sq : ‖p‖ ^ 2 = 1 := by rw [show p = qmul i4 p' from rfl, qmul_norm_sq, hi_sq, hp'_sq]; norm_num
    have hp_norm : ‖p‖ = 1 := by nlinarith [norm_nonneg p]
    refine ⟨p, hp_norm, ?_⟩
    have hstep : quatRotMap p' e3 = mk3 (v 0) (-v 1) (-v 2) := by
      refine eq_of_coords3 ?_ ?_ ?_ <;>
        · simp only [quatRotMap, p', e3, mk3_0, mk3_1, mk3_2, mk4_0, mk4_1, mk4_2, mk4_3, hp'_sq]
          field_simp [hd_pos.ne']
          rw [hd_sq]
          nlinarith
    rw [show p = qmul i4 p' from rfl, quatRotMap_mul hi_ne hp'_ne e3, hstep]
    refine eq_of_coords3 ?_ ?_ ?_ <;>
      · simp only [quatRotMap, i4, mk3_0, mk3_1, mk3_2, mk4_0, mk4_1, mk4_2, mk4_3, hi_sq]
        ring

/-- `q ↦ quatRotMap q w` is Borel measurable for every fixed `w ∈ ℝ³`. -/
theorem measurable_quatRotMap_const (w : EuclideanSpace ℝ (Fin 3)) :
    Measurable (fun q : EuclideanSpace ℝ (Fin 4) => quatRotMap q w) := by
  have hpi : Measurable (fun q : EuclideanSpace ℝ (Fin 4) =>
      WithLp.ofLp (quatRotMap q w)) := by
    rw [measurable_pi_iff]
    intro k
    have hc0 : Measurable (fun q : EuclideanSpace ℝ (Fin 4) => q 0) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable
    have hc1 : Measurable (fun q : EuclideanSpace ℝ (Fin 4) => q 1) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 1).measurable
    have hc2 : Measurable (fun q : EuclideanSpace ℝ (Fin 4) => q 2) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 2).measurable
    have hc3 : Measurable (fun q : EuclideanSpace ℝ (Fin 4) => q 3) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 3).measurable
    have hnorm2 : Measurable (fun q : EuclideanSpace ℝ (Fin 4) => ‖q‖ ^ 2) :=
      (continuous_norm.pow 2).measurable
    fin_cases k
    · change Measurable (fun q : EuclideanSpace ℝ (Fin 4) =>
        ((q 0 ^ 2 + q 1 ^ 2 - q 2 ^ 2 - q 3 ^ 2) * w 0 +
          2 * (q 1 * q 2 - q 0 * q 3) * w 1 +
          2 * (q 1 * q 3 + q 0 * q 2) * w 2) / ‖q‖ ^ 2)
      fun_prop
    · change Measurable (fun q : EuclideanSpace ℝ (Fin 4) =>
        (2 * (q 1 * q 2 + q 0 * q 3) * w 0 +
          (q 0 ^ 2 - q 1 ^ 2 + q 2 ^ 2 - q 3 ^ 2) * w 1 +
          2 * (q 2 * q 3 - q 0 * q 1) * w 2) / ‖q‖ ^ 2)
      fun_prop
    · change Measurable (fun q : EuclideanSpace ℝ (Fin 4) =>
        (2 * (q 1 * q 3 - q 0 * q 2) * w 0 +
          2 * (q 2 * q 3 + q 0 * q 1) * w 1 +
          (q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2) * w 2) / ‖q‖ ^ 2)
      fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp hpi

/-! ## Measure-preserving splitting `ℝ⁴ ≃ᵐ ℝ² × ℝ²` -/

/-- Orthogonal coordinate permutation `(q₀, q₁, q₂, q₃) ↦ (q₀, q₃, q₁, q₂)` on `ℝ⁴`. -/
noncomputable def swap13 : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) where
  toFun q := mk4 (q 0) (q 3) (q 1) (q 2)
  invFun q := mk4 (q 0) (q 2) (q 3) (q 1)
  left_inv q := by ext k; fin_cases k <;> simp [mk4]
  right_inv q := by ext k; fin_cases k <;> simp [mk4]
  map_add' x y := by ext k; fin_cases k <;> simp [mk4]
  map_smul' c x := by ext k; fin_cases k <;> simp [mk4]
  norm_map' q := by
    change ‖mk4 (q 0) (q 3) (q 1) (q 2)‖ = ‖q‖
    have hsq : ‖mk4 (q 0) (q 3) (q 1) (q 2)‖ ^ 2 = ‖q‖ ^ 2 := by
      rw [norm_sq_eq_four, norm_sq_eq_four]
      simp only [mk4_0, mk4_1, mk4_2, mk4_3]
      ring
    nlinarith [norm_nonneg (mk4 (q 0) (q 3) (q 1) (q 2)), norm_nonneg q]

/-- Measurable equivalence `ℝ⁴ ≃ᵐ ℝ² × ℝ²` grouping `(q₀, q₃)` and `(q₁, q₂)`. -/
noncomputable def split2x2 :
    EuclideanSpace ℝ (Fin 4) ≃ᵐ (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) where
  toFun q := (mk2 (q 0) (q 3), mk2 (q 1) (q 2))
  invFun xy := mk4 (xy.1 0) (xy.2 0) (xy.2 1) (xy.1 1)
  left_inv q := by ext k; fin_cases k <;> simp [mk2, mk4]
  right_inv xy := by
    ext k <;> fin_cases k <;> simp [mk2, mk4]
  measurable_toFun := by
    have hc0 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) => q 0) :=
      PiLp.continuous_apply 2 (fun _ => ℝ) 0
    have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) => q 1) :=
      PiLp.continuous_apply 2 (fun _ => ℝ) 1
    have hc2 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) => q 2) :=
      PiLp.continuous_apply 2 (fun _ => ℝ) 2
    have hc3 : Continuous (fun q : EuclideanSpace ℝ (Fin 4) => q 3) :=
      PiLp.continuous_apply 2 (fun _ => ℝ) 3
    have h1 : Measurable (fun q : EuclideanSpace ℝ (Fin 4) => mk2 (q 0) (q 3)) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp ?_
      rw [measurable_pi_iff]
      intro k; fin_cases k
      · simpa using hc0.measurable
      · simpa using hc3.measurable
    have h2 : Measurable (fun q : EuclideanSpace ℝ (Fin 4) => mk2 (q 1) (q 2)) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp ?_
      rw [measurable_pi_iff]
      intro k; fin_cases k
      · simpa using hc1.measurable
      · simpa using hc2.measurable
    exact h1.prodMk h2
  measurable_invFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).measurable.comp ?_
    rw [measurable_pi_iff]
    have ha0 : Continuous (fun xy : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => xy.1 0) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 0).comp continuous_fst
    have ha1 : Continuous (fun xy : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => xy.1 1) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 1).comp continuous_fst
    have hb0 : Continuous (fun xy : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => xy.2 0) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 0).comp continuous_snd
    have hb1 : Continuous (fun xy : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => xy.2 1) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 1).comp continuous_snd
    intro k; fin_cases k
    · simpa using ha0.measurable
    · simpa using hb0.measurable
    · simpa using hb1.measurable
    · simpa using ha1.measurable

theorem volume_preserving_split2x2 :
    MeasurePreserving split2x2 (volume : Measure (EuclideanSpace ℝ (Fin 4)))
      ((volume : Measure (EuclideanSpace ℝ (Fin 2))).prod
        (volume : Measure (EuclideanSpace ℝ (Fin 2)))) := by
  let mp0 := swap13.measurePreserving
  let mp1 := PiLp.volume_preserving_ofLp (Fin 4)
  let mp2 := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  let mp3 := MeasurePreserving.id (volume : Measure ℝ) |>.prod
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)
  have hprodAssoc :
      MeasurePreserving MeasurableEquiv.prodAssoc
        (((volume : Measure ℝ).prod (volume : Measure ℝ)).prod (volume : Measure (Fin 2 → ℝ)))
        ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure (Fin 2 → ℝ)))) :=
    ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  let mp4 := hprodAssoc.symm
  let mp5 := (volume_preserving_finTwoArrow ℝ).symm.prod
      (MeasurePreserving.id (volume : Measure (Fin 2 → ℝ)))
  let mp6 := (PiLp.volume_preserving_toLp (Fin 2)).prod (PiLp.volume_preserving_toLp (Fin 2))
  have hcomp := (((((mp6.comp mp5).comp mp4).comp mp3).comp mp2).comp mp1).comp mp0
  have hfun :
      ((((((Prod.map (WithLp.toLp 2) (WithLp.toLp 2) ∘
        Prod.map (MeasurableEquiv.finTwoArrow.symm) id) ∘
        MeasurableEquiv.prodAssoc.symm) ∘
        Prod.map id (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0)) ∘
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0) ∘
        WithLp.ofLp) ∘ (swap13 : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))) =
      split2x2 := by
    funext q
    ext k <;> fin_cases k <;> rfl
  rw [← hfun]
  exact hcomp

/-! ## Exact 4D spherical cap volume -/

/-- Exact 4D volume of the north-pole cone-ball intersection
`{q ∈ B⁴ | q₁² + q₂² ≤ λ * (q₀² + q₃²)}`: equals `(λ / (1 + λ)) * volume B⁴`. -/
theorem volume_b4_cone_eq {lam : ℝ} (hlam : 0 ≤ lam) :
    volume {q : EuclideanSpace ℝ (Fin 4) |
      ‖q‖ ≤ 1 ∧ q 1 ^ 2 + q 2 ^ 2 ≤ lam * (q 0 ^ 2 + q 3 ^ 2)} =
    ENNReal.ofReal (lam / (1 + lam)) *
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  let T : Set (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    {xy | ‖xy.1‖ ^ 2 + ‖xy.2‖ ^ 2 ≤ 1 ∧ ‖xy.2‖ ^ 2 ≤ lam * ‖xy.1‖ ^ 2}
  have hT_meas : MeasurableSet T := by
    have h1 : Continuous (fun xy : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        ‖xy.1‖ ^ 2 + ‖xy.2‖ ^ 2) := by fun_prop
    have h2 : Continuous (fun xy : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        ‖xy.2‖ ^ 2) := by fun_prop
    have h3 : Continuous (fun xy : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        lam * ‖xy.1‖ ^ 2) := by fun_prop
    exact (isClosed_le h1 continuous_const).measurableSet.inter
      (isClosed_le h2 h3).measurableSet
  have hpre : split2x2 ⁻¹' T =
      {q : EuclideanSpace ℝ (Fin 4) |
        ‖q‖ ≤ 1 ∧ q 1 ^ 2 + q 2 ^ 2 ≤ lam * (q 0 ^ 2 + q 3 ^ 2)} := by
    ext q
    change (‖mk2 (q 0) (q 3)‖ ^ 2 + ‖mk2 (q 1) (q 2)‖ ^ 2 ≤ 1 ∧
        ‖mk2 (q 1) (q 2)‖ ^ 2 ≤ lam * ‖mk2 (q 0) (q 3)‖ ^ 2) ↔
      (‖q‖ ≤ 1 ∧ q 1 ^ 2 + q 2 ^ 2 ≤ lam * (q 0 ^ 2 + q 3 ^ 2))
    rw [norm_sq_eq_two, norm_sq_eq_two]
    simp only [mk2_0, mk2_1]
    have h4 : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := norm_sq_eq_four q
    have hnorm_iff : ‖q‖ ≤ 1 ↔ ‖q‖ ^ 2 ≤ 1 := by
      constructor
      · intro h; nlinarith [norm_nonneg q]
      · intro h; nlinarith [norm_nonneg q]
    rw [hnorm_iff, h4]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [← hpre, volume_preserving_split2x2.measure_preimage hT_meas.nullMeasurableSet,
    Measure.prod_apply hT_meas]
  -- Evaluate the y-fiber for every x ∈ ℝ².
  have hfiber : ∀ x : EuclideanSpace ℝ (Fin 2),
      volume (Prod.mk x ⁻¹' T) =
        ENNReal.ofReal Real.pi *
          ENNReal.ofReal (max 0 (min (1 - ‖x‖ ^ 2) (lam * ‖x‖ ^ 2))) := by
    intro x
    by_cases hx : ‖x‖ ^ 2 ≤ 1
    · let R2 : ℝ := min (1 - ‖x‖ ^ 2) (lam * ‖x‖ ^ 2)
      have hR2_nn : 0 ≤ R2 := le_min (by linarith) (mul_nonneg hlam (sq_nonneg _))
      have heq_ball : Prod.mk x ⁻¹' T = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) √R2 := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, Metric.mem_closedBall, dist_zero_right]
        constructor
        · rintro ⟨h1, h2⟩
          have hy2 : ‖y‖ ^ 2 ≤ R2 := le_min (by linarith) h2
          exact (Real.le_sqrt (norm_nonneg y) hR2_nn).mpr hy2
        · intro hy
          have hy2 : ‖y‖ ^ 2 ≤ R2 := by
            have := sq_le_sq' (by linarith [norm_nonneg y, Real.sqrt_nonneg R2]) hy
            rwa [Real.sq_sqrt hR2_nn] at this
          exact ⟨by linarith [min_le_left (1 - ‖x‖ ^ 2) (lam * ‖x‖ ^ 2)],
            hy2.trans (min_le_right _ _)⟩
      rw [heq_ball, volume_closedBall_two 0 (Real.sqrt_nonneg R2), Real.sq_sqrt hR2_nn,
        max_eq_right hR2_nn, mul_comm R2 Real.pi, ENNReal.ofReal_mul Real.pi_pos.le]
    · push Not at hx
      have hempty : Prod.mk x ⁻¹' T = ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, T, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, _⟩
        nlinarith [sq_nonneg ‖y‖]
      have hmin_neg : min (1 - ‖x‖ ^ 2) (lam * ‖x‖ ^ 2) ≤ 0 :=
        (min_le_left _ _).trans (by linarith)
      rw [hempty, measure_empty, max_eq_left hmin_neg, ENNReal.ofReal_zero, mul_zero]
  simp_rw [hfiber]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- Case lam = 0 is immediate.
  rcases eq_or_lt_of_le hlam with rfl | hlam_pos
  · simp
  -- For lam > 0, apply the layer-cake formula to `f x = max 0 (min (1 - ‖x‖²) (lam * ‖x‖²))`.
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x => max 0 (min (1 - ‖x‖ ^ 2) (lam * ‖x‖ ^ 2))
  have hf_nn : 0 ≤ᵐ[volume] f := Filter.Eventually.of_forall (fun x => le_max_left _ _)
  have hf_meas : AEMeasurable f volume := by
    have hcont : Continuous f := by fun_prop
    exact hcont.measurable.aemeasurable
  rw [MeasureTheory.lintegral_eq_lintegral_meas_lt volume hf_nn hf_meas]
  let Tmax : ℝ := lam / (1 + lam)
  have hTmax_pos : 0 < Tmax := div_pos hlam_pos (by linarith)
  have hTmax_lt1 : Tmax < 1 := (div_lt_one (by linarith : 0 < 1 + lam)).mpr (by linarith)
  -- For each t > 0, compute `volume {x | t < f x}`.
  have hslice : ∀ t ∈ Set.Ioi (0 : ℝ),
      volume {x : EuclideanSpace ℝ (Fin 2) | t < f x} =
        if t < Tmax then ENNReal.ofReal ((1 - t * ((1 + lam) / lam)) * Real.pi) else 0 := by
    intro t ht
    have ht_pos : 0 < t := ht
    split_ifs with hlt
    · have h1t : 0 < 1 - t := by linarith
      have htlam : 0 < t / lam := div_pos ht_pos hlam_pos
      have hrad_lt : t / lam < 1 - t := by
        have hmul : t * (1 + lam) < lam := (lt_div_iff₀ (by linarith : 0 < 1 + lam)).mp hlt
        exact (div_lt_iff₀ hlam_pos).mpr (by linarith)
      have hset : {x : EuclideanSpace ℝ (Fin 2) | t < f x} =
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) √(1 - t) \
            Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) √(t / lam) := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Metric.mem_ball, Metric.mem_closedBall,
          dist_zero_right, not_le, f]
        have hmax : t < max 0 (min (1 - ‖x‖ ^ 2) (lam * ‖x‖ ^ 2)) ↔
            t < 1 - ‖x‖ ^ 2 ∧ t < lam * ‖x‖ ^ 2 := by
          rw [lt_max_iff]
          constructor
          · rintro (h0 | hmin)
            · linarith
            · exact lt_min_iff.mp hmin
          · intro h
            exact Or.inr (lt_min_iff.mpr h)
        rw [hmax]
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨?_, ?_⟩
          · exact (Real.lt_sqrt (norm_nonneg x)).mpr (by linarith)
          · have h2' : t / lam < ‖x‖ ^ 2 := (div_lt_iff₀ hlam_pos).mpr (by linarith)
            exact (Real.sqrt_lt htlam.le (norm_nonneg x)).mpr h2'
        · rintro ⟨h1, h2⟩
          have h1' : ‖x‖ ^ 2 < 1 - t := (Real.lt_sqrt (norm_nonneg x)).mp h1
          have h2' : t / lam < ‖x‖ ^ 2 := (Real.sqrt_lt htlam.le (norm_nonneg x)).mp h2
          exact ⟨by linarith, by have := (div_lt_iff₀ hlam_pos).mp h2'; linarith⟩
      rw [hset]
      have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) √(t / lam) ⊆
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) √(1 - t) := by
        intro x hx
        rw [Metric.mem_ball, dist_zero_right]
        have hx' : ‖x‖ ≤ √(t / lam) := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
        exact lt_of_le_of_lt hx' (Real.sqrt_lt_sqrt htlam.le hrad_lt)
      rw [measure_sdiff hsub measurableSet_closedBall.nullMeasurableSet measure_closedBall_lt_top.ne]
      have hvol_ball : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) √(1 - t)) =
          ENNReal.ofReal ((1 - t) * Real.pi) := by
        have hEq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) √(1 - t)) =
            volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) √(1 - t)) := by
          rw [EuclideanSpace.volume_ball, EuclideanSpace.volume_closedBall]
        rw [hEq, volume_closedBall_two 0 (Real.sqrt_nonneg _), Real.sq_sqrt h1t.le]
      rw [hvol_ball, volume_closedBall_two 0 (Real.sqrt_nonneg _), Real.sq_sqrt htlam.le,
        ← ENNReal.ofReal_sub _ (mul_nonneg htlam.le Real.pi_pos.le)]
      congr 1
      field_simp [hlam_pos.ne']
      ring
    · push Not at hlt
      have hempty : {x : EuclideanSpace ℝ (Fin 2) | t < f x} = ∅ := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, f, lt_max_iff, not_or]
        refine ⟨by linarith, ?_⟩
        rw [lt_min_iff]
        rintro ⟨h1, h2⟩
        have hmul : lam ≤ t * (1 + lam) := (div_le_iff₀ (by linarith : 0 < 1 + lam)).mp hlt
        nlinarith
      rw [hempty, measure_empty]
  rw [setLIntegral_congr_fun measurableSet_Ioi hslice]
  -- Reduce the integral over `Ioi 0` to `Ioc 0 Tmax`.
  have hIoi_eq :
      ∫⁻ t in Set.Ioi (0 : ℝ),
        (if t < Tmax then ENNReal.ofReal ((1 - t * ((1 + lam) / lam)) * Real.pi) else 0) =
      ∫⁻ t in Set.Ioc (0 : ℝ) Tmax, ENNReal.ofReal ((1 - t * ((1 + lam) / lam)) * Real.pi) := by
    have hsplit : Set.Ioi (0 : ℝ) = Set.Ioo 0 Tmax ∪ Set.Ici Tmax :=
      (Set.Ioo_union_Ici_eq_Ioi hTmax_pos).symm
    have hdisj : Disjoint (Set.Ioo (0 : ℝ) Tmax) (Set.Ici Tmax) :=
      Set.disjoint_left.mpr (fun _ hx1 hx2 => not_lt.mpr (Set.mem_Ici.mp hx2) hx1.2)
    rw [hsplit, lintegral_union measurableSet_Ici hdisj]
    have hright : ∫⁻ t in Set.Ici Tmax,
        (if t < Tmax then ENNReal.ofReal ((1 - t * ((1 + lam) / lam)) * Real.pi) else 0) = 0 := by
      have h0 : ∀ t ∈ Set.Ici Tmax,
          (if t < Tmax then ENNReal.ofReal ((1 - t * ((1 + lam) / lam)) * Real.pi) else 0) = 0 :=
        fun t ht => if_neg (not_lt.mpr (Set.mem_Ici.mp ht))
      rw [setLIntegral_congr_fun measurableSet_Ici h0, lintegral_zero]
    have hleft : ∫⁻ t in Set.Ioo (0 : ℝ) Tmax,
        (if t < Tmax then ENNReal.ofReal ((1 - t * ((1 + lam) / lam)) * Real.pi) else 0) =
        ∫⁻ t in Set.Ioo (0 : ℝ) Tmax, ENNReal.ofReal ((1 - t * ((1 + lam) / lam)) * Real.pi) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => if_pos ht.2
    rw [hright, add_zero, hleft, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [hIoi_eq]
  -- Evaluate the 1D integral via FTC.
  let g : ℝ → ℝ := fun t => (1 - t * ((1 + lam) / lam)) * Real.pi
  have hg_cont : Continuous g := by fun_prop
  have hg_nn : ∀ t ∈ Set.Ioc (0 : ℝ) Tmax, 0 ≤ g t := by
    intro t ht
    have ht_le : t ≤ lam / (1 + lam) := ht.2
    have h1 : t * ((1 + lam) / lam) ≤ 1 := by
      have hmul : t * (1 + lam) ≤ lam := (le_div_iff₀ (by linarith : 0 < 1 + lam)).mp ht_le
      calc t * ((1 + lam) / lam) = (t * (1 + lam)) / lam := by ring
        _ ≤ lam / lam := by gcongr
        _ = 1 := div_self hlam_pos.ne'
    exact mul_nonneg (by linarith) Real.pi_pos.le
  have hg_int : IntegrableOn g (Set.Ioc 0 Tmax) volume :=
    hg_cont.integrableOn_Ioc
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall hg_nn))]
  rw [← intervalIntegral.integral_of_le hTmax_pos.le]
  let G : ℝ → ℝ := fun t => (t - t ^ 2 * ((1 + lam) / (2 * lam))) * Real.pi
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) Tmax, HasDerivAt G (g t) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => x - x ^ 2 * ((1 + lam) / (2 * lam)))
        (1 - (2 * t ^ (2 - 1)) * ((1 + lam) / (2 * lam))) t := by
      exact (hasDerivAt_id t).sub ((hasDerivAt_pow 2 t).mul_const _)
    have h2 := h1.mul_const Real.pi
    have hval : (1 - (2 * t ^ (2 - 1)) * ((1 + lam) / (2 * lam))) * Real.pi = g t := by
      dsimp only [g]
      field_simp [hlam_pos.ne']
      ring
    rwa [hval] at h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable _ _)]
  have hG_eval : G Tmax - G 0 = Real.pi / 2 * Tmax := by
    simp only [G, Tmax]
    have h1lam : (1 + lam) ≠ 0 := by linarith
    field_simp [hlam_pos.ne', h1lam]
    ring
  rw [hG_eval, volume_closedBall_four_one 0,
    ← ENNReal.ofReal_mul Real.pi_pos.le,
    ← ENNReal.ofReal_mul (div_nonneg hlam_pos.le (by linarith))]
  congr 1
  simp only [Tmax]
  ring

/-- **Exact Quaternion `B⁴` Spherical Cap Volume Theorem**: for any unit vectors `a, w ∈ S²` and
any threshold `c ∈ (-1, 1]`, the 4D volume of `{q ∈ B⁴ \ {0} | c ≤ ⟨a, quatRotMap q w⟩}` is
exactly `((1 - c) / 2) * volume B⁴`. -/
theorem volume_b4_cap_eq (a w : EuclideanSpace ℝ (Fin 3)) (ha : ‖a‖ = 1) (hw : ‖w‖ = 1)
    {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {q : EuclideanSpace ℝ (Fin 4) |
      q ∈ Metric.closedBall 0 1 ∧ q ≠ 0 ∧ c ≤ inner ℝ a (quatRotMap q w)} =
    ENNReal.ofReal ((1 - c) / 2) *
      volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) := by
  obtain ⟨pa, hpa_norm, hpa_rot⟩ := exists_unitQuat_rot_e3 a ha
  obtain ⟨pw, hpw_norm, hpw_rot⟩ := exists_unitQuat_rot_e3 w hw
  have hpa_ne : pa ≠ 0 := by intro h; rw [h, norm_zero] at hpa_norm; norm_num at hpa_norm
  have hpw_ne : pw ≠ 0 := by intro h; rw [h, norm_zero] at hpw_norm; norm_num at hpw_norm
  have hpac_norm : ‖qconj pa‖ = 1 := by rw [qconj_norm, hpa_norm]
  have hpac_ne : qconj pa ≠ 0 := by intro h; rw [h, norm_zero] at hpac_norm; norm_num at hpac_norm
  -- Compose left multiplication by `qconj pa` and right multiplication by `pw`.
  let Φ : EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (rightMulIsometry pw hpw_norm).trans (leftMulIsometry (qconj pa) hpac_norm)
  have hΦ_apply : ∀ q, Φ q = qmul (qconj pa) (qmul q pw) := fun _ => rfl
  have hΦ_norm : ∀ q, ‖Φ q‖ = ‖q‖ := Φ.norm_map
  -- Compare with the north-pole set `S₀`.
  let S₀ : Set (EuclideanSpace ℝ (Fin 4)) :=
    {q | q ∈ Metric.closedBall 0 1 ∧ q ≠ 0 ∧ c ≤ inner ℝ e3 (quatRotMap q e3)}
  have hpre : Φ ⁻¹' S₀ =
      {q : EuclideanSpace ℝ (Fin 4) |
        q ∈ Metric.closedBall 0 1 ∧ q ≠ 0 ∧ c ≤ inner ℝ a (quatRotMap q w)} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, S₀, Metric.mem_closedBall, dist_zero_right,
      hΦ_norm]
    have hne_iff : Φ q ≠ 0 ↔ q ≠ 0 := by
      simp only [ne_eq]
      rw [← norm_eq_zero (a := Φ q), ← norm_eq_zero (a := q), hΦ_norm]
    constructor
    · rintro ⟨hq1, hqne, hcin⟩
      have hqne' : q ≠ 0 := hne_iff.mp hqne
      have hqp_ne : qmul q pw ≠ 0 := by
        intro h; have := qmul_norm q pw; rw [h, norm_zero, hpw_norm, mul_one] at this
        exact hqne' (norm_eq_zero.mp this.symm)
      refine ⟨hq1, hqne', ?_⟩
      rw [← hpa_rot, ← hpw_rot, inner_quatRotMap_left_qconj hpa_ne,
        ← quatRotMap_mul hqne' hpw_ne e3, ← quatRotMap_mul hpac_ne hqp_ne e3]
      simpa [hΦ_apply] using hcin
    · rintro ⟨hq1, hqne, hcin⟩
      have hqp_ne : qmul q pw ≠ 0 := by
        intro h; have := qmul_norm q pw; rw [h, norm_zero, hpw_norm, mul_one] at this
        exact hqne (norm_eq_zero.mp this.symm)
      refine ⟨hq1, hne_iff.mpr hqne, ?_⟩
      rw [← hpa_rot, ← hpw_rot, inner_quatRotMap_left_qconj hpa_ne,
        ← quatRotMap_mul hqne hpw_ne e3, ← quatRotMap_mul hpac_ne hqp_ne e3] at hcin
      simpa [hΦ_apply] using hcin
  have hS₀_meas : MeasurableSet S₀ := by
    have hinner : Measurable (fun q : EuclideanSpace ℝ (Fin 4) => inner ℝ e3 (quatRotMap q e3)) :=
      (continuous_const.inner continuous_id).measurable.comp (measurable_quatRotMap_const e3)
    exact measurableSet_closedBall.inter
      ((measurableSet_singleton 0).compl.inter (measurableSet_le measurable_const hinner))
  rw [← hpre, Φ.measurePreserving.measure_preimage hS₀_meas.nullMeasurableSet]
  -- Relate `S₀` to the cone set `{q | ‖q‖ ≤ 1 ∧ q₁² + q₂² ≤ λ * (q₀² + q₃²)}`.
  let lam : ℝ := (1 - c) / (1 + c)
  have h1c_pos : 0 < 1 + c := by linarith
  have hlam_nn : 0 ≤ lam := div_nonneg (by linarith) h1c_pos.le
  let C : Set (EuclideanSpace ℝ (Fin 4)) :=
    {q | ‖q‖ ≤ 1 ∧ q 1 ^ 2 + q 2 ^ 2 ≤ lam * (q 0 ^ 2 + q 3 ^ 2)}
  have hS₀_eq_C_diff : S₀ = C \ {0} := by
    ext q
    simp only [S₀, C, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Metric.mem_closedBall,
      dist_zero_right]
    constructor
    · rintro ⟨hq1, hqne, hcin⟩
      have hq2_pos : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hqne)
      have h4 : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := norm_sq_eq_four q
      have hval : inner ℝ e3 (quatRotMap q e3) =
          (q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2) / ‖q‖ ^ 2 := by
        rw [inner_eq_three]
        simp only [e3, quatRotMap, mk3_0, mk3_1, mk3_2]
        ring
      rw [hval, le_div_iff₀ hq2_pos, h4] at hcin
      refine ⟨⟨hq1, ?_⟩, hqne⟩
      rw [show lam = (1 - c) / (1 + c) from rfl, div_mul_eq_mul_div, le_div_iff₀ h1c_pos]
      linarith
    · rintro ⟨⟨hq1, hcone⟩, hqne⟩
      have hq2_pos : 0 < ‖q‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hqne)
      have h4 : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := norm_sq_eq_four q
      refine ⟨hq1, hqne, ?_⟩
      have hval : inner ℝ e3 (quatRotMap q e3) =
          (q 0 ^ 2 - q 1 ^ 2 - q 2 ^ 2 + q 3 ^ 2) / ‖q‖ ^ 2 := by
        rw [inner_eq_three]
        simp only [e3, quatRotMap, mk3_0, mk3_1, mk3_2]
        ring
      rw [hval, le_div_iff₀ hq2_pos, h4]
      rw [show lam = (1 - c) / (1 + c) from rfl, div_mul_eq_mul_div, le_div_iff₀ h1c_pos] at hcone
      linarith
  have hzero_vol : volume ({0} : Set (EuclideanSpace ℝ (Fin 4))) = 0 := measure_singleton 0
  have hS₀_vol : volume S₀ = volume C := by
    rw [hS₀_eq_C_diff, measure_sdiff_null hzero_vol]
  rw [hS₀_vol, volume_b4_cone_eq hlam_nn]
  have hratio : lam / (1 + lam) = (1 - c) / 2 := by
    simp only [lam]
    field_simp [h1c_pos.ne']
    ring
  rw [hratio]

end TruthMines.Core.Geometry.QuaternionRotation
