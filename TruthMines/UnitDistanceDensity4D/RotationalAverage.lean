import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TruthMines.UnitDistanceDensity4D.BesselKernels
import TruthMines.UnitDistanceDensity4D.Defs

/-!
# Exact Unit-Quaternion Rotational Averaging on `ℝ⁴`

Identifying `ℝ⁴` (`Space4`) with the Hamilton quaternions `ℍ`, every nonzero quaternion
`q ∈ quatBall = B⁴ \ {0}` defines an orthogonal linear isometry of `ℝ⁴` via normalized left
quaternion multiplication:

  `quatLeftRotMap q v = ‖q‖⁻¹ • qmul q v`.

Using measure-preserving left and right unit-quaternion multiplications (`leftMulIsometry`,
`rightMulIsometry`), the measure-preserving coordinate split `split1x3 : ℝ⁴ ≃ᵐ ℝ × ℝ³`, and exact
4D spherical-cone slicing, this module proves that for all `ξ, v ∈ ℝ⁴`:

  `∫ q in quatBall, cos ⟨ξ, quatLeftRotMap q v⟩ = omega4 (‖ξ‖ * ‖v‖) * (volume quatBall).toReal`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity4D

noncomputable section

open MeasureTheory Set Filter Topology

/-- Construct a vector in `EuclideanSpace ℝ (Fin 3)` from its three coordinates. -/
def mk3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

/-- Construct a vector in `Space4` (`ℝ⁴`) from its four coordinates. -/
def mk4 (a b c d : ℝ) : Space4 :=
  WithLp.toLp 2 ![a, b, c, d]

@[simp] theorem mk3_0 (x y z : ℝ) : mk3 x y z 0 = x := rfl
@[simp] theorem mk3_1 (x y z : ℝ) : mk3 x y z 1 = y := rfl
@[simp] theorem mk3_2 (x y z : ℝ) : mk3 x y z 2 = z := rfl

@[simp] theorem mk4_0 (a b c d : ℝ) : mk4 a b c d 0 = a := rfl
@[simp] theorem mk4_1 (a b c d : ℝ) : mk4 a b c d 1 = b := rfl
@[simp] theorem mk4_2 (a b c d : ℝ) : mk4 a b c d 2 = c := rfl
@[simp] theorem mk4_3 (a b c d : ℝ) : mk4 a b c d 3 = d := rfl

theorem eq_of_coords4 {u v : Space4}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v := by
  ext k
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem norm_sq_eq_three (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

theorem norm_sq_eq_four (q : Space4) :
    ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
  simp [Real.norm_eq_abs, sq_abs]

theorem inner_eq_four (a b : Space4) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_four]
  simp [mul_comm]

/-! ### Quaternion Algebra and Linear Isometries on `ℝ⁴` -/

/-- Hamilton quaternion product on `ℝ⁴`. -/
def qmul (p q : Space4) : Space4 :=
  mk4
    (p 0 * q 0 - p 1 * q 1 - p 2 * q 2 - p 3 * q 3)
    (p 0 * q 1 + p 1 * q 0 + p 2 * q 3 - p 3 * q 2)
    (p 0 * q 2 - p 1 * q 3 + p 2 * q 0 + p 3 * q 1)
    (p 0 * q 3 + p 1 * q 2 - p 2 * q 1 + p 3 * q 0)

/-- Quaternion conjugation `(q₀, q₁, q₂, q₃) ↦ (q₀, -q₁, -q₂, -q₃)`. -/
def qconj (q : Space4) : Space4 :=
  mk4 (q 0) (-q 1) (-q 2) (-q 3)

theorem qmul_norm_sq (p q : Space4) : ‖qmul p q‖ ^ 2 = ‖p‖ ^ 2 * ‖q‖ ^ 2 := by
  rw [norm_sq_eq_four, norm_sq_eq_four, norm_sq_eq_four]
  simp only [qmul, mk4_0, mk4_1, mk4_2, mk4_3]
  ring

theorem qmul_norm (p q : Space4) : ‖qmul p q‖ = ‖p‖ * ‖q‖ := by
  have hsq := qmul_norm_sq p q
  have h1 : 0 ≤ ‖qmul p q‖ := norm_nonneg _
  have h2 : 0 ≤ ‖p‖ * ‖q‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

theorem qconj_norm_sq (q : Space4) : ‖qconj q‖ ^ 2 = ‖q‖ ^ 2 := by
  rw [norm_sq_eq_four, norm_sq_eq_four]
  simp only [qconj, mk4_0, mk4_1, mk4_2, mk4_3]
  ring

theorem qconj_norm (q : Space4) : ‖qconj q‖ = ‖q‖ := by
  have hsq := qconj_norm_sq q
  nlinarith [norm_nonneg (qconj q), norm_nonneg q]

theorem qmul_qconj_left_zero (a u : Space4) : (qmul (qconj a) u) 0 = inner ℝ a u := by
  rw [inner_eq_four]
  simp only [qmul, qconj, mk4_0, mk4_1, mk4_2, mk4_3]
  ring

theorem qmul_qconj_cancel_left {p : Space4} (hp : ‖p‖ = 1) (q : Space4) :
    qmul (qconj p) (qmul p q) = q := by
  have hsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 := by
    rw [← norm_sq_eq_four, hp]; norm_num
  refine eq_of_coords4 ?_ ?_ ?_ ?_ <;>
    simp only [qmul, qconj, mk4_0, mk4_1, mk4_2, mk4_3]
  · linear_combination q 0 * hsq
  · linear_combination q 1 * hsq
  · linear_combination q 2 * hsq
  · linear_combination q 3 * hsq

theorem qmul_qconj_cancel_right {p : Space4} (hp : ‖p‖ = 1) (q : Space4) :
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
def leftMulIsometry (p : Space4) (hp : ‖p‖ = 1) : Space4 ≃ₗᵢ[ℝ] Space4 where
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
def rightMulIsometry (p : Space4) (hp : ‖p‖ = 1) : Space4 ≃ₗᵢ[ℝ] Space4 where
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

/-- Coordinate negation `u ↦ -u` as a linear isometry equivalence of `ℝ⁴`. -/
def negIsometry4 : Space4 ≃ₗᵢ[ℝ] Space4 :=
  LinearIsometryEquiv.neg ℝ

@[simp] theorem negIsometry4_apply (u : Space4) : negIsometry4 u = -u := rfl

/-- Normalized left quaternion rotation `v ↦ (q / ‖q‖) * v` on `ℝ⁴` (returning `0` at `q = 0`). -/
def quatLeftRotMap (q v : Space4) : Space4 :=
  ‖q‖⁻¹ • qmul q v

@[simp]
theorem quatLeftRotMap_zero_right (q : Space4) : quatLeftRotMap q 0 = 0 := by
  unfold quatLeftRotMap
  have hz : qmul q 0 = 0 := by
    refine eq_of_coords4 ?_ ?_ ?_ ?_ <;> simp [qmul]
  rw [hz, smul_zero]

theorem quatLeftRotMap_add (q x y : Space4) :
    quatLeftRotMap q (x + y) = quatLeftRotMap q x + quatLeftRotMap q y := by
  unfold quatLeftRotMap
  have hadd : qmul q (x + y) = qmul q x + qmul q y := by
    refine eq_of_coords4 ?_ ?_ ?_ ?_ <;>
      simp only [qmul, mk4_0, mk4_1, mk4_2, mk4_3, PiLp.add_apply] <;> ring
  rw [hadd, smul_add]

theorem quatLeftRotMap_sub (q x y : Space4) :
    quatLeftRotMap q (x - y) = quatLeftRotMap q x - quatLeftRotMap q y := by
  unfold quatLeftRotMap
  have hsub : qmul q (x - y) = qmul q x - qmul q y := by
    refine eq_of_coords4 ?_ ?_ ?_ ?_ <;>
      simp only [qmul, mk4_0, mk4_1, mk4_2, mk4_3, PiLp.sub_apply] <;> ring
  rw [hsub, smul_sub]

theorem quatLeftRotMap_smul (q : Space4) (c : ℝ) (x : Space4) :
    quatLeftRotMap q (c • x) = c • quatLeftRotMap q x := by
  unfold quatLeftRotMap
  have hsmul : qmul q (c • x) = c • qmul q x := by
    refine eq_of_coords4 ?_ ?_ ?_ ?_ <;>
      simp only [qmul, mk4_0, mk4_1, mk4_2, mk4_3, PiLp.smul_apply, smul_eq_mul] <;> ring
  rw [hsmul, smul_comm]

theorem quatLeftRotMap_norm {q : Space4} (hq : q ≠ 0) (v : Space4) :
    ‖quatLeftRotMap q v‖ = ‖v‖ := by
  unfold quatLeftRotMap
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hq_pos), qmul_norm,
    inv_mul_cancel_left₀ hq_pos.ne']

theorem quatLeftRotMap_dist {q : Space4} (hq : q ≠ 0) (x y : Space4) :
    dist (quatLeftRotMap q x) (quatLeftRotMap q y) = dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← quatLeftRotMap_sub, quatLeftRotMap_norm hq]

theorem measurable_quatLeftRotMap_const (w : Space4) :
    Measurable (fun q : Space4 => quatLeftRotMap q w) := by
  have hpi : Measurable (fun q : Space4 => WithLp.ofLp (qmul q w)) := by
    rw [measurable_pi_iff]
    intro k
    have hc0 : Measurable (fun q : Space4 => q 0) := (PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable
    have hc1 : Measurable (fun q : Space4 => q 1) := (PiLp.continuous_apply 2 (fun _ => ℝ) 1).measurable
    have hc2 : Measurable (fun q : Space4 => q 2) := (PiLp.continuous_apply 2 (fun _ => ℝ) 2).measurable
    have hc3 : Measurable (fun q : Space4 => q 3) := (PiLp.continuous_apply 2 (fun _ => ℝ) 3).measurable
    fin_cases k
    · change Measurable (fun q : Space4 => q 0 * w 0 - q 1 * w 1 - q 2 * w 2 - q 3 * w 3); fun_prop
    · change Measurable (fun q : Space4 => q 0 * w 1 + q 1 * w 0 + q 2 * w 3 - q 3 * w 2); fun_prop
    · change Measurable (fun q : Space4 => q 0 * w 2 - q 1 * w 3 + q 2 * w 0 + q 3 * w 1); fun_prop
    · change Measurable (fun q : Space4 => q 0 * w 3 + q 1 * w 2 - q 2 * w 1 + q 3 * w 0); fun_prop
  have hqmul : Measurable (fun q : Space4 => qmul q w) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).measurable.comp hpi
  have hinv : Measurable (fun q : Space4 => ‖q‖⁻¹) := continuous_norm.measurable.inv
  exact hinv.smul hqmul

/-! ### 3D and 4D Ball Volumes and Measure-Preserving Split `ℝ⁴ ≃ᵐ ℝ × ℝ³` -/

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

theorem volume_ball_three (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball c r) = ENNReal.ofReal (4 / 3 * r ^ 3 * Real.pi) := by
  rw [EuclideanSpace.volume_ball]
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

theorem volume_sphere_three (c : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    volume (Metric.sphere c r) = 0 := by
  by_cases hr : 0 ≤ r
  · have hsub : Metric.sphere c r = Metric.closedBall c r \ Metric.ball c r := by
      ext y
      rw [Metric.mem_sphere, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, not_lt]
      exact ⟨fun h => ⟨h.le, h.ge⟩, fun ⟨h1, h2⟩ => le_antisymm h1 h2⟩
    rw [hsub, measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne, volume_closedBall_three c hr, volume_ball_three c hr, tsub_self]
  · push Not at hr
    have hempty : Metric.sphere c r = ∅ := Metric.sphere_eq_empty_of_neg hr
    rw [hempty, measure_empty]

theorem volume_closedBall_four_one (c : Space4) :
    volume (Metric.closedBall c 1) = ENNReal.ofReal (Real.pi ^ 2 / 2) := by
  rw [EuclideanSpace.volume_closedBall]
  have hpi : 0 ≤ Real.pi := Real.pi_pos.le
  have hgamma : Real.Gamma ((4 : ℝ) / 2 + 1) = 2 := by
    have : (4 : ℝ) / 2 + 1 = ((2 : ℕ) : ℝ) + 1 := by norm_num
    rw [this, Real.Gamma_nat_eq_factorial]
    norm_num
  simp only [Fintype.card_fin, Nat.cast_ofNat, hgamma, ENNReal.ofReal_one, one_pow, one_mul]
  have hpow : √Real.pi ^ 4 = Real.pi ^ 2 := by
    calc √Real.pi ^ 4 = (√Real.pi ^ 2) ^ 2 := by ring
      _ = Real.pi ^ 2 := by rw [Real.sq_sqrt hpi]
  rw [hpow]

/-- The punctured closed unit ball `B⁴ \ {0}` in `ℝ⁴`. -/
def quatBall : Set Space4 :=
  Metric.closedBall 0 1 \ {0}

theorem measurableSet_quatBall : MeasurableSet quatBall :=
  measurableSet_closedBall.diff (measurableSet_singleton 0)

theorem volume_quatBall_eq :
    volume quatBall = volume (Metric.closedBall (0 : Space4) 1) :=
  measure_sdiff_null (measure_singleton 0)

theorem volume_quatBall_lt_top : volume quatBall < ⊤ := by
  rw [volume_quatBall_eq]
  exact measure_closedBall_lt_top

theorem volume_quatBall_toReal :
    (volume quatBall).toReal = Real.pi ^ 2 / 2 := by
  rw [volume_quatBall_eq, volume_closedBall_four_one 0,
    ENNReal.toReal_ofReal (by positivity)]

theorem volume_quatBall_toReal_pos : 0 < (volume quatBall).toReal := by
  rw [volume_quatBall_toReal]
  positivity

/-- Measurable equivalence `ℝ⁴ ≃ᵐ ℝ × ℝ³` splitting `q ↦ (q₀, (q₁, q₂, q₃))`. -/
def split1x3 : Space4 ≃ᵐ (ℝ × EuclideanSpace ℝ (Fin 3)) where
  toFun q := (q 0, mk3 (q 1) (q 2) (q 3))
  invFun ty := mk4 ty.1 (ty.2 0) (ty.2 1) (ty.2 2)
  left_inv q := by ext k; fin_cases k <;> simp [mk3, mk4]
  right_inv ty := by
    rcases ty with ⟨t, y⟩
    ext k
    · rfl
    · fin_cases k <;> simp [mk3, mk4]
  measurable_toFun := by
    have hc0 : Continuous (fun q : Space4 => q 0) := PiLp.continuous_apply 2 (fun _ => ℝ) 0
    have hc1 : Continuous (fun q : Space4 => q 1) := PiLp.continuous_apply 2 (fun _ => ℝ) 1
    have hc2 : Continuous (fun q : Space4 => q 2) := PiLp.continuous_apply 2 (fun _ => ℝ) 2
    have hc3 : Continuous (fun q : Space4 => q 3) := PiLp.continuous_apply 2 (fun _ => ℝ) 3
    have h2 : Measurable (fun q : Space4 => mk3 (q 1) (q 2) (q 3)) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp ?_
      rw [measurable_pi_iff]
      intro k; fin_cases k
      · simpa using hc1.measurable
      · simpa using hc2.measurable
      · simpa using hc3.measurable
    exact hc0.measurable.prodMk h2
  measurable_invFun := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).measurable.comp ?_
    rw [measurable_pi_iff]
    have ht : Continuous (fun ty : ℝ × EuclideanSpace ℝ (Fin 3) => ty.1) := continuous_fst
    have hy0 : Continuous (fun ty : ℝ × EuclideanSpace ℝ (Fin 3) => ty.2 0) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 0).comp continuous_snd
    have hy1 : Continuous (fun ty : ℝ × EuclideanSpace ℝ (Fin 3) => ty.2 1) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 1).comp continuous_snd
    have hy2 : Continuous (fun ty : ℝ × EuclideanSpace ℝ (Fin 3) => ty.2 2) :=
      (PiLp.continuous_apply 2 (fun _ => ℝ) 2).comp continuous_snd
    intro k; fin_cases k
    · simpa using ht.measurable
    · simpa using hy0.measurable
    · simpa using hy1.measurable
    · simpa using hy2.measurable

@[simp] theorem split1x3_apply (q : Space4) :
    split1x3 q = (q 0, mk3 (q 1) (q 2) (q 3)) := rfl

theorem volume_preserving_split1x3 :
    MeasurePreserving split1x3 (volume : Measure Space4)
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin 3)))) := by
  let mp1 := PiLp.volume_preserving_ofLp (Fin 4)
  let mp2 := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  let mp3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
      (PiLp.volume_preserving_toLp (Fin 3))
  have hcomp := (mp3.comp mp2).comp mp1
  have hfun :
      ((Prod.map id (WithLp.toLp 2) ∘
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0) ∘
        WithLp.ofLp) =
      (split1x3 : Space4 → ℝ × EuclideanSpace ℝ (Fin 3)) := by
    funext q
    refine Prod.ext rfl ?_
    ext k; fin_cases k <;> rfl
  rw [← hfun]
  exact hcomp

/-! ### Exact 4D Cap Volume on `quatBall` -/

/-- Exact 4D volume of `{u ∈ quatBall | c ≤ u₀ / ‖u‖}`:
`(π / 2) * (arccos c - c * √(1 - c²))` for every `c ∈ (-1, 1]`. -/
def capVol4 (c : ℝ) : ℝ :=
  (Real.pi / 2) * (Real.arccos c - c * Real.sqrt (1 - c ^ 2))

theorem capVol4_nonneg {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) : 0 ≤ capVol4 c := by
  unfold capVol4
  have hθ0 : 0 ≤ Real.arccos c := Real.arccos_nonneg c
  have hθpi : Real.arccos c ≤ Real.pi := Real.arccos_le_pi c
  let θ : ℝ := Real.arccos c
  have hcos : Real.cos θ = c := Real.cos_arccos hc1 hc2
  have hsin : Real.sin θ = Real.sqrt (1 - c ^ 2) := Real.sin_arccos c
  rw [← hsin, ← hcos]
  -- `θ - sin θ cos θ = θ - sin(2θ) / 2 ≥ 0` since `2 * ∫₀^θ sin² u du = θ - sin θ cos θ ≥ 0`!
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) θ,
      HasDerivAt (fun t : ℝ => t - Real.sin t * Real.cos t) (2 * (Real.sin u) ^ 2) u := by
    intro u _
    have h1 := hasDerivAt_id' u
    have h2 := (Real.hasDerivAt_sin u).mul (Real.hasDerivAt_cos u)
    refine (h1.sub h2).congr_deriv ?_
    have hcs := Real.sin_sq_add_cos_sq u
    linarith
  have hc : Continuous (fun u : ℝ => 2 * (Real.sin u) ^ 2) := by fun_prop
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 θ)
  simp only [Real.sin_zero, zero_mul, sub_zero] at hint
  have hnn : 0 ≤ ∫ u in (0 : ℝ)..θ, 2 * (Real.sin u) ^ 2 :=
    intervalIntegral.integral_nonneg hθ0 (fun u _ => by positivity)
  rw [hint] at hnn
  rw [Real.arccos_cos hθ0 hθpi, mul_comm (Real.cos θ)]
  exact mul_nonneg (by positivity) hnn

/-- Positive-threshold 4D cap volume (`0 < c < 1`): direct 1D integral via `split1x3`. -/
private theorem volume_quatBall_cap_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    volume {u : Space4 | u ∈ quatBall ∧ c ≤ u 0 / ‖u‖} = ENNReal.ofReal (capVol4 c) := by
  have hc_le1 : c ≤ 1 := hc1.le
  have hc_ge_neg1 : -1 ≤ c := by linarith
  have h1c2_pos : 0 < 1 - c ^ 2 := by nlinarith
  let κ : ℝ := Real.sqrt (1 - c ^ 2) / c
  have hκ_pos : 0 < κ := div_pos (Real.sqrt_pos.mpr h1c2_pos) hc0
  have hκ_sq : κ ^ 2 = (1 - c ^ 2) / c ^ 2 := by
    dsimp only [κ]
    rw [div_pow, Real.sq_sqrt h1c2_pos.le]
  let R : ℝ → ℝ := fun t =>
    if t ∈ Set.Icc (0 : ℝ) 1 then min (Real.sqrt (1 - t ^ 2)) (κ * t) else -1
  let T : Set (ℝ × EuclideanSpace ℝ (Fin 3)) :=
    {ty | ty.1 ∈ Set.Icc (0 : ℝ) 1 ∧ ‖ty.2‖ ≤ min (Real.sqrt (1 - ty.1 ^ 2)) (κ * ty.1)}
  have hT_meas : MeasurableSet T := by
    have h1 : MeasurableSet {ty : ℝ × EuclideanSpace ℝ (Fin 3) | ty.1 ∈ Set.Icc (0 : ℝ) 1} :=
      measurableSet_Icc.preimage measurable_fst
    have h2 : Continuous (fun ty : ℝ × EuclideanSpace ℝ (Fin 3) => ‖ty.2‖) :=
      continuous_norm.comp continuous_snd
    have h3 : Continuous (fun ty : ℝ × EuclideanSpace ℝ (Fin 3) =>
        min (Real.sqrt (1 - ty.1 ^ 2)) (κ * ty.1)) := by fun_prop
    exact h1.inter (isClosed_le h2 h3).measurableSet
  -- Relate `{u ∈ quatBall | c ≤ u₀ / ‖u‖}` to `(split1x3 ⁻¹' T) \ {0}`.
  have hset_eq : {u : Space4 | u ∈ quatBall ∧ c ≤ u 0 / ‖u‖} = (split1x3 ⁻¹' T) \ {0} := by
    ext u
    simp only [quatBall, T, split1x3_apply, Metric.mem_closedBall,
      dist_zero_right, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_preimage,
      Set.mem_Icc]
    have hnorm4 : ‖u‖ ^ 2 = u 0 ^ 2 + ‖mk3 (u 1) (u 2) (u 3)‖ ^ 2 := by
      rw [norm_sq_eq_four, norm_sq_eq_three]
      simp only [mk3_0, mk3_1, mk3_2]
      ring
    set y : EuclideanSpace ℝ (Fin 3) := mk3 (u 1) (u 2) (u 3)
    constructor
    · rintro ⟨⟨hu1, hune⟩, hdiv⟩
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hune
      have hcu : c * ‖u‖ ≤ u 0 := (le_div_iff₀ hu_pos).mp hdiv
      have hu0_nn : 0 ≤ u 0 := le_trans (mul_nonneg hc0.le hu_pos.le) hcu
      have hu0_le1 : u 0 ≤ 1 := by
        have hsq1 : u 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖y‖, hu1, norm_nonneg u]
        nlinarith
      have hy_ball : ‖y‖ ^ 2 ≤ 1 - u 0 ^ 2 := by nlinarith [hu1, norm_nonneg u]
      have hy_cone : ‖y‖ ^ 2 ≤ κ ^ 2 * u 0 ^ 2 := by
        have hcsq : c ^ 2 * (u 0 ^ 2 + ‖y‖ ^ 2) ≤ u 0 ^ 2 := by
          rw [← hnorm4]
          have := mul_self_le_mul_self (mul_nonneg hc0.le hu_pos.le) hcu
          nlinarith
        rw [hκ_sq]
        have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc0
        rw [div_mul_eq_mul_div, le_div_iff₀ hc2_pos]
        linarith
      refine ⟨⟨⟨hu0_nn, hu0_le1⟩, le_min ?_ ?_⟩, hune⟩
      · have h1u0 : 0 ≤ 1 - u 0 ^ 2 := le_trans (sq_nonneg ‖y‖) hy_ball
        exact (Real.le_sqrt (norm_nonneg y) h1u0).mpr hy_ball
      · have hkt_nn : 0 ≤ κ * u 0 := mul_nonneg hκ_pos.le hu0_nn
        have hsq' : ‖y‖ ^ 2 ≤ (κ * u 0) ^ 2 := by simpa [mul_pow] using hy_cone
        exact (sq_le_sq₀ (norm_nonneg y) hkt_nn).mp hsq'
    · rintro ⟨⟨⟨hu0_nn, hu0_le1⟩, hy_min⟩, hune⟩
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hune
      have hy_b : ‖y‖ ≤ Real.sqrt (1 - u 0 ^ 2) := hy_min.trans (min_le_left _ _)
      have hy_c : ‖y‖ ≤ κ * u 0 := hy_min.trans (min_le_right _ _)
      have h1u0 : 0 ≤ 1 - u 0 ^ 2 := by
        have : u 0 ^ 2 ≤ 1 ^ 2 := (sq_le_sq₀ hu0_nn zero_le_one).mpr hu0_le1
        linarith
      have hy_b2 : ‖y‖ ^ 2 ≤ 1 - u 0 ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg y) hy_b
        rwa [← sq, ← sq, Real.sq_sqrt h1u0] at this
      have hy_c2 : ‖y‖ ^ 2 ≤ κ ^ 2 * u 0 ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg y) hy_c
        nlinarith
      have hu_le1 : ‖u‖ ≤ 1 := by
        have hu2 : ‖u‖ ^ 2 ≤ 1 := by linarith [hnorm4, hy_b2]
        nlinarith [norm_nonneg u]
      refine ⟨⟨hu_le1, hune⟩, (le_div_iff₀ hu_pos).mpr ?_⟩
      have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc0
      rw [hκ_sq, div_mul_eq_mul_div, le_div_iff₀ hc2_pos] at hy_c2
      have hcsq : (c * ‖u‖) ^ 2 ≤ u 0 ^ 2 := by
        calc (c * ‖u‖) ^ 2 = c ^ 2 * (u 0 ^ 2 + ‖y‖ ^ 2) := by rw [← hnorm4]; ring
          _ ≤ u 0 ^ 2 := by linarith
      exact (sq_le_sq₀ (mul_nonneg hc0.le hu_pos.le) hu0_nn).mp hcsq
  rw [hset_eq, measure_sdiff_null (measure_singleton 0),
    volume_preserving_split1x3.measure_preimage hT_meas.nullMeasurableSet,
    Measure.prod_apply hT_meas]
  -- Evaluate each `y`-fiber of `T` as a 3D closed ball.
  let g : ℝ → ℝ := fun t =>
    (Set.Icc (0 : ℝ) 1).indicator
      (fun u => 4 / 3 * (min (Real.sqrt (1 - u ^ 2)) (κ * u)) ^ 3 * Real.pi) t
  have hfiber : ∀ t : ℝ, volume (Prod.mk t ⁻¹' T) = ENNReal.ofReal (g t) := by
    intro t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · dsimp only [g]
      rw [Set.indicator_of_mem ht]
      let rt : ℝ := min (Real.sqrt (1 - t ^ 2)) (κ * t)
      have hrt_nn : 0 ≤ rt := le_min (Real.sqrt_nonneg _) (mul_nonneg hκ_pos.le ht.1)
      have hball : Prod.mk t ⁻¹' T = Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) rt := by
        ext y
        simp only [T, rt, Set.mem_preimage, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
        exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩
      rw [hball, volume_closedBall_three 0 hrt_nn]
    · dsimp only [g]
      rw [Set.indicator_of_notMem ht, ENNReal.ofReal_zero]
      have hempty : Prod.mk t ⁻¹' T = ∅ := by
        ext y
        simp only [T, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => ht h.1
      rw [hempty, measure_empty]
  simp_rw [hfiber]
  have hg_nn : ∀ t : ℝ, 0 ≤ g t := by
    intro t
    dsimp only [g]
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem ht]
      have hrt : 0 ≤ min (Real.sqrt (1 - t ^ 2)) (κ * t) :=
        le_min (Real.sqrt_nonneg _) (mul_nonneg hκ_pos.le ht.1)
      positivity
    · rw [Set.indicator_of_notMem ht]
  have hinner_cont : Continuous (fun u : ℝ =>
      4 / 3 * (min (Real.sqrt (1 - u ^ 2)) (κ * u)) ^ 3 * Real.pi) := by fun_prop
  have hg_int : Integrable g volume := by
    dsimp only [g]
    rw [integrable_indicator_iff measurableSet_Icc]
    exact hinner_cont.integrableOn_Icc
  rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall hg_nn)]
  congr 1
  -- Convert `∫ t, g t` to `∫ t in (0)..1` and split at `c`.
  dsimp only [g]
  rw [MeasureTheory.integral_indicator measurableSet_Icc,
    MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hinner_cont.intervalIntegrable 0 c) (hinner_cont.intervalIntegrable c 1)]
  -- Piece 1: `[0, c]`, where `κ * u ≤ √(1 - u²)`.
  have hpiece1 : (∫ u in (0 : ℝ)..c,
      4 / 3 * (min (Real.sqrt (1 - u ^ 2)) (κ * u)) ^ 3 * Real.pi) =
      (Real.pi / 3) * c * (Real.sqrt (1 - c ^ 2)) ^ 3 := by
    have hcongr1 : (∫ u in (0 : ℝ)..c,
        4 / 3 * (min (Real.sqrt (1 - u ^ 2)) (κ * u)) ^ 3 * Real.pi) =
        ∫ u in (0 : ℝ)..c, (4 / 3 * κ ^ 3 * Real.pi) * u ^ 3 := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hc0.le] at hu
      have hku_nn : 0 ≤ κ * u := mul_nonneg hκ_pos.le hu.1
      have h1u2 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2, hc1]
      have hle : κ * u ≤ Real.sqrt (1 - u ^ 2) := by
        refine (Real.le_sqrt hku_nn h1u2).mpr ?_
        rw [mul_pow, hκ_sq]
        have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc0
        rw [div_mul_eq_mul_div, div_le_iff₀ hc2_pos]
        have hu2_le : u ^ 2 ≤ c ^ 2 := by nlinarith [hu.1, hu.2]
        nlinarith
      rw [min_eq_right hle]
      ring
    rw [hcongr1]
    have hd1 : ∀ u ∈ Set.uIcc (0 : ℝ) c,
        HasDerivAt (fun t : ℝ => (4 / 3 * κ ^ 3 * Real.pi) * (t ^ 4 / 4))
          ((4 / 3 * κ ^ 3 * Real.pi) * u ^ 3) u := by
      intro u _
      have hp : HasDerivAt (fun t : ℝ => t ^ 4 / 4) (4 * u ^ (4 - 1) / 4) u :=
        ((hasDerivAt_pow 4 u).div_const 4)
      refine (hp.const_mul (4 / 3 * κ ^ 3 * Real.pi)).congr_deriv ?_
      ring
    have hc_p1 : Continuous (fun u : ℝ => (4 / 3 * κ ^ 3 * Real.pi) * u ^ 3) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 (hc_p1.intervalIntegrable _ _)]
    dsimp only [κ]
    field_simp [hc0.ne']
    ring
  -- Piece 2: `[c, 1]`, where `√(1 - u²) ≤ κ * u`, evaluated via `u = cos θ` (`θ ∈ [0, arccos c]`).
  have hpiece2 : (∫ u in c..(1 : ℝ),
      4 / 3 * (min (Real.sqrt (1 - u ^ 2)) (κ * u)) ^ 3 * Real.pi) =
      capVol4 c - (Real.pi / 3) * c * (Real.sqrt (1 - c ^ 2)) ^ 3 := by
    have hcongr2 : (∫ u in c..(1 : ℝ),
        4 / 3 * (min (Real.sqrt (1 - u ^ 2)) (κ * u)) ^ 3 * Real.pi) =
        ∫ u in c..(1 : ℝ), 4 / 3 * (Real.sqrt (1 - u ^ 2)) ^ 3 * Real.pi := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hc_le1] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hc0 hu.1
      have hku_nn : 0 ≤ κ * u := mul_nonneg hκ_pos.le hu_pos.le
      have h1u2 : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      have hle : Real.sqrt (1 - u ^ 2) ≤ κ * u := by
        refine (Real.sqrt_le_left hku_nn).mpr ?_
        rw [mul_pow, hκ_sq]
        have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc0
        rw [div_mul_eq_mul_div, le_div_iff₀ hc2_pos]
        have hc2_le : c ^ 2 ≤ u ^ 2 := by nlinarith [hc0, hu.1]
        nlinarith
      rw [min_eq_left hle]
    rw [hcongr2]
    let α : ℝ := Real.arccos c
    have hα0 : 0 ≤ α := Real.arccos_nonneg c
    have hαpi : α ≤ Real.pi := Real.arccos_le_pi c
    have hcosα : Real.cos α = c := Real.cos_arccos hc_ge_neg1 hc_le1
    have hsinα : Real.sin α = Real.sqrt (1 - c ^ 2) := Real.sin_arccos c
    have hsub := intervalIntegral.integral_comp_mul_deriv
      (a := α) (b := 0)
      (f := Real.cos) (f' := fun θ => -Real.sin θ)
      (g := fun u => 4 / 3 * (Real.sqrt (1 - u ^ 2)) ^ 3 * Real.pi)
      (fun θ _ => Real.hasDerivAt_cos θ)
      (Real.continuous_sin.neg.continuousOn)
      (by fun_prop)
    rw [hcosα, Real.cos_zero] at hsub
    rw [← hsub, intervalIntegral.integral_symm]
    simp only [Function.comp_apply]
    have htrig_int :
        -(∫ θ in (0 : ℝ)..α,
          (fun u => 4 / 3 * (Real.sqrt (1 - u ^ 2)) ^ 3 * Real.pi) (Real.cos θ) * (-Real.sin θ)) =
        ∫ θ in (0 : ℝ)..α, (4 / 3 * Real.pi) * (Real.sin θ) ^ 4 := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le hα0] at hθ
      have hsin_nn : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans hαpi)
      have h1cos : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
        have := Real.sin_sq_add_cos_sq θ; linarith
      dsimp only
      rw [h1cos, Real.sqrt_sq hsin_nn]
      ring
    rw [htrig_int]
    let A : ℝ → ℝ := fun θ =>
      (Real.pi / 2) * θ - (Real.pi / 2) * Real.sin θ * Real.cos θ -
        (Real.pi / 3) * (Real.sin θ) ^ 3 * Real.cos θ
    have hdA : ∀ θ ∈ Set.uIcc (0 : ℝ) α,
        HasDerivAt A ((4 / 3 * Real.pi) * (Real.sin θ) ^ 4) θ := by
      intro θ _
      have h1 : HasDerivAt (fun t : ℝ => (Real.pi / 2) * t) ((Real.pi / 2) * 1) θ :=
        (hasDerivAt_id' θ).const_mul (Real.pi / 2)
      have h2 : HasDerivAt (fun t : ℝ => (Real.pi / 2) * Real.sin t * Real.cos t)
          (((Real.pi / 2) * Real.cos θ) * Real.cos θ +
            ((Real.pi / 2) * Real.sin θ) * (-Real.sin θ)) θ :=
        ((Real.hasDerivAt_sin θ).const_mul (Real.pi / 2)).mul (Real.hasDerivAt_cos θ)
      have hsin3 : HasDerivAt (fun t : ℝ => (Real.pi / 3) * (Real.sin t) ^ 3)
          ((Real.pi / 3) * (3 * (Real.sin θ) ^ (3 - 1) * Real.cos θ)) θ :=
        (((hasDerivAt_pow 3 (Real.sin θ)).comp θ (Real.hasDerivAt_sin θ))).const_mul (Real.pi / 3)
      have h3 := hsin3.mul (Real.hasDerivAt_cos θ)
      refine ((h1.sub h2).sub h3).congr_deriv ?_
      have hcs := Real.sin_sq_add_cos_sq θ
      calc (Real.pi / 2) * 1 -
            (((Real.pi / 2) * Real.cos θ) * Real.cos θ +
              ((Real.pi / 2) * Real.sin θ) * (-Real.sin θ)) -
            (((Real.pi / 3) * (3 * (Real.sin θ) ^ (3 - 1) * Real.cos θ)) * Real.cos θ +
              ((Real.pi / 3) * (Real.sin θ) ^ 3) * (-Real.sin θ))
        _ = (Real.pi / 2) * (1 - ((Real.sin θ) ^ 2 + (Real.cos θ) ^ 2)) +
              Real.pi * (Real.sin θ) ^ 2 * (1 - ((Real.sin θ) ^ 2 + (Real.cos θ) ^ 2)) +
              (4 / 3 * Real.pi) * (Real.sin θ) ^ 4 := by ring
        _ = (4 / 3 * Real.pi) * (Real.sin θ) ^ 4 := by rw [hcs]; ring
    have hcA : Continuous (fun θ : ℝ => (4 / 3 * Real.pi) * (Real.sin θ) ^ 4) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hdA (hcA.intervalIntegrable _ _)]
    dsimp only [A, capVol4, α]
    rw [hcosα, hsinα, Real.sin_zero, Real.cos_zero]
    ring
  rw [hpiece1, hpiece2]
  ring

/-- The cone surface `{u ∈ quatBall | u₀ / ‖u‖ = c}` has 4D Lebesgue measure `0` for `c ≠ 0`. -/
private theorem volume_quatBall_cone_surface_zero {c : ℝ} (hc : c ≠ 0) :
    volume {u : Space4 | u ∈ quatBall ∧ u 0 / ‖u‖ = c} = 0 := by
  by_cases hc1 : 1 < |c|
  · have hempty : {u : Space4 | u ∈ quatBall ∧ u 0 / ‖u‖ = c} = ∅ := by
      ext u
      simp only [quatBall, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hu heq
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu.2
      have habs0 : |u 0| ≤ ‖u‖ := by
        have h4 := norm_sq_eq_four u
        nlinarith [sq_abs (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3),
          abs_nonneg (u 0), hu_pos.le]
      have : |c| ≤ 1 := by
        rw [← heq, abs_div, abs_of_pos hu_pos]
        exact (div_le_one hu_pos).mpr habs0
      linarith
    rw [hempty, measure_empty]
  · push Not at hc1
    let κ : ℝ := Real.sqrt (1 - c ^ 2) / |c|
    have hκ_sq : κ ^ 2 = (1 - c ^ 2) / c ^ 2 := by
      dsimp only [κ]
      have h1c2 : 0 ≤ 1 - c ^ 2 := by
        have : |c| ^ 2 ≤ 1 ^ 2 := (sq_le_sq₀ (abs_nonneg c) zero_le_one).mpr hc1
        rw [sq_abs] at this; linarith
      rw [div_pow, Real.sq_sqrt h1c2, sq_abs]
    let S : Set (ℝ × EuclideanSpace ℝ (Fin 3)) :=
      {ty | ‖ty.2‖ = κ * |ty.1|}
    have hS_meas : MeasurableSet S := by
      have h1 : Continuous (fun ty : ℝ × EuclideanSpace ℝ (Fin 3) => ‖ty.2‖) :=
        continuous_norm.comp continuous_snd
      have h2 : Continuous (fun ty : ℝ × EuclideanSpace ℝ (Fin 3) => κ * |ty.1|) := by fun_prop
      exact isClosed_eq h1 h2 |>.measurableSet
    have hsub : {u : Space4 | u ∈ quatBall ∧ u 0 / ‖u‖ = c} ⊆ split1x3 ⁻¹' S := by
      rintro u ⟨⟨_, hune⟩, heq⟩
      have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hune
      have hu0 : u 0 = c * ‖u‖ := (div_eq_iff hu_pos.ne').mp heq
      have h4 : ‖u‖ ^ 2 = u 0 ^ 2 + ‖mk3 (u 1) (u 2) (u 3)‖ ^ 2 := by
        rw [norm_sq_eq_four, norm_sq_eq_three]; simp [mk3]; ring
      change ‖mk3 (u 1) (u 2) (u 3)‖ = κ * |u 0|
      have hκ_nn : 0 ≤ κ := div_nonneg (Real.sqrt_nonneg _) (abs_pos.mpr hc).le
      have hrhs_nn : 0 ≤ κ * |u 0| := mul_nonneg hκ_nn (abs_nonneg _)
      have hsq_eq : ‖mk3 (u 1) (u 2) (u 3)‖ ^ 2 = (κ * |u 0|) ^ 2 := by
        have hy2 : ‖mk3 (u 1) (u 2) (u 3)‖ ^ 2 = ‖u‖ ^ 2 - (c * ‖u‖) ^ 2 := by
          rw [← hu0]; linarith
        rw [hy2, mul_pow κ, sq_abs, hκ_sq, hu0]
        have hc2_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
        field_simp [hc2_ne]
      exact (sq_eq_sq₀ (norm_nonneg _) hrhs_nn).mp hsq_eq
    refine measure_mono_null hsub ?_
    rw [volume_preserving_split1x3.measure_preimage hS_meas.nullMeasurableSet,
      Measure.prod_apply hS_meas]
    have hfiber0 : ∀ t : ℝ, volume (Prod.mk t ⁻¹' S) = 0 := by
      intro t
      have hsph : Prod.mk t ⁻¹' S = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) (κ * |t|) := by
        ext y
        rw [Set.mem_preimage, Metric.mem_sphere, dist_zero_right]
        rfl
      rw [hsph, volume_sphere_three]
    simp [hfiber0]

/-- **Full 4D North-Pole Cap Volume Theorem**:
For every `c ∈ (-1, 1]`, `volume {u ∈ quatBall | c ≤ u₀ / ‖u‖} = ENNReal.ofReal (capVol4 c)`. -/
theorem volume_quatBall_cap_eq {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {u : Space4 | u ∈ quatBall ∧ c ≤ u 0 / ‖u‖} = ENNReal.ofReal (capVol4 c) := by
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · -- Negative threshold `-1 < c < 0`: use `u ↦ -u` symmetry and `volume_quatBall_cap_pos` at `-c`.
    have hmc_pos : 0 < -c := by linarith
    have hmc_lt1 : -c < 1 := by linarith
    let A_ge : Set Space4 := {u | u ∈ quatBall ∧ c ≤ u 0 / ‖u‖}
    let A_lt : Set Space4 := {u | u ∈ quatBall ∧ u 0 / ‖u‖ < c}
    let B_gt : Set Space4 := {u | u ∈ quatBall ∧ -c < u 0 / ‖u‖}
    let B_ge : Set Space4 := {u | u ∈ quatBall ∧ -c ≤ u 0 / ‖u‖}
    let B_eq : Set Space4 := {u | u ∈ quatBall ∧ u 0 / ‖u‖ = -c}
    have hmeas_div : Measurable (fun u : Space4 => u 0 / ‖u‖) :=
      ((PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable).div continuous_norm.measurable
    have hA_ge_meas : MeasurableSet A_ge :=
      measurableSet_quatBall.inter (measurableSet_le measurable_const hmeas_div)
    have hA_lt_meas : MeasurableSet A_lt :=
      measurableSet_quatBall.inter (measurableSet_lt hmeas_div measurable_const)
    have hB_gt_meas : MeasurableSet B_gt :=
      measurableSet_quatBall.inter (measurableSet_lt measurable_const hmeas_div)
    have hunion_A : quatBall = A_ge ∪ A_lt := by
      ext u
      simp only [A_ge, A_lt, Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun hu => (le_or_gt c (u 0 / ‖u‖)).imp (fun h => ⟨hu, h⟩) (fun h => ⟨hu, h⟩),
        fun h => h.elim And.left And.left⟩
    have hdisj_A : Disjoint A_ge A_lt := by
      rw [Set.disjoint_left]
      rintro u ⟨_, h1⟩ ⟨_, h2⟩
      linarith
    -- `negIsometry4` maps `A_lt` onto `B_gt`.
    have hpre_neg : negIsometry4 ⁻¹' B_gt = A_lt := by
      ext u
      simp only [negIsometry4_apply, B_gt, A_lt, quatBall,
        Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
        Metric.mem_closedBall, dist_zero_right, norm_neg, neg_eq_zero, PiLp.neg_apply]
      constructor <;> rintro ⟨hu, hlt⟩ <;> refine ⟨hu, ?_⟩
      · rw [neg_div] at hlt; linarith
      · rw [neg_div]; linarith
    have hvol_Alt_Bgt : volume A_lt = volume B_gt := by
      rw [← hpre_neg, negIsometry4.measurePreserving.measure_preimage hB_gt_meas.nullMeasurableSet]
    have hB_ge_eq : B_ge = B_gt ∪ B_eq := by
      ext u
      simp only [B_ge, B_gt, B_eq, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hu, hle⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl ⟨hu, hlt⟩
        · exact Or.inr ⟨hu, heq.symm⟩
      · rintro (⟨hu, hlt⟩ | ⟨hu, heq⟩)
        · exact ⟨hu, hlt.le⟩
        · exact ⟨hu, heq.ge⟩
    have hBeq_zero : volume B_eq = 0 := volume_quatBall_cone_surface_zero hmc_pos.ne'
    have hvol_Bgt : volume B_gt = ENNReal.ofReal (capVol4 (-c)) := by
      have h1 : volume B_ge = volume B_gt := by
        rw [hB_ge_eq]
        exact le_antisymm
          ((measure_union_le B_gt B_eq).trans (by rw [hBeq_zero, add_zero]))
          (measure_mono Set.subset_union_left)
      rw [← h1]
      exact volume_quatBall_cap_pos hmc_pos hmc_lt1
    have hsum_vol : volume quatBall = volume A_ge + ENNReal.ofReal (capVol4 (-c)) := by
      calc volume quatBall = volume (A_ge ∪ A_lt) := by rw [← hunion_A]
        _ = volume A_ge + volume A_lt := measure_union hdisj_A hA_lt_meas
        _ = volume A_ge + volume B_gt := by rw [hvol_Alt_Bgt]
        _ = volume A_ge + ENNReal.ofReal (capVol4 (-c)) := by rw [hvol_Bgt]
    have hcap_sum : capVol4 c + capVol4 (-c) = Real.pi ^ 2 / 2 := by
      unfold capVol4
      rw [Real.arccos_neg, neg_sq]
      ring
    have hAge_eq : volume A_ge = ENNReal.ofReal (capVol4 c) := by
      have hfin : ENNReal.ofReal (capVol4 (-c)) ≠ ⊤ := ENNReal.ofReal_ne_top
      have hqvol : volume quatBall = ENNReal.ofReal (capVol4 c) + ENNReal.ofReal (capVol4 (-c)) := by
        rw [volume_quatBall_eq, volume_closedBall_four_one 0, ← hcap_sum,
          ENNReal.ofReal_add (capVol4_nonneg hc1.le hc2) (capVol4_nonneg (by linarith) hmc_lt1.le)]
      rw [hqvol] at hsum_vol
      exact (ENNReal.add_left_inj hfin).mp hsum_vol.symm
    exact hAge_eq
  · -- Threshold `c = 0`: half of `quatBall` via `u ↦ -u`.
    let A_pos : Set Space4 := {u | u ∈ quatBall ∧ 0 < u 0 / ‖u‖}
    let A_neg : Set Space4 := {u | u ∈ quatBall ∧ u 0 / ‖u‖ < 0}
    let A_zero : Set Space4 := {u | u ∈ quatBall ∧ u 0 = 0}
    let A_ge : Set Space4 := {u | u ∈ quatBall ∧ (0 : ℝ) ≤ u 0 / ‖u‖}
    have hmeas_div : Measurable (fun u : Space4 => u 0 / ‖u‖) :=
      ((PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable).div continuous_norm.measurable
    have hA_pos_meas : MeasurableSet A_pos :=
      measurableSet_quatBall.inter (measurableSet_lt measurable_const hmeas_div)
    have hA_neg_meas : MeasurableSet A_neg :=
      measurableSet_quatBall.inter (measurableSet_lt hmeas_div measurable_const)
    -- `A_zero` has 4D measure `0` under `split1x3` (`{0} ×ˢ univ`).
    have hA_zero_vol : volume A_zero = 0 := by
      let Z : Set (ℝ × EuclideanSpace ℝ (Fin 3)) := {0} ×ˢ Set.univ
      have hZ_meas : MeasurableSet Z := (measurableSet_singleton 0).prod MeasurableSet.univ
      have hsub : A_zero ⊆ split1x3 ⁻¹' Z := by
        rintro u ⟨_, hu0⟩
        exact ⟨hu0, trivial⟩
      refine measure_mono_null hsub ?_
      rw [volume_preserving_split1x3.measure_preimage hZ_meas.nullMeasurableSet,
        Measure.prod_prod, measure_singleton, zero_mul]
    have hA_ge_vol : volume A_ge = volume A_pos := by
      have hun : A_ge = A_pos ∪ A_zero := by
        ext u
        simp only [A_ge, A_pos, A_zero, quatBall, Set.mem_union, Set.mem_ofPred_eq,
          Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨hu1, hune⟩, hle⟩
          have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hune
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Or.inl ⟨⟨hu1, hune⟩, hlt⟩
          · have hu0 : u 0 = 0 := by
              have := (div_eq_iff hu_pos.ne').mp heq.symm
              linarith
            exact Or.inr ⟨⟨hu1, hune⟩, hu0⟩
        · rintro (⟨hu, hlt⟩ | ⟨hu, hu0⟩)
          · exact ⟨hu, hlt.le⟩
          · rw [hu0, zero_div]; exact ⟨hu, le_rfl⟩
      rw [hun]
      exact le_antisymm
        ((measure_union_le A_pos A_zero).trans (by rw [hA_zero_vol, add_zero]))
        (measure_mono Set.subset_union_left)
    have hpre_neg : negIsometry4 ⁻¹' A_pos = A_neg := by
      ext u
      simp only [negIsometry4_apply, A_pos, A_neg, quatBall,
        Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
        Metric.mem_closedBall, dist_zero_right, norm_neg, neg_eq_zero, PiLp.neg_apply]
      constructor <;> rintro ⟨hu, hlt⟩ <;> refine ⟨hu, ?_⟩
      · rw [neg_div] at hlt; linarith
      · rw [neg_div]; linarith
    have hvol_eq : volume A_neg = volume A_pos := by
      rw [← hpre_neg, negIsometry4.measurePreserving.measure_preimage hA_pos_meas.nullMeasurableSet]
    have hdisj : Disjoint A_ge A_neg := by
      rw [Set.disjoint_left]
      rintro u ⟨_, h1⟩ ⟨_, h2⟩; linarith
    have hunion : quatBall = A_ge ∪ A_neg := by
      ext u
      simp only [A_ge, A_neg, Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun hu => (le_or_gt 0 (u 0 / ‖u‖)).imp (fun h => ⟨hu, h⟩) (fun h => ⟨hu, h⟩),
        fun h => h.elim And.left And.left⟩
    have h2vol : volume quatBall = 2 * volume A_ge := by
      calc volume quatBall = volume (A_ge ∪ A_neg) := by rw [← hunion]
        _ = volume A_ge + volume A_neg := measure_union hdisj hA_neg_meas
        _ = volume A_ge + volume A_ge := by rw [hvol_eq, ← hA_ge_vol]
        _ = 2 * volume A_ge := (two_mul _).symm
    have hcap0 : capVol4 0 = Real.pi ^ 2 / 4 := by
      unfold capVol4
      rw [Real.arccos_zero]
      ring
    rw [hcap0]
    have hq4 : volume quatBall = 2 * ENNReal.ofReal (Real.pi ^ 2 / 4) := by
      rw [volume_quatBall_eq, volume_closedBall_four_one 0]
      have hsum : Real.pi ^ 2 / 2 = Real.pi ^ 2 / 4 + Real.pi ^ 2 / 4 := by ring
      rw [hsum, ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
    rw [hq4] at h2vol
    exact (ENNReal.mul_right_inj (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)).mp
      (by simpa [mul_comm] using h2vol.symm)
  · -- Positive threshold `0 < c ≤ 1`.
    rcases eq_or_lt_of_le hc2 with rfl | hc_lt1
    · -- `c = 1`: `u₀ / ‖u‖ ≥ 1` implies `u₁ = u₂ = u₃ = 0`, measure `0`, and `capVol4 1 = 0`.
      have hcap1 : capVol4 1 = 0 := by
        unfold capVol4
        rw [Real.arccos_one]
        norm_num
      rw [hcap1, ENNReal.ofReal_zero]
      let Z3 : Set (ℝ × EuclideanSpace ℝ (Fin 3)) := Set.univ ×ˢ {0}
      have hZ3_meas : MeasurableSet Z3 := MeasurableSet.univ.prod (measurableSet_singleton 0)
      have hsub : {u : Space4 | u ∈ quatBall ∧ 1 ≤ u 0 / ‖u‖} ⊆ split1x3 ⁻¹' Z3 := by
        rintro u ⟨⟨_, hune⟩, h1⟩
        have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hune
        have hu0 : ‖u‖ ≤ u 0 := by simpa using (le_div_iff₀ hu_pos).mp h1
        have h4 : ‖u‖ ^ 2 = u 0 ^ 2 + ‖mk3 (u 1) (u 2) (u 3)‖ ^ 2 := by
          rw [norm_sq_eq_four, norm_sq_eq_three]; simp [mk3]; ring
        have hy0 : ‖mk3 (u 1) (u 2) (u 3)‖ = 0 := by
          have hy2 : ‖mk3 (u 1) (u 2) (u 3)‖ ^ 2 ≤ 0 := by nlinarith [hu_pos]
          nlinarith [norm_nonneg (mk3 (u 1) (u 2) (u 3)), sq_nonneg ‖mk3 (u 1) (u 2) (u 3)‖]
        exact ⟨trivial, norm_eq_zero.mp hy0⟩
      refine measure_mono_null hsub ?_
      rw [volume_preserving_split1x3.measure_preimage hZ3_meas.nullMeasurableSet,
        Measure.prod_prod, measure_singleton, mul_zero]
    · exact volume_quatBall_cap_pos hc_pos hc_lt1

/-- **General 4D Unit-Quaternion Cap Volume Theorem**:
For any unit vectors `a, w ∈ ℝ⁴` (`‖a‖ = 1`, `‖w‖ = 1`) and any `c ∈ (-1, 1]`,
`volume {q ∈ quatBall | c ≤ ⟨a, quatLeftRotMap q w⟩} = ENNReal.ofReal (capVol4 c)`. -/
theorem volume_quatBall_rot_cap_eq (a w : Space4) (ha : ‖a‖ = 1) (hw : ‖w‖ = 1)
    {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {q : Space4 | q ∈ quatBall ∧ c ≤ inner ℝ a (quatLeftRotMap q w)} =
      ENNReal.ofReal (capVol4 c) := by
  have hac_norm : ‖qconj a‖ = 1 := by rw [qconj_norm, ha]
  let Φ : Space4 ≃ₗᵢ[ℝ] Space4 :=
    (rightMulIsometry w hw).trans (leftMulIsometry (qconj a) hac_norm)
  have hΦ_norm : ∀ q : Space4, ‖Φ q‖ = ‖q‖ := Φ.norm_map
  let S₀ : Set Space4 := {u | u ∈ quatBall ∧ c ≤ u 0 / ‖u‖}
  have hS₀_meas : MeasurableSet S₀ := by
    have hdiv : Measurable (fun u : Space4 => u 0 / ‖u‖) :=
      ((PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable).div continuous_norm.measurable
    exact measurableSet_quatBall.inter (measurableSet_le measurable_const hdiv)
  have hpre : Φ ⁻¹' S₀ = {q : Space4 | q ∈ quatBall ∧ c ≤ inner ℝ a (quatLeftRotMap q w)} := by
    ext q
    simp only [S₀, quatBall, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_sdiff,
      Set.mem_singleton_iff, Metric.mem_closedBall, dist_zero_right, hΦ_norm]
    have hne_iff : ¬Φ q = 0 ↔ ¬q = 0 := by
      rw [← norm_eq_zero (a := Φ q), ← norm_eq_zero (a := q), hΦ_norm]
    have h0_eq : (Φ q) 0 = inner ℝ a (qmul q w) :=
      qmul_qconj_left_zero a (qmul q w)
    have hinner_rot : inner ℝ a (quatLeftRotMap q w) = (Φ q) 0 / ‖q‖ := by
      rw [h0_eq]
      unfold quatLeftRotMap
      rw [real_inner_smul_right, div_eq_inv_mul]
    rw [hne_iff, hinner_rot]
  rw [← hpre, Φ.measurePreserving.measure_preimage hS₀_meas.nullMeasurableSet]
  exact volume_quatBall_cap_eq hc1 hc2

/-! ### Main 4D Rotational Average Theorem -/

/-- **Exact 4D Unit-Quaternion Rotational Average of Spatial Fourier Phases**:
For all `ξ, v ∈ ℝ⁴`, integrating `cos ⟨ξ, quatLeftRotMap q v⟩` over `q ∈ quatBall = B⁴ \ {0}`
yields `omega4 (‖ξ‖ * ‖v‖) * (volume quatBall).toReal`. -/
theorem setIntegral_cos_inner_quatLeftRotMap (ξ v : Space4) :
    (∫ q in quatBall, Real.cos (inner ℝ ξ (quatLeftRotMap q v))) =
      omega4 (‖ξ‖ * ‖v‖) * (volume quatBall).toReal := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [omega4_zero, Measure.real]
  by_cases hv : v = 0
  · subst hv
    simp [omega4_zero, Measure.real]
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x : ℝ := ‖ξ‖ * ‖v‖
  have hx_pos : 0 < x := mul_pos hξ_pos hv_pos
  let a : Space4 := ‖ξ‖⁻¹ • ξ
  let w : Space4 := ‖v‖⁻¹ • v
  have ha_norm : ‖a‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξ_pos), inv_mul_cancel₀ hξ_pos.ne']
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
  let Y : Space4 → ℝ := fun q => inner ℝ a (quatLeftRotMap q w)
  have hY_meas : Measurable Y :=
    (continuous_const.inner continuous_id).measurable.comp (measurable_quatLeftRotMap_const w)
  have hinner_eq : ∀ q ∈ quatBall, inner ℝ ξ (quatLeftRotMap q v) = x * Y q := by
    intro q _
    have hξ_eq : ξ = ‖ξ‖ • a := by
      dsimp only [a]; rw [smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
    have hv_eq : v = ‖v‖ • w := by
      dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
    have hmap_smul : quatLeftRotMap q v = ‖v‖ • quatLeftRotMap q w := by
      conv_lhs => rw [hv_eq]
      exact quatLeftRotMap_smul q ‖v‖ w
    rw [hmap_smul]
    conv_lhs => rw [hξ_eq]
    rw [real_inner_smul_left, real_inner_smul_right]
    dsimp only [x, Y]
    ring
  have hY_bounds : ∀ q ∈ quatBall, -1 ≤ Y q ∧ Y q ≤ 1 := by
    intro q hq
    have habs : |Y q| ≤ 1 := by
      calc |inner ℝ a (quatLeftRotMap q w)|
        _ ≤ ‖a‖ * ‖quatLeftRotMap q w‖ := abs_real_inner_le_norm a (quatLeftRotMap q w)
        _ = 1 * 1 := by rw [ha_norm, quatLeftRotMap_norm hq.2, hw_norm]
        _ = 1 := one_mul 1
    exact abs_le.mp habs
  -- Fubini integrand `F (q, c) = 1_{c ≤ Y q} * (-x * sin (x * c))` on `quatBall ×ˢ Ioc (-1) 1`.
  let I : Set ℝ := Set.Ioc (-1 : ℝ) 1
  let S_le : Set (Space4 × ℝ) := {p | p.2 ≤ Y p.1}
  have hS_le_meas : MeasurableSet S_le :=
    measurableSet_le measurable_snd (hY_meas.comp measurable_fst)
  let F : Space4 × ℝ → ℝ :=
    S_le.indicator (fun p => -x * Real.sin (x * p.2))
  have hF_meas : Measurable F := by
    refine Measurable.indicator ?_ hS_le_meas
    exact measurable_const.mul (Real.continuous_sin.measurable.comp (measurable_const.mul measurable_snd))
  have hprod_lt_top : (volume.prod volume) (quatBall ×ˢ I) < ⊤ := by
    rw [Measure.prod_prod]
    exact ENNReal.mul_lt_top volume_quatBall_lt_top measure_Ioc_lt_top
  have hF_int : IntegrableOn F (quatBall ×ˢ I) (volume.prod volume) := by
    refine Measure.integrableOn_of_bounded hprod_lt_top.ne hF_meas.aestronglyMeasurable
      (M := x) (Filter.Eventually.of_forall fun p => ?_)
    dsimp only [F]
    by_cases hp : p ∈ S_le
    · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hx_pos]
      exact mul_le_of_le_one_right hx_pos.le (Real.abs_sin_le_one _)
    · rw [Set.indicator_of_notMem hp, norm_zero]
      exact hx_pos.le
  -- 1. Evaluate `∫ q in quatBall, ∫ c in I, F (q, c)`.
  have hfiber_q : ∀ q ∈ quatBall,
      (∫ c in I, F (q, c)) = Real.cos (x * Y q) - Real.cos x := by
    intro q hq
    obtain ⟨hY1, hY2⟩ := hY_bounds q hq
    have hF_q : (fun c : ℝ => F (q, c)) =
        (Set.Iic (Y q)).indicator (fun c => -x * Real.sin (x * c)) := by
      ext c
      simp [F, S_le, Set.indicator_apply]
    rw [hF_q, MeasureTheory.setIntegral_indicator measurableSet_Iic]
    have hinter : I ∩ Set.Iic (Y q) = Set.Ioc (-1) (Y q) := by
      ext c
      simp only [I, mem_inter_iff, mem_Ioc, mem_Iic]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3.trans hY2⟩, h3⟩⟩
    rw [hinter, ← intervalIntegral.integral_of_le hY1]
    have hderiv : ∀ c ∈ Set.uIcc (-1 : ℝ) (Y q),
        HasDerivAt (fun u : ℝ => Real.cos (x * u)) (-x * Real.sin (x * c)) c := by
      intro c _
      have h1 : HasDerivAt (fun u : ℝ => x * u) x c := by
        simpa using (hasDerivAt_id' c).const_mul x
      refine (Real.hasDerivAt_cos (x * c) |>.comp c h1).congr_deriv ?_
      ring
    have hcont : Continuous (fun c : ℝ => -x * Real.sin (x * c)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hcos_neg : Real.cos (x * (-1)) = Real.cos x := by
      rw [mul_neg_one, Real.cos_neg]
    rw [hcos_neg]
  have hLHS :
      (∫ p in quatBall ×ˢ I, F p ∂(volume.prod volume)) =
        (∫ q in quatBall, Real.cos (inner ℝ ξ (quatLeftRotMap q v))) -
          Real.cos x * (volume quatBall).toReal := by
    rw [MeasureTheory.setIntegral_prod F hF_int,
      MeasureTheory.setIntegral_congr_fun measurableSet_quatBall hfiber_q]
    have hcos_int : IntegrableOn (fun q => Real.cos (x * Y q)) quatBall volume := by
      have hm : Measurable (fun q => Real.cos (x * Y q)) :=
        Real.continuous_cos.measurable.comp (measurable_const.mul hY_meas)
      refine Measure.integrableOn_of_bounded volume_quatBall_lt_top.ne hm.aestronglyMeasurable
        (M := 1) (Filter.Eventually.of_forall fun q => ?_)
      rw [Real.norm_eq_abs]
      exact Real.abs_cos_le_one _
    have hconst_int : IntegrableOn (fun _ : Space4 => Real.cos x) quatBall volume :=
      integrableOn_const volume_quatBall_lt_top.ne
    rw [MeasureTheory.integral_sub hcos_int hconst_int, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_comm (volume.real quatBall), Measure.real]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_quatBall fun q hq => ?_
    rw [hinner_eq q hq]
  -- 2. Evaluate `∫ c in I, ∫ q in quatBall, F (q, c)` via `volume_quatBall_rot_cap_eq`.
  have hF_swap_int :
      IntegrableOn (fun pc : ℝ × Space4 => F pc.swap) (I ×ˢ quatBall)
        (volume.prod volume) := by
    have hswap_lt_top : (volume.prod volume) (I ×ˢ quatBall) < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top volume_quatBall_lt_top
    have hswap_meas : Measurable (fun pc : ℝ × Space4 => F pc.swap) :=
      hF_meas.comp measurable_swap
    refine Measure.integrableOn_of_bounded hswap_lt_top.ne hswap_meas.aestronglyMeasurable
      (M := x) (Filter.Eventually.of_forall fun pc => ?_)
    dsimp only [F]
    by_cases hp : pc.swap ∈ S_le
    · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hx_pos]
      exact mul_le_of_le_one_right hx_pos.le (Real.abs_sin_le_one _)
    · rw [Set.indicator_of_notMem hp, norm_zero]
      exact hx_pos.le
  have hfiber_c : ∀ c ∈ I,
      (∫ q in quatBall, F (q, c)) = (-x * Real.sin (x * c)) * capVol4 c := by
    intro c hc
    let C_cap : Set Space4 := {q | c ≤ Y q}
    have hC_meas : MeasurableSet C_cap := measurableSet_le measurable_const hY_meas
    have hF_c : (fun q : Space4 => F (q, c)) =
        C_cap.indicator (fun _ => -x * Real.sin (x * c)) := by
      ext q
      simp [F, S_le, C_cap, Set.indicator_apply]
    rw [hF_c, MeasureTheory.setIntegral_indicator hC_meas, MeasureTheory.setIntegral_const,
      smul_eq_mul, Measure.real]
    have hcap_eq : quatBall ∩ C_cap = {q : Space4 | q ∈ quatBall ∧ c ≤ Y q} := by
      ext q; simp [C_cap]
    rw [hcap_eq, volume_quatBall_rot_cap_eq a w ha_norm hw_norm hc.1 hc.2,
      ENNReal.toReal_ofReal (capVol4_nonneg hc.1.le hc.2)]
    ring
  have hRHS :
      (∫ p in quatBall ×ˢ I, F p ∂(volume.prod volume)) =
        (omega4 x - Real.cos x) * (volume quatBall).toReal := by
    rw [← MeasureTheory.setIntegral_prod_swap quatBall I F,
      MeasureTheory.setIntegral_prod _ hF_swap_int]
    have hswap_apply : ∀ c ∈ I,
        (∫ q in quatBall, F (Prod.swap (c, q))) = (-x * Real.sin (x * c)) * capVol4 c :=
      fun c hc => hfiber_c c hc
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hswap_apply,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    -- Substitute `c = cos θ` (`θ ∈ [0, π]`) and integrate by parts smoothly on `[0, π]`.
    have hsub := intervalIntegral.integral_comp_mul_deriv
      (a := Real.pi) (b := 0)
      (f := Real.cos) (f' := fun θ => -Real.sin θ)
      (g := fun c => (-x * Real.sin (x * c)) * capVol4 c)
      (fun θ _ => Real.hasDerivAt_cos θ)
      (Real.continuous_sin.neg.continuousOn)
      (by
        unfold capVol4
        fun_prop)
    rw [Real.cos_pi, Real.cos_zero] at hsub
    rw [← hsub, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    simp only [Function.comp_apply]
    have hcongr_theta :
        (∫ θ in (0 : ℝ)..Real.pi,
          -(((fun c => (-x * Real.sin (x * c)) * capVol4 c) (Real.cos θ)) * (-Real.sin θ))) =
        ∫ θ in (0 : ℝ)..Real.pi,
          (-x * Real.sin (x * Real.cos θ) * Real.sin θ) *
            ((Real.pi / 2) * (θ - Real.sin θ * Real.cos θ)) := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
      have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
      have h1cos : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
        have := Real.sin_sq_add_cos_sq θ; linarith
      dsimp only [capVol4]
      rw [Real.arccos_cos hθ.1 hθ.2, h1cos, Real.sqrt_sq hsin_nn]
      ring
    rw [hcongr_theta]
    -- Product rule: `d/dθ [-cos(x cos θ) * (π / 2) * (θ - sin θ cos θ)]`
    -- `= (-x sin(x cos θ) sin θ) * (π / 2) * (θ - sin θ cos θ) - π * (cos(x cos θ) * sin² θ)`.
    let P : ℝ → ℝ := fun θ =>
      -Real.cos (x * Real.cos θ) * ((Real.pi / 2) * (θ - Real.sin θ * Real.cos θ))
    let g1 : ℝ → ℝ := fun θ =>
      (-x * Real.sin (x * Real.cos θ) * Real.sin θ) *
        ((Real.pi / 2) * (θ - Real.sin θ * Real.cos θ))
    let g2 : ℝ → ℝ := fun θ => Real.pi * (Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 2)
    have hdP : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt P (g1 θ - g2 θ) θ := by
      intro θ _
      have h1_pos : HasDerivAt (fun t : ℝ => Real.cos (x * Real.cos t))
          (-Real.sin (x * Real.cos θ) * (x * (-Real.sin θ))) θ := by
        simpa only [Function.comp_def] using
          (Real.hasDerivAt_cos (x * Real.cos θ)).comp θ ((Real.hasDerivAt_cos θ).const_mul x)
      have h1 : HasDerivAt (fun t : ℝ => -Real.cos (x * Real.cos t))
          ((-1) * (-Real.sin (x * Real.cos θ) * (x * (-Real.sin θ)))) θ := by
        simpa only [neg_one_mul] using h1_pos.const_mul (-1 : ℝ)
      have h2_inner : HasDerivAt (fun t : ℝ => t - Real.sin t * Real.cos t)
          (1 - (Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ))) θ :=
        (hasDerivAt_id' θ).sub ((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ))
      have h2 := h2_inner.const_mul (Real.pi / 2)
      refine (h1.mul h2).congr_deriv ?_
      dsimp only [g1, g2]
      have hcs := Real.sin_sq_add_cos_sq θ
      calc ((-1) * (-Real.sin (x * Real.cos θ) * (x * (-Real.sin θ)))) *
              ((Real.pi / 2) * (θ - Real.sin θ * Real.cos θ)) +
            (-Real.cos (x * Real.cos θ)) *
              ((Real.pi / 2) * (1 - (Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ))))
        _ = (-x * Real.sin (x * Real.cos θ) * Real.sin θ) *
              ((Real.pi / 2) * (θ - Real.sin θ * Real.cos θ)) -
            Real.cos (x * Real.cos θ) *
              ((Real.pi / 2) * (1 - ((Real.sin θ) ^ 2 + (Real.cos θ) ^ 2))) -
            Real.pi * (Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 2) := by ring
        _ = (-x * Real.sin (x * Real.cos θ) * Real.sin θ) *
              ((Real.pi / 2) * (θ - Real.sin θ * Real.cos θ)) -
            Real.pi * (Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 2) := by rw [hcs]; ring
    have hg1_cont : Continuous g1 := by fun_prop
    have hg2_cont : Continuous g2 := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdP
      ((hg1_cont.sub hg2_cont).intervalIntegrable 0 Real.pi)
    rw [intervalIntegral.integral_sub (hg1_cont.intervalIntegrable 0 Real.pi)
      (hg2_cont.intervalIntegrable 0 Real.pi)] at hftc
    have hP_eval : P Real.pi - P 0 = -Real.cos x * (Real.pi ^ 2 / 2) := by
      dsimp only [P]
      rw [Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero, mul_neg_one, Real.cos_neg]
      ring
    have hg2_eval : (∫ θ in (0 : ℝ)..Real.pi, g2 θ) = omega4 x * (Real.pi ^ 2 / 2) := by
      dsimp only [g2]
      rw [intervalIntegral.integral_const_mul]
      unfold omega4
      field_simp [Real.pi_ne_zero]
    rw [hP_eval, hg2_eval] at hftc
    rw [volume_quatBall_toReal]
    change (∫ θ in (0 : ℝ)..Real.pi, g1 θ) = (omega4 x - Real.cos x) * (Real.pi ^ 2 / 2)
    linarith
  dsimp only [x] at hLHS hRHS
  linarith

end

end TruthMines.UnitDistanceDensity4D
