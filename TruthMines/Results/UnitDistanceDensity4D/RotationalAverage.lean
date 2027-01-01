module

public import TruthMines.Core.Geometry.QuaternionRotation
public import TruthMines.Core.Geometry.SphericalRotationalAverage
public import TruthMines.Results.UnitDistanceDensity4D.BesselKernels
public import TruthMines.Results.UnitDistanceDensity4D.Statement

/-!
# Exact Unit-Quaternion Rotational Averaging on `ℝ⁴`

Identifying `ℝ⁴` (`Space4`) with the Hamilton quaternions `ℍ`, every nonzero quaternion
`q ∈ quatBall = B⁴ \ {0}` defines an orthogonal linear isometry of `ℝ⁴` via normalized left
quaternion multiplication `quatLeftRotMap q v = ‖q‖⁻¹ • qmul q v`.

This module instantiates the quaternion algebra from `TruthMines.Core.Geometry.QuaternionRotation`
and the dimension-generic punctured-ball cap volume and spherical rotational average theorems from
`TruthMines.Core.Geometry.SphericalRotationalAverage` at `d = 4`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity4D

noncomputable section

open MeasureTheory Set Filter Topology
open TruthMines.Core.Geometry.SphericalRotationalAverage
  (sphericalCapTheta sphericalCapFrac integral_sin_pow_add_two wallisIntegral)

/-- Construct a vector in `EuclideanSpace ℝ (Fin 3)` from its three coordinates. -/
abbrev mk3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  TruthMines.Core.Geometry.QuaternionRotation.mk3 x y z

/-- Construct a vector in `Space4` (`ℝ⁴`) from its four coordinates. -/
abbrev mk4 (a b c d : ℝ) : Space4 :=
  TruthMines.Core.Geometry.QuaternionRotation.mk4 a b c d

@[simp] theorem mk3_0 (x y z : ℝ) : mk3 x y z 0 = x := rfl
@[simp] theorem mk3_1 (x y z : ℝ) : mk3 x y z 1 = y := rfl
@[simp] theorem mk3_2 (x y z : ℝ) : mk3 x y z 2 = z := rfl

@[simp] theorem mk4_0 (a b c d : ℝ) : mk4 a b c d 0 = a := rfl
@[simp] theorem mk4_1 (a b c d : ℝ) : mk4 a b c d 1 = b := rfl
@[simp] theorem mk4_2 (a b c d : ℝ) : mk4 a b c d 2 = c := rfl
@[simp] theorem mk4_3 (a b c d : ℝ) : mk4 a b c d 3 = d := rfl

theorem eq_of_coords4 {u v : Space4}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) (h3 : u 3 = v 3) : u = v :=
  TruthMines.Core.Geometry.QuaternionRotation.eq_of_coords4 h0 h1 h2 h3

theorem norm_sq_eq_three (v : EuclideanSpace ℝ (Fin 3)) :
    ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 :=
  TruthMines.Core.Geometry.QuaternionRotation.norm_sq_eq_three v

theorem norm_sq_eq_four (q : Space4) :
    ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 :=
  TruthMines.Core.Geometry.QuaternionRotation.norm_sq_eq_four q

theorem inner_eq_four (a b : Space4) :
    inner ℝ a b = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 + a 3 * b 3 :=
  TruthMines.Core.Geometry.QuaternionRotation.inner_eq_four a b

/-! ### Quaternion Algebra and Linear Isometries on `ℝ⁴` -/

/-- Hamilton quaternion product on `ℝ⁴`. -/
abbrev qmul (p q : Space4) : Space4 :=
  TruthMines.Core.Geometry.QuaternionRotation.qmul p q

/-- Quaternion conjugation `(q₀, q₁, q₂, q₃) ↦ (q₀, -q₁, -q₂, -q₃)`. -/
abbrev qconj (q : Space4) : Space4 :=
  TruthMines.Core.Geometry.QuaternionRotation.qconj q

theorem qmul_norm_sq (p q : Space4) : ‖qmul p q‖ ^ 2 = ‖p‖ ^ 2 * ‖q‖ ^ 2 :=
  TruthMines.Core.Geometry.QuaternionRotation.qmul_norm_sq p q

theorem qmul_norm (p q : Space4) : ‖qmul p q‖ = ‖p‖ * ‖q‖ :=
  TruthMines.Core.Geometry.QuaternionRotation.qmul_norm p q

theorem qconj_norm_sq (q : Space4) : ‖qconj q‖ ^ 2 = ‖q‖ ^ 2 :=
  TruthMines.Core.Geometry.QuaternionRotation.qconj_norm_sq q

theorem qconj_norm (q : Space4) : ‖qconj q‖ = ‖q‖ :=
  TruthMines.Core.Geometry.QuaternionRotation.qconj_norm q

theorem qmul_qconj_left_zero (a u : Space4) : (qmul (qconj a) u) 0 = inner ℝ a u := by
  rw [inner_eq_four]
  simp only [qmul, qconj, TruthMines.Core.Geometry.QuaternionRotation.qmul, TruthMines.Core.Geometry.QuaternionRotation.qconj,
    TruthMines.Core.Geometry.QuaternionRotation.mk4_0, TruthMines.Core.Geometry.QuaternionRotation.mk4_1,
    TruthMines.Core.Geometry.QuaternionRotation.mk4_2, TruthMines.Core.Geometry.QuaternionRotation.mk4_3]
  ring

theorem qmul_qconj_cancel_left {p : Space4} (hp : ‖p‖ = 1) (q : Space4) :
    qmul (qconj p) (qmul p q) = q :=
  TruthMines.Core.Geometry.QuaternionRotation.qmul_qconj_cancel_left hp q

theorem qmul_qconj_cancel_right {p : Space4} (hp : ‖p‖ = 1) (q : Space4) :
    qmul (qmul q p) (qconj p) = q :=
  TruthMines.Core.Geometry.QuaternionRotation.qmul_qconj_cancel_right hp q

/-- Left multiplication by a unit quaternion is a linear isometry equivalence of `ℝ⁴`. -/
abbrev leftMulIsometry (p : Space4) (hp : ‖p‖ = 1) : Space4 ≃ₗᵢ[ℝ] Space4 :=
  TruthMines.Core.Geometry.QuaternionRotation.leftMulIsometry p hp

/-- Right multiplication by a unit quaternion is a linear isometry equivalence of `ℝ⁴`. -/
abbrev rightMulIsometry (p : Space4) (hp : ‖p‖ = 1) : Space4 ≃ₗᵢ[ℝ] Space4 :=
  TruthMines.Core.Geometry.QuaternionRotation.rightMulIsometry p hp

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
    refine eq_of_coords4 ?_ ?_ ?_ ?_ <;>
      simp [qmul, TruthMines.Core.Geometry.QuaternionRotation.qmul]
  rw [hz, smul_zero]

theorem quatLeftRotMap_add (q x y : Space4) :
    quatLeftRotMap q (x + y) = quatLeftRotMap q x + quatLeftRotMap q y := by
  unfold quatLeftRotMap
  have hadd : qmul q (x + y) = qmul q x + qmul q y := by
    refine eq_of_coords4 ?_ ?_ ?_ ?_ <;>
      simp only [qmul, TruthMines.Core.Geometry.QuaternionRotation.qmul, TruthMines.Core.Geometry.QuaternionRotation.mk4_0,
        TruthMines.Core.Geometry.QuaternionRotation.mk4_1, TruthMines.Core.Geometry.QuaternionRotation.mk4_2,
        TruthMines.Core.Geometry.QuaternionRotation.mk4_3, PiLp.add_apply] <;> ring
  rw [hadd, smul_add]

theorem quatLeftRotMap_sub (q x y : Space4) :
    quatLeftRotMap q (x - y) = quatLeftRotMap q x - quatLeftRotMap q y := by
  unfold quatLeftRotMap
  have hsub : qmul q (x - y) = qmul q x - qmul q y := by
    refine eq_of_coords4 ?_ ?_ ?_ ?_ <;>
      simp only [qmul, TruthMines.Core.Geometry.QuaternionRotation.qmul, TruthMines.Core.Geometry.QuaternionRotation.mk4_0,
        TruthMines.Core.Geometry.QuaternionRotation.mk4_1, TruthMines.Core.Geometry.QuaternionRotation.mk4_2,
        TruthMines.Core.Geometry.QuaternionRotation.mk4_3, PiLp.sub_apply] <;> ring
  rw [hsub, smul_sub]

theorem quatLeftRotMap_smul (q : Space4) (c : ℝ) (x : Space4) :
    quatLeftRotMap q (c • x) = c • quatLeftRotMap q x := by
  unfold quatLeftRotMap
  have hsmul : qmul q (c • x) = c • qmul q x := by
    refine eq_of_coords4 ?_ ?_ ?_ ?_ <;>
      simp only [qmul, TruthMines.Core.Geometry.QuaternionRotation.qmul, TruthMines.Core.Geometry.QuaternionRotation.mk4_0,
        TruthMines.Core.Geometry.QuaternionRotation.mk4_1, TruthMines.Core.Geometry.QuaternionRotation.mk4_2,
        TruthMines.Core.Geometry.QuaternionRotation.mk4_3, PiLp.smul_apply, smul_eq_mul] <;> ring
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
    volume (Metric.closedBall c r) = ENNReal.ofReal (4 / 3 * r ^ 3 * Real.pi) :=
  TruthMines.Core.Geometry.QuaternionRotation.volume_closedBall_three c hr

theorem volume_ball_three (c : EuclideanSpace ℝ (Fin 3)) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.ball c r) = ENNReal.ofReal (4 / 3 * r ^ 3 * Real.pi) := by
  rw [← volume_closedBall_three c hr, EuclideanSpace.volume_ball, EuclideanSpace.volume_closedBall]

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
    rw [Metric.sphere_eq_empty_of_neg hr, measure_empty]

theorem volume_closedBall_four_one (c : Space4) :
    volume (Metric.closedBall c 1) = ENNReal.ofReal (Real.pi ^ 2 / 2) :=
  TruthMines.Core.Geometry.QuaternionRotation.volume_closedBall_four_one c

/-- The punctured closed unit ball `B⁴ \ {0}` in `ℝ⁴`. -/
abbrev quatBall : Set Space4 :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.puncturedUnitBall 4

theorem measurableSet_quatBall : MeasurableSet quatBall :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.measurableSet_puncturedUnitBall 4

theorem volume_quatBall_eq :
    volume quatBall = volume (Metric.closedBall (0 : Space4) 1) :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_eq (by decide : 1 ≤ 4)

theorem volume_quatBall_lt_top : volume quatBall < ⊤ :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_lt_top 4

theorem volume_quatBall_toReal :
    (volume quatBall).toReal = Real.pi ^ 2 / 2 := by
  rw [volume_quatBall_eq, volume_closedBall_four_one 0,
    ENNReal.toReal_ofReal (by positivity)]

theorem volume_quatBall_toReal_pos : 0 < (volume quatBall).toReal :=
  TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_toReal_pos (by decide : 1 ≤ 4)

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
    change Measurable (fun q : Space4 => (q 0, mk3 (q 1) (q 2) (q 3)))
    have hfun : (fun q : Space4 => (q 0, mk3 (q 1) (q 2) (q 3))) =
        TruthMines.Core.Geometry.SphericalRotationalAverage.splitCoord 3 := by
      funext q
      refine Prod.ext rfl ?_
      ext k; fin_cases k <;> rfl
    rw [hfun]
    exact (TruthMines.Core.Geometry.SphericalRotationalAverage.continuous_splitCoord 3).measurable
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
  have hfun : (split1x3 : Space4 → ℝ × EuclideanSpace ℝ (Fin 3)) =
      TruthMines.Core.Geometry.SphericalRotationalAverage.splitCoord 3 := by
    funext q
    refine Prod.ext rfl ?_
    ext k; fin_cases k <;> rfl
  rw [hfun]
  exact TruthMines.Core.Geometry.SphericalRotationalAverage.volume_preserving_splitCoord 3

/-! ### Exact 4D Cap Volume on `quatBall` -/

private theorem wallisIntegral_2 : wallisIntegral 2 = Real.pi / 2 := by
  rw [TruthMines.Core.Geometry.SphericalRotationalAverage.wallisIntegral_succ_succ 0,
    TruthMines.Core.Geometry.SphericalRotationalAverage.wallisIntegral_zero]
  ring

private theorem omega4_eq_sphericalOmega :
    omega4 = TruthMines.Core.Geometry.SphericalRotationalAverage.sphericalOmega 4 := by
  funext x
  change (2 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.cos θ) * Real.sin θ ^ 2 =
    TruthMines.Core.Geometry.SphericalRotationalAverage.sphericalOmega 4 x
  unfold TruthMines.Core.Geometry.SphericalRotationalAverage.sphericalOmega
  rw [wallisIntegral_2]
  field_simp [Real.pi_ne_zero]

/-- Exact 4D volume of `{u ∈ quatBall | c ≤ u₀ / ‖u‖}`:
`(π / 2) * (arccos c - c * √(1 - c²))` for every `c ∈ (-1, 1]`. -/
def capVol4 (c : ℝ) : ℝ :=
  (Real.pi / 2) * (Real.arccos c - c * Real.sqrt (1 - c ^ 2))

private theorem capVol4_eq_sphericalCapFrac_mul {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) :
    capVol4 c = sphericalCapFrac 4 c * (Real.pi ^ 2 / 2) := by
  unfold capVol4 sphericalCapFrac
  rw [wallisIntegral_2, integral_sin_pow_add_two 0 (Real.arccos c)]
  have hcos : Real.cos (Real.arccos c) = c := Real.cos_arccos hc1 hc2
  have hsin : Real.sin (Real.arccos c) = Real.sqrt (1 - c ^ 2) := Real.sin_arccos c
  simp only [pow_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero, hcos, hsin]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

theorem capVol4_nonneg {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) : 0 ≤ capVol4 c := by
  rw [capVol4_eq_sphericalCapFrac_mul hc1 hc2]
  exact mul_nonneg (TruthMines.Core.Geometry.SphericalRotationalAverage.sphericalCapFrac_nonneg 4)
    (by positivity)

theorem volume_quatBall_cap_eq {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {u : Space4 | u ∈ quatBall ∧ c ≤ u 0 / ‖u‖} = ENNReal.ofReal (capVol4 c) := by
  rw [TruthMines.Core.Geometry.SphericalRotationalAverage.volume_puncturedUnitBall_north_cap_eq 2 hc1 hc2,
    volume_quatBall_eq, volume_closedBall_four_one 0,
    ← ENNReal.ofReal_mul (TruthMines.Core.Geometry.SphericalRotationalAverage.sphericalCapFrac_nonneg 4),
    capVol4_eq_sphericalCapFrac_mul hc1.le hc2]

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
    simp only [S₀, quatBall, TruthMines.Core.Geometry.SphericalRotationalAverage.puncturedUnitBall,
      Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_sdiff,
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
  by_cases hv : v = 0
  · subst hv
    simp [omega4_zero, Measure.real]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : Space4 := ‖v‖⁻¹ • v
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
  let U : Space4 ≃ₗᵢ[ℝ] Space4 := rightMulIsometry w hw_norm
  have hpre : U ⁻¹' quatBall = quatBall := by
    ext q
    simp only [Set.mem_preimage, quatBall,
      TruthMines.Core.Geometry.SphericalRotationalAverage.puncturedUnitBall,
      Set.mem_sdiff, Set.mem_singleton_iff, Metric.mem_closedBall, dist_zero_right, U.norm_map]
    rw [← norm_eq_zero (a := U q), ← norm_eq_zero (a := q), U.norm_map]
  have hmp_rest : MeasurePreserving U (volume.restrict quatBall) (volume.restrict quatBall) := by
    have h1 := U.measurePreserving.restrict_preimage measurableSet_quatBall
    rwa [hpre] at h1
  have hpt : ∀ q : Space4,
      Real.cos (inner ℝ ξ (quatLeftRotMap q v)) =
        Real.cos (inner ℝ (‖v‖ • ξ) (‖U q‖⁻¹ • U q)) := by
    intro q
    congr 1
    have hv_eq : v = ‖v‖ • w := by
      dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
    have hmap : quatLeftRotMap q v = ‖v‖ • (‖U q‖⁻¹ • U q) := by
      conv_lhs => rw [hv_eq]
      rw [quatLeftRotMap_smul]
      unfold quatLeftRotMap
      rw [U.norm_map]
      rfl
    rw [hmap, real_inner_smul_right, real_inner_smul_left]
  simp_rw [hpt]
  rw [hmp_rest.integral_comp U.toHomeomorph.measurableEmbedding
    (fun u : Space4 => Real.cos (inner ℝ (‖v‖ • ξ) (‖u‖⁻¹ • u)))]
  rw [TruthMines.Core.Geometry.SphericalRotationalAverage.setIntegral_puncturedUnitBall_cos_unit
    (by decide : 2 ≤ 4) (‖v‖ • ξ), ← omega4_eq_sphericalOmega,
    norm_smul, Real.norm_eq_abs, abs_of_pos hv_pos, mul_comm ‖v‖ ‖ξ‖]

end

end TruthMines.UnitDistanceDensity4D
