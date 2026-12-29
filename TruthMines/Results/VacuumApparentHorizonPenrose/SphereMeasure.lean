module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TruthMines.Results.VacuumApparentHorizonPenrose.Defs
public import TruthMines.Results.VacuumTrappedSurfaces.DiffeoPullback

/-!
# 2D Euclidean Hausdorff Measure of Spheres in `ℝ³` and Radial-Projection Area Bounds

This module proves:
1. **`euclideanHausdorffMeasure_sphere3`**: For every `R ≥ 0`,
   `(μHE[2] : Measure Vec3) (Metric.sphere (0 : Vec3) R) = ENNReal.ofReal (4 * Real.pi * R ^ 2)`.
2. **`radialProj3_lipschitzOnWith` & `sphere_subset_radialProj3_image`**: For every `R > 0` and
   every `S : BoundingSurfaceP3`, the radial projection `x ↦ (R / ‖x‖) • x` is `1`-Lipschitz on
   `{x : Vec3 | R ≤ ‖x‖}` and maps `S.carrier` onto `Metric.sphere (0 : Vec3) R`, yielding
   `ENNReal.ofReal (4 * Real.pi * R ^ 2) ≤ (μHE[2] : Measure Vec3) S.carrier` whenever
   `S.carrier ⊆ {x : Vec3 | R ≤ ‖x‖}`.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Measure Matrix Metric Set
open scoped ContDiff ENNReal NNReal Pointwise Real Topology

namespace TruthMines.VacuumApparentHorizonPenrose

open TruthMines.VacuumTrappedSurfaces

abbrev Vec2 : Type := EuclideanSpace ℝ (Fin 2)

/-! ### 1. Lipschitz bounds for `μHE[2]` and 2D box volumes in `Vec2` -/

lemma _root_.LipschitzOnWith.euclideanHausdorffMeasure_image_le
    {X Y : Type*} [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {K : ℝ≥0} {f : X → Y} {s : Set X} (h : LipschitzOnWith K f s) (d : ℕ) :
    (μHE[d] : Measure Y) (f '' s) ≤ (K : ℝ≥0∞) ^ d * (μHE[d] : Measure X) s := by
  simp only [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply, nnreal_smul_coe_apply]
  calc (addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] : ℝ≥0∞) *
        μH[(d : ℝ)] (f '' s)
      ≤ (addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] : ℝ≥0∞) *
        ((K : ℝ≥0∞) ^ (d : ℝ) * μH[(d : ℝ)] s) := by
          gcongr
          exact h.hausdorffMeasure_image_le (Nat.cast_nonneg d)
    _ = (K : ℝ≥0∞) ^ d *
        ((addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] : ℝ≥0∞) *
          μH[(d : ℝ)] s) := by
          rw [ENNReal.rpow_natCast]
          ring

lemma norm_sq_vec2 (u : Vec2) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

def vec2BoxIcc (a₀ b₀ a₁ b₁ : ℝ) : Set Vec2 :=
  {u : Vec2 | u 0 ∈ Icc a₀ b₀ ∧ u 1 ∈ Icc a₁ b₁}

def vec2BoxIoo (a₀ b₀ a₁ b₁ : ℝ) : Set Vec2 :=
  {u : Vec2 | u 0 ∈ Ioo a₀ b₀ ∧ u 1 ∈ Ioo a₁ b₁}

lemma convex_vec2BoxIcc (a₀ b₀ a₁ b₁ : ℝ) : Convex ℝ (vec2BoxIcc a₀ b₀ a₁ b₁) := by
  have h0 : Convex ℝ {u : Vec2 | u 0 ∈ Icc a₀ b₀} :=
    (convex_Icc a₀ b₀).linear_preimage (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
  have h1 : Convex ℝ {u : Vec2 | u 1 ∈ Icc a₁ b₁} :=
    (convex_Icc a₁ b₁).linear_preimage (EuclideanSpace.proj (1 : Fin 2)).toLinearMap
  exact h0.inter h1

lemma euclideanHausdorffMeasure_vec2BoxIcc {a₀ b₀ a₁ b₁ : ℝ}
    (h0 : a₀ ≤ b₀) (_h1 : a₁ ≤ b₁) :
    (μHE[2] : Measure Vec2) (vec2BoxIcc a₀ b₀ a₁ b₁) =
      ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁)) := by
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  let S : Set (Fin 2 → ℝ) := Set.pi univ ![Icc a₀ b₀, Icc a₁ b₁]
  have hpre : (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' S = vec2BoxIcc a₀ b₀ a₁ b₁ := by
    ext u
    simp [S, vec2BoxIcc, Fin.forall_fin_two]
  have hmeas : MeasurableSet S :=
    MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Icc
  rw [← hpre, (PiLp.volume_preserving_ofLp (ι := Fin 2)).measure_preimage hmeas.nullMeasurableSet]
  rw [MeasureTheory.volume_pi_pi]
  simp [Fin.prod_univ_two, Real.volume_Icc, ENNReal.ofReal_mul (sub_nonneg.mpr h0)]

lemma euclideanHausdorffMeasure_vec2BoxIoo {a₀ b₀ a₁ b₁ : ℝ}
    (h0 : a₀ ≤ b₀) (_h1 : a₁ ≤ b₁) :
    (μHE[2] : Measure Vec2) (vec2BoxIoo a₀ b₀ a₁ b₁) =
      ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁)) := by
  rw [EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  let S : Set (Fin 2 → ℝ) := Set.pi univ ![Ioo a₀ b₀, Ioo a₁ b₁]
  have hpre : (@WithLp.ofLp 2 (Fin 2 → ℝ)) ⁻¹' S = vec2BoxIoo a₀ b₀ a₁ b₁ := by
    ext u
    simp [S, vec2BoxIoo, Fin.forall_fin_two]
  have hmeas : MeasurableSet S :=
    MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Ioo
  rw [← hpre, (PiLp.volume_preserving_ofLp (ι := Fin 2)).measure_preimage hmeas.nullMeasurableSet]
  rw [MeasureTheory.volume_pi_pi]
  simp [Fin.prod_univ_two, Real.volume_Ioo, ENNReal.ofReal_mul (sub_nonneg.mpr h0)]

/-! ### 2. Orthogonal-column / orthogonal-gradient CLM norm bounds and `Vec3` isometries -/

def mkCLM2to3 (c₀ c₁ : Vec3) : Vec2 →L[ℝ] Vec3 :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight c₀ +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight c₁

@[simp]
lemma mkCLM2to3_apply (c₀ c₁ : Vec3) (u : Vec2) :
    mkCLM2to3 c₀ c₁ u = u 0 • c₀ + u 1 • c₁ := rfl

lemma opNorm_mkCLM2to3_le_one {c₀ c₁ : Vec3}
    (horth : @inner ℝ Vec3 _ c₀ c₁ = 0) (h0 : ‖c₀‖ ≤ 1) (h1 : ‖c₁‖ ≤ 1) :
    ‖mkCLM2to3 c₀ c₁‖₊ ≤ (1 : ℝ≥0) := by
  change ‖mkCLM2to3 c₀ c₁‖ ≤ 1
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  rw [one_mul]
  have hsq : ‖mkCLM2to3 c₀ c₁ u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [mkCLM2to3_apply, @norm_add_sq_real Vec3, norm_smul, norm_smul,
      real_inner_smul_left, real_inner_smul_right, horth,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, norm_sq_vec2]
    have hc0 : ‖c₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c₀]
    have hc1 : ‖c₁‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg c₁]
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
  nlinarith [norm_nonneg (mkCLM2to3 c₀ c₁ u), norm_nonneg u]

def mkCLM3to2 (g₀ g₁ : Vec3) : Vec3 →L[ℝ] Vec2 :=
  (innerSL ℝ g₀).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (innerSL ℝ g₁).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

lemma mkCLM3to2_apply_zero (g₀ g₁ v : Vec3) :
    mkCLM3to2 g₀ g₁ v 0 = @inner ℝ Vec3 _ g₀ v := by
  simp [mkCLM3to2]

lemma mkCLM3to2_apply_one (g₀ g₁ v : Vec3) :
    mkCLM3to2 g₀ g₁ v 1 = @inner ℝ Vec3 _ g₁ v := by
  simp [mkCLM3to2]

lemma opNorm_mkCLM3to2_le_one {g₀ g₁ : Vec3}
    (horth : @inner ℝ Vec3 _ g₀ g₁ = 0) (h0 : ‖g₀‖ ≤ 1) (h1 : ‖g₁‖ ≤ 1) :
    ‖mkCLM3to2 g₀ g₁‖₊ ≤ (1 : ℝ≥0) := by
  change ‖mkCLM3to2 g₀ g₁‖ ≤ 1
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  let a : ℝ := @inner ℝ Vec3 _ g₀ v
  let b : ℝ := @inner ℝ Vec3 _ g₁ v
  have hv0 : @inner ℝ Vec3 _ v g₀ = a := real_inner_comm g₀ v
  have hv1 : @inner ℝ Vec3 _ v g₁ = b := real_inner_comm g₁ v
  have hdiff : 0 ≤ ‖v - (a • g₀ + b • g₁)‖ ^ 2 := sq_nonneg _
  rw [@norm_sub_sq_real Vec3, @norm_add_sq_real Vec3, norm_smul, norm_smul,
    real_inner_smul_left, real_inner_smul_right, horth,
    inner_add_right, real_inner_smul_right, real_inner_smul_right,
    hv0, hv1,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs] at hdiff
  have hg0 : ‖g₀‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg g₀]
  have hg1 : ‖g₁‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg g₁]
  have hsum : a ^ 2 + b ^ 2 ≤ ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg a, sq_nonneg b]
  have hnorm2 : ‖mkCLM3to2 g₀ g₁ v‖ ^ 2 = a ^ 2 + b ^ 2 := by
    rw [norm_sq_vec2, mkCLM3to2_apply_zero, mkCLM3to2_apply_one]
  nlinarith [norm_nonneg (mkCLM3to2 g₀ g₁ v), norm_nonneg v]

def vec2Of (u₀ u₁ : ℝ) : Vec2 :=
  u₀ • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    u₁ • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

@[simp] lemma vec2Of_zero (u₀ u₁ : ℝ) : vec2Of u₀ u₁ 0 = u₀ := by
  simp [vec2Of]

@[simp] lemma vec2Of_one (u₀ u₁ : ℝ) : vec2Of u₀ u₁ 1 = u₁ := by
  simp [vec2Of]

def vec3Of (x₀ x₁ x₂ : ℝ) : Vec3 :=
  x₀ • basisVec3 0 + x₁ • basisVec3 1 + x₂ • basisVec3 2

@[simp] lemma vec3Of_zero (x₀ x₁ x₂ : ℝ) : vec3Of x₀ x₁ x₂ 0 = x₀ := by
  simp [vec3Of, basisVec3_apply]

@[simp] lemma vec3Of_one (x₀ x₁ x₂ : ℝ) : vec3Of x₀ x₁ x₂ 1 = x₁ := by
  simp [vec3Of, basisVec3_apply]

@[simp] lemma vec3Of_two (x₀ x₁ x₂ : ℝ) : vec3Of x₀ x₁ x₂ 2 = x₂ := by
  simp [vec3Of, basisVec3_apply]

lemma inner_vec3_eq (x y : Vec3) :
    @inner ℝ Vec3 _ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_three, mul_comm]

def reflectZIsometry3 : Vec3 ≃ᵢ Vec3 where
  toFun x := vec3Of (x 0) (x 1) (-x 2)
  invFun x := vec3Of (x 0) (x 1) (-x 2)
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  isometry_toFun := by
    intro x y
    rw [edist_dist, edist_dist]
    congr 1
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖vec3Of (x 0) (x 1) (-x 2) - vec3Of (y 0) (y 1) (-y 2)‖ ^ 2 = ‖x - y‖ ^ 2 := by
      rw [norm_sq_eq_sum_fin3, norm_sq_eq_sum_fin3]
      simp; ring
    nlinarith [norm_nonneg (vec3Of (x 0) (x 1) (-x 2) - vec3Of (y 0) (y 1) (-y 2)),
      norm_nonneg (x - y)]

def swapXZIsometry3 : Vec3 ≃ᵢ Vec3 where
  toFun x := vec3Of (x 2) (x 1) (x 0)
  invFun x := vec3Of (x 2) (x 1) (x 0)
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  isometry_toFun := by
    intro x y
    rw [edist_dist, edist_dist]
    congr 1
    rw [dist_eq_norm, dist_eq_norm]
    have hsq : ‖vec3Of (x 2) (x 1) (x 0) - vec3Of (y 2) (y 1) (y 0)‖ ^ 2 = ‖x - y‖ ^ 2 := by
      rw [norm_sq_eq_sum_fin3, norm_sq_eq_sum_fin3]
      simp; ring
    nlinarith [norm_nonneg (vec3Of (x 2) (x 1) (x 0) - vec3Of (y 2) (y 1) (y 0)),
      norm_nonneg (x - y)]

def rotZIsometry3 (φ : ℝ) : Vec3 ≃ᵢ Vec3 where
  toFun x := vec3Of (Real.cos φ * x 0 - Real.sin φ * x 1)
                    (Real.sin φ * x 0 + Real.cos φ * x 1) (x 2)
  invFun x := vec3Of (Real.cos φ * x 0 + Real.sin φ * x 1)
                     (-Real.sin φ * x 0 + Real.cos φ * x 1) (x 2)
  left_inv x := by
    have hcs := Real.cos_sq_add_sin_sq φ
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, vec3Of_zero, vec3Of_one]
      calc Real.cos φ * (Real.cos φ * x 0 - Real.sin φ * x 1) +
            Real.sin φ * (Real.sin φ * x 0 + Real.cos φ * x 1)
          = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * x 0 := by ring
        _ = x 0 := by rw [hcs, one_mul]
    · simp only [Fin.mk_one, Fin.isValue, vec3Of_zero, vec3Of_one]
      calc -Real.sin φ * (Real.cos φ * x 0 - Real.sin φ * x 1) +
            Real.cos φ * (Real.sin φ * x 0 + Real.cos φ * x 1)
          = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * x 1 := by ring
        _ = x 1 := by rw [hcs, one_mul]
    · simp only [Fin.reduceFinMk, Fin.isValue, vec3Of_two]
  right_inv x := by
    have hcs := Real.cos_sq_add_sin_sq φ
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, vec3Of_zero, vec3Of_one]
      calc Real.cos φ * (Real.cos φ * x 0 + Real.sin φ * x 1) -
            Real.sin φ * (-Real.sin φ * x 0 + Real.cos φ * x 1)
          = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * x 0 := by ring
        _ = x 0 := by rw [hcs, one_mul]
    · simp only [Fin.mk_one, Fin.isValue, vec3Of_zero, vec3Of_one]
      calc Real.sin φ * (Real.cos φ * x 0 + Real.sin φ * x 1) +
            Real.cos φ * (-Real.sin φ * x 0 + Real.cos φ * x 1)
          = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * x 1 := by ring
        _ = x 1 := by rw [hcs, one_mul]
    · simp only [Fin.reduceFinMk, Fin.isValue, vec3Of_two]
  isometry_toFun := by
    intro x y
    rw [edist_dist, edist_dist]
    congr 1
    rw [dist_eq_norm, dist_eq_norm]
    have hcs := Real.cos_sq_add_sin_sq φ
    have hsq :
        ‖vec3Of (Real.cos φ * x 0 - Real.sin φ * x 1)
                (Real.sin φ * x 0 + Real.cos φ * x 1) (x 2) -
         vec3Of (Real.cos φ * y 0 - Real.sin φ * y 1)
                (Real.sin φ * y 0 + Real.cos φ * y 1) (y 2)‖ ^ 2 = ‖x - y‖ ^ 2 := by
      rw [norm_sq_eq_sum_fin3, norm_sq_eq_sum_fin3]
      simp only [PiLp.sub_apply, vec3Of_zero, vec3Of_one, vec3Of_two]
      calc (Real.cos φ * x 0 - Real.sin φ * x 1 - (Real.cos φ * y 0 - Real.sin φ * y 1)) ^ 2 +
            (Real.sin φ * x 0 + Real.cos φ * x 1 - (Real.sin φ * y 0 + Real.cos φ * y 1)) ^ 2 +
            (x 2 - y 2) ^ 2
          = (Real.cos φ ^ 2 + Real.sin φ ^ 2) * ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) +
            (x 2 - y 2) ^ 2 := by ring
        _ = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 := by rw [hcs, one_mul]
    nlinarith [norm_nonneg
      (vec3Of (Real.cos φ * x 0 - Real.sin φ * x 1)
              (Real.sin φ * x 0 + Real.cos φ * x 1) (x 2) -
       vec3Of (Real.cos φ * y 0 - Real.sin φ * y 1)
              (Real.sin φ * y 0 + Real.cos φ * y 1) (y 2)),
      norm_nonneg (x - y)]

@[simp]
lemma rotZIsometry3_apply_zero (φ : ℝ) (x : Vec3) :
    rotZIsometry3 φ x 0 = Real.cos φ * x 0 - Real.sin φ * x 1 := by
  change vec3Of _ _ _ 0 = _; simp

@[simp]
lemma rotZIsometry3_apply_one (φ : ℝ) (x : Vec3) :
    rotZIsometry3 φ x 1 = Real.sin φ * x 0 + Real.cos φ * x 1 := by
  change vec3Of _ _ _ 1 = _; simp

@[simp]
lemma rotZIsometry3_apply_two (φ : ℝ) (x : Vec3) :
    rotZIsometry3 φ x 2 = x 2 := by
  change vec3Of _ _ _ 2 = _; simp

/-! ### 3. Upper bound `μHE[2] (Metric.sphere 0 1) ≤ ENNReal.ofReal (4 * π)` -/

def sphereBandParam (s_min s_max : ℝ) (u : Vec2) : Vec3 :=
  vec3Of (Real.sqrt (1 - (s_min * u 0) ^ 2) * Real.cos (u 1 / s_max))
         (Real.sqrt (1 - (s_min * u 0) ^ 2) * Real.sin (u 1 / s_max))
         (s_min * u 0)

lemma exists_angle_Icc_neg_pi_pi {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    ∃ φ ∈ Icc (-Real.pi) Real.pi, Real.cos φ = c ∧ Real.sin φ = s := by
  by_cases hc0 : c = 0
  · subst hc0
    have hs2 : s ^ 2 = 1 := by linarith
    rcases sq_eq_one_iff.mp hs2 with rfl | rfl
    · refine ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_, ?_⟩
      · exact Real.cos_pi_div_two
      · exact Real.sin_pi_div_two
    · refine ⟨-(Real.pi / 2), ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_, ?_⟩
      · rw [Real.cos_neg, Real.cos_pi_div_two]
      · rw [Real.sin_neg, Real.sin_pi_div_two]
  · have hden : Real.sqrt (1 + (s / c) ^ 2) = |c|⁻¹ := by
      have h2 : 1 + (s / c) ^ 2 = (|c|⁻¹) ^ 2 := by
        have : (|c|⁻¹) ^ 2 = (c ^ 2)⁻¹ := by rw [inv_pow, sq_abs]
        rw [this]
        have : 1 + (s / c) ^ 2 = (c ^ 2 + s ^ 2) / c ^ 2 := by field_simp
        rw [this, hcs, one_div]
      rw [h2, Real.sqrt_sq (inv_nonneg.mpr (abs_nonneg c))]
    rcases lt_or_gt_of_ne hc0 with hcn | hcp
    · by_cases hs0 : 0 ≤ s
      · refine ⟨Real.arctan (s / c) + Real.pi, ?_, ?_, ?_⟩
        · constructor
          · linarith [Real.neg_pi_div_two_lt_arctan (s / c), Real.pi_pos]
          · have hle : Real.arctan (s / c) ≤ 0 :=
              Real.arctan_le_zero.mpr (div_nonpos_of_nonneg_of_nonpos hs0 hcn.le)
            linarith
        · rw [Real.cos_add_pi, Real.cos_arctan, hden, abs_of_neg hcn]
          field_simp [hcn.ne]
        · rw [Real.sin_add_pi, Real.sin_arctan, hden, abs_of_neg hcn]
          field_simp [hcn.ne]
      · push Not at hs0
        refine ⟨Real.arctan (s / c) - Real.pi, ?_, ?_, ?_⟩
        · constructor
          · have hge : 0 ≤ Real.arctan (s / c) :=
              Real.arctan_nonneg.mpr (div_nonneg_of_nonpos hs0.le hcn.le)
            linarith
          · linarith [Real.arctan_lt_pi_div_two (s / c), Real.pi_pos]
        · rw [Real.cos_sub_pi, Real.cos_arctan, hden, abs_of_neg hcn]
          field_simp [hcn.ne]
        · rw [Real.sin_sub_pi, Real.sin_arctan, hden, abs_of_neg hcn]
          field_simp [hcn.ne]
    · refine ⟨Real.arctan (s / c), ?_, ?_, ?_⟩
      · constructor
        · linarith [Real.neg_pi_div_two_lt_arctan (s / c), Real.pi_pos]
        · linarith [Real.arctan_lt_pi_div_two (s / c), Real.pi_pos]
      · rw [Real.cos_arctan, hden, abs_of_pos hcp]
        field_simp [hcp.ne']
      · rw [Real.sin_arctan, hden, abs_of_pos hcp]
        field_simp [hcp.ne']

def coordCLM2 (i : Fin 2) : Vec2 →L[ℝ] ℝ :=
  EuclideanSpace.proj i

@[simp]
lemma coordCLM2_apply (i : Fin 2) (w : Vec2) : coordCLM2 i w = w i := rfl

lemma hasFDerivAt_sphereBandParam {s_min s_max : ℝ} (_hsmax : s_max ≠ 0)
    {u : Vec2} (hu : 0 < 1 - (s_min * u 0) ^ 2) :
    HasFDerivAt (sphereBandParam s_min s_max)
      (mkCLM2to3
        (vec3Of (-(s_min * (s_min * u 0) / Real.sqrt (1 - (s_min * u 0) ^ 2)) *
                  Real.cos (u 1 / s_max))
                (-(s_min * (s_min * u 0) / Real.sqrt (1 - (s_min * u 0) ^ 2)) *
                  Real.sin (u 1 / s_max)) s_min)
        (vec3Of (-(Real.sqrt (1 - (s_min * u 0) ^ 2) / s_max) * Real.sin (u 1 / s_max))
                ((Real.sqrt (1 - (s_min * u 0) ^ 2) / s_max) * Real.cos (u 1 / s_max)) 0)) u := by
  have hp0 : HasFDerivAt (fun w : Vec2 => w 0) (coordCLM2 0) u := (coordCLM2 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun w : Vec2 => w 1) (coordCLM2 1) u := (coordCLM2 1).hasFDerivAt
  have ht : HasFDerivAt (fun w : Vec2 => 1 - (s_min * w 0) ^ 2)
      ((-2 * s_min * (s_min * u 0)) • coordCLM2 0) u := by
    have hsq : HasFDerivAt (fun w : Vec2 => (s_min * w 0) ^ 2)
        ((2 * (s_min * u 0) * s_min) • coordCLM2 0) u := by
      simpa [two_mul, smul_smul, mul_assoc, mul_comm, mul_left_comm] using
        (hp0.const_mul s_min).pow 2
    have hsub := (hasFDerivAt_const (1 : ℝ) u).sub hsq
    refine hsub.congr_fderiv ?_
    ext w
    simp only [_root_.sub_apply, _root_.zero_apply,
      _root_.smul_apply, coordCLM2_apply, smul_eq_mul]
    ring
  have hr : HasFDerivAt (fun w : Vec2 => Real.sqrt (1 - (s_min * w 0) ^ 2))
      ((-(s_min * (s_min * u 0) / Real.sqrt (1 - (s_min * u 0) ^ 2))) • coordCLM2 0) u := by
    refine (ht.sqrt hu.ne').congr_fderiv ?_
    ext w
    simp only [_root_.smul_apply, coordCLM2_apply, smul_eq_mul]
    have hr0 : Real.sqrt (1 - (s_min * u 0) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hu).ne'
    field_simp [hr0]
  have hφ : HasFDerivAt (fun w : Vec2 => w 1 / s_max)
      (s_max⁻¹ • coordCLM2 1) u := by
    simpa [div_eq_inv_mul] using hp1.const_mul s_max⁻¹
  have hcos : HasFDerivAt (fun w : Vec2 => Real.cos (w 1 / s_max))
      ((-Real.sin (u 1 / s_max) / s_max) • coordCLM2 1) u := by
    refine ((Real.hasDerivAt_cos (u 1 / s_max)).comp_hasFDerivAt u hφ).congr_fderiv ?_
    ext w
    simp only [_root_.smul_apply, coordCLM2_apply, smul_eq_mul]
    ring
  have hsin : HasFDerivAt (fun w : Vec2 => Real.sin (w 1 / s_max))
      ((Real.cos (u 1 / s_max) / s_max) • coordCLM2 1) u := by
    refine ((Real.hasDerivAt_sin (u 1 / s_max)).comp_hasFDerivAt u hφ).congr_fderiv ?_
    ext w
    simp only [_root_.smul_apply, coordCLM2_apply, smul_eq_mul]
    ring
  have h0 := (hr.mul hcos).smul_const (basisVec3 0)
  have h1 := (hr.mul hsin).smul_const (basisVec3 1)
  have h2 := (hp0.const_mul s_min).smul_const (basisVec3 2)
  refine ((h0.add h1).add h2).congr_fderiv ?_
  ext w i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      _root_.add_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
      coordCLM2_apply, mkCLM2to3_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, vec3Of_zero, vec3Of_one, vec3Of_two, basisVec3_apply] <;>
    norm_num <;> ring

lemma euclideanHausdorffMeasure_sphereBand_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1) :
    let s_min := Real.sqrt (1 - b ^ 2)
    let s_max := Real.sqrt (1 - a ^ 2)
    (μHE[2] : Measure Vec3) {x ∈ Metric.sphere (0 : Vec3) 1 | a ≤ x 2 ∧ x 2 ≤ b} ≤
      ENNReal.ofReal (2 * Real.pi * (b - a) * (s_max / s_min)) := by
  intro s_min s_max
  have hb2 : 0 < 1 - b ^ 2 := by nlinarith
  have ha2 : 0 < 1 - a ^ 2 := by nlinarith
  have hsmin : 0 < s_min := Real.sqrt_pos.mpr hb2
  have hsmax : 0 < s_max := Real.sqrt_pos.mpr ha2
  let R := vec2BoxIcc (a / s_min) (b / s_min) (-Real.pi * s_max) (Real.pi * s_max)
  have hsub : {x ∈ Metric.sphere (0 : Vec3) 1 | a ≤ x 2 ∧ x 2 ≤ b} ⊆
      sphereBandParam s_min s_max '' R := by
    rintro x ⟨hxs, hxa, hxb⟩
    rw [Metric.mem_sphere, dist_zero_right] at hxs
    have hnorm : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 = 1 := by
      have := norm_sq_eq_sum_fin3 x; rw [hxs] at this; linarith
    have hr2 : 0 < 1 - (x 2) ^ 2 := by nlinarith
    let r := Real.sqrt (1 - (x 2) ^ 2)
    have hrpos : 0 < r := Real.sqrt_pos.mpr hr2
    have hcs : (x 0 / r) ^ 2 + (x 1 / r) ^ 2 = 1 := by
      have hrsq : r ^ 2 = 1 - (x 2) ^ 2 := Real.sq_sqrt hr2.le
      have : (x 0 / r) ^ 2 + (x 1 / r) ^ 2 = ((x 0) ^ 2 + (x 1) ^ 2) / r ^ 2 := by ring
      rw [this, hrsq]
      field_simp [hr2.ne']
      linarith
    obtain ⟨φ, ⟨hφ1, hφ2⟩, hcos, hsin⟩ := exists_angle_Icc_neg_pi_pi hcs
    let u : Vec2 := vec2Of (x 2 / s_min) (φ * s_max)
    have hu_0 : u 0 = x 2 / s_min := vec2Of_zero _ _
    have hu_1 : u 1 = φ * s_max := vec2Of_one _ _
    refine ⟨u, ?_, ?_⟩
    · refine ⟨⟨hu_0 ▸ div_le_div_of_nonneg_right hxa hsmin.le,
               hu_0 ▸ div_le_div_of_nonneg_right hxb hsmin.le⟩,
              ⟨by rw [hu_1]; nlinarith, by rw [hu_1]; nlinarith⟩⟩
    · have hu0 : s_min * u 0 = x 2 := by rw [hu_0]; exact mul_div_cancel₀ (x 2) hsmin.ne'
      have hu1 : u 1 / s_max = φ := by rw [hu_1]; exact mul_div_cancel_right₀ φ hsmax.ne'
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, sphereBandParam, hu0, hu1, vec3Of_zero, hcos]
        exact mul_div_cancel₀ (x 0) hrpos.ne'
      · simp only [Fin.mk_one, Fin.isValue, sphereBandParam, hu0, hu1, vec3Of_one, hsin]
        exact mul_div_cancel₀ (x 1) hrpos.ne'
      · simp only [Fin.reduceFinMk, Fin.isValue, sphereBandParam, hu0, vec3Of_two]
  have hlip : LipschitzOnWith 1 (sphereBandParam s_min s_max) R := by
    refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      (fun u hu => ?_) (fun u hu => ?_) (convex_vec2BoxIcc _ _ _ _)
    · have htu : a ≤ s_min * u 0 ∧ s_min * u 0 ≤ b := by
        have h1 := (mul_le_mul_iff_right₀ hsmin).mpr hu.1.1
        have h2 := (mul_le_mul_iff_right₀ hsmin).mpr hu.1.2
        rw [mul_div_cancel₀ _ hsmin.ne'] at h1 h2
        exact ⟨h1, h2⟩
      have hpos : 0 < 1 - (s_min * u 0) ^ 2 := by nlinarith
      exact (hasFDerivAt_sphereBandParam hsmax.ne' hpos).differentiableAt
    · have htu : a ≤ s_min * u 0 ∧ s_min * u 0 ≤ b := by
        have h1 := (mul_le_mul_iff_right₀ hsmin).mpr hu.1.1
        have h2 := (mul_le_mul_iff_right₀ hsmin).mpr hu.1.2
        rw [mul_div_cancel₀ _ hsmin.ne'] at h1 h2
        exact ⟨h1, h2⟩
      have hpos : 0 < 1 - (s_min * u 0) ^ 2 := by nlinarith
      have hdf := hasFDerivAt_sphereBandParam hsmax.ne' hpos
      rw [hdf.fderiv]
      apply opNorm_mkCLM2to3_le_one
      · rw [inner_vec3_eq]
        simp only [vec3Of_zero, vec3Of_one, vec3Of_two]
        ring
      · have hcs := Real.cos_sq_add_sin_sq (u 1 / s_max)
        have hsq : ‖vec3Of (-(s_min * (s_min * u 0) / Real.sqrt (1 - (s_min * u 0) ^ 2)) *
                              Real.cos (u 1 / s_max))
                           (-(s_min * (s_min * u 0) / Real.sqrt (1 - (s_min * u 0) ^ 2)) *
                              Real.sin (u 1 / s_max)) s_min‖ ^ 2 ≤ 1 := by
          rw [norm_sq_eq_sum_fin3]
          simp only [vec3Of_zero, vec3Of_one, vec3Of_two]
          have hrsq : Real.sqrt (1 - (s_min * u 0) ^ 2) ^ 2 = 1 - (s_min * u 0) ^ 2 :=
            Real.sq_sqrt hpos.le
          have hsmin_sq : s_min ^ 2 = 1 - b ^ 2 := Real.sq_sqrt hb2.le
          have hcalc :
              (-(s_min * (s_min * u 0) / Real.sqrt (1 - (s_min * u 0) ^ 2)) *
                Real.cos (u 1 / s_max)) ^ 2 +
              (-(s_min * (s_min * u 0) / Real.sqrt (1 - (s_min * u 0) ^ 2)) *
                Real.sin (u 1 / s_max)) ^ 2 + s_min ^ 2
              = s_min ^ 2 / (1 - (s_min * u 0) ^ 2) := by
            have h1 : (-(s_min * (s_min * u 0) / Real.sqrt (1 - (s_min * u 0) ^ 2)) *
                Real.cos (u 1 / s_max)) ^ 2 +
              (-(s_min * (s_min * u 0) / Real.sqrt (1 - (s_min * u 0) ^ 2)) *
                Real.sin (u 1 / s_max)) ^ 2 =
              (s_min * (s_min * u 0)) ^ 2 / (Real.sqrt (1 - (s_min * u 0) ^ 2) ^ 2) *
                (Real.cos (u 1 / s_max) ^ 2 + Real.sin (u 1 / s_max) ^ 2) := by ring
            rw [h1, hrsq, hcs, mul_one, div_add' _ _ _ hpos.ne']
            congr 1; ring
          rw [hcalc, div_le_one hpos, hsmin_sq]
          nlinarith
        nlinarith [norm_nonneg (vec3Of
          (-(s_min * (s_min * u 0) / Real.sqrt (1 - (s_min * u 0) ^ 2)) *
            Real.cos (u 1 / s_max))
          (-(s_min * (s_min * u 0) / Real.sqrt (1 - (s_min * u 0) ^ 2)) *
            Real.sin (u 1 / s_max)) s_min)]
      · have hcs := Real.cos_sq_add_sin_sq (u 1 / s_max)
        have hsq : ‖vec3Of (-(Real.sqrt (1 - (s_min * u 0) ^ 2) / s_max) *
                              Real.sin (u 1 / s_max))
                           ((Real.sqrt (1 - (s_min * u 0) ^ 2) / s_max) *
                              Real.cos (u 1 / s_max)) 0‖ ^ 2 ≤ 1 := by
          rw [norm_sq_eq_sum_fin3]
          simp only [vec3Of_zero, vec3Of_one, vec3Of_two]
          have hrsq : Real.sqrt (1 - (s_min * u 0) ^ 2) ^ 2 = 1 - (s_min * u 0) ^ 2 :=
            Real.sq_sqrt hpos.le
          have hsmax_sq : s_max ^ 2 = 1 - a ^ 2 := Real.sq_sqrt ha2.le
          have hcalc :
              (-(Real.sqrt (1 - (s_min * u 0) ^ 2) / s_max) * Real.sin (u 1 / s_max)) ^ 2 +
              ((Real.sqrt (1 - (s_min * u 0) ^ 2) / s_max) * Real.cos (u 1 / s_max)) ^ 2 + 0 ^ 2 =
              (1 - (s_min * u 0) ^ 2) / s_max ^ 2 := by
            have h1 :
                (-(Real.sqrt (1 - (s_min * u 0) ^ 2) / s_max) * Real.sin (u 1 / s_max)) ^ 2 +
                ((Real.sqrt (1 - (s_min * u 0) ^ 2) / s_max) * Real.cos (u 1 / s_max)) ^ 2 + 0 ^ 2 =
                (Real.sqrt (1 - (s_min * u 0) ^ 2) ^ 2 / s_max ^ 2) *
                  (Real.cos (u 1 / s_max) ^ 2 + Real.sin (u 1 / s_max) ^ 2) := by ring
            rw [h1, hrsq, hcs, mul_one]
          rw [hcalc, div_le_one (sq_pos_of_pos hsmax), hsmax_sq]
          nlinarith
        nlinarith [norm_nonneg (vec3Of
          (-(Real.sqrt (1 - (s_min * u 0) ^ 2) / s_max) * Real.sin (u 1 / s_max))
          ((Real.sqrt (1 - (s_min * u 0) ^ 2) / s_max) * Real.cos (u 1 / s_max)) 0)]
  calc (μHE[2] : Measure Vec3) {x ∈ Metric.sphere (0 : Vec3) 1 | a ≤ x 2 ∧ x 2 ≤ b}
      ≤ (μHE[2] : Measure Vec3) (sphereBandParam s_min s_max '' R) := measure_mono hsub
    _ ≤ (1 : ℝ≥0∞) ^ 2 * (μHE[2] : Measure Vec2) R :=
        hlip.euclideanHausdorffMeasure_image_le 2
    _ = ENNReal.ofReal ((b / s_min - a / s_min) * (Real.pi * s_max - (-Real.pi * s_max))) := by
        rw [one_pow, one_mul]
        exact euclideanHausdorffMeasure_vec2BoxIcc
          (div_le_div_of_nonneg_right hab hsmin.le) (by nlinarith [Real.pi_pos])
    _ = ENNReal.ofReal (2 * Real.pi * (b - a) * (s_max / s_min)) := by
        congr 1; ring

lemma euclideanHausdorffMeasure_northBand_le {L : ℝ} (hL0 : 0 < L) (hL1 : L < 1) :
    (μHE[2] : Measure Vec3) {x ∈ Metric.sphere (0 : Vec3) 1 | 0 ≤ x 2 ∧ x 2 ≤ L} ≤
      ENNReal.ofReal (2 * Real.pi * L) := by
  have h1L2 : 0 < 1 - L ^ 2 := by nlinarith
  have hsL : 0 < Real.sqrt (1 - L ^ 2) := Real.sqrt_pos.mpr h1L2
  suffices hN : ∀ N : ℕ, 1 ≤ N →
      (μHE[2] : Measure Vec3) {x ∈ Metric.sphere (0 : Vec3) 1 | 0 ≤ x 2 ∧ x 2 ≤ L} ≤
        ENNReal.ofReal (2 * Real.pi * (L + L / ((N : ℝ) * Real.sqrt (1 - L ^ 2)))) by
    have ht : Tendsto (fun N : ℕ =>
        2 * Real.pi * (L + L / (((N + 1 : ℕ) : ℝ) * Real.sqrt (1 - L ^ 2))))
        atTop (𝓝 (2 * Real.pi * (L + 0))) := by
      refine Tendsto.const_mul _ (tendsto_const_nhds.add ?_)
      have hden : Tendsto (fun N : ℕ => ((N + 1 : ℕ) : ℝ) * Real.sqrt (1 - L ^ 2))
          atTop atTop :=
        Filter.Tendsto.atTop_mul_const hsL
          ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1))
      exact tendsto_const_nhds.div_atTop hden
    rw [add_zero] at ht
    exact ge_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp ht)
      (fun N => hN (N + 1) (by omega))
  intro N hN1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let h : ℝ := L / N
  have hhpos : 0 < h := div_pos hL0 hNpos
  let B : ℕ → Set Vec3 := fun k =>
    {x ∈ Metric.sphere (0 : Vec3) 1 | (k : ℝ) * h ≤ x 2 ∧ x 2 ≤ ((k + 1 : ℕ) : ℝ) * h}
  have hcov : {x ∈ Metric.sphere (0 : Vec3) 1 | 0 ≤ x 2 ∧ x 2 ≤ L} ⊆
      ⋃ k ∈ Finset.range N, B k := by
    rintro x ⟨hxs, hx0, hxL⟩
    rw [Set.mem_iUnion₂]
    by_cases hxEq : x 2 = L
    · refine ⟨N - 1, Finset.mem_range.mpr (by omega), hxs, ?_, ?_⟩
      · rw [hxEq, Nat.cast_sub hN1, Nat.cast_one]
        have : ((N : ℝ) - 1) * h = L - h := by
          dsimp [h]; field_simp [hNpos.ne']
        linarith
      · rw [hxEq, Nat.sub_add_cancel hN1]
        have : (N : ℝ) * h = L := mul_div_cancel₀ L hNpos.ne'
        linarith
    · have hxlt : x 2 < L := lt_of_le_of_ne hxL hxEq
      let k : ℕ := ⌊x 2 / h⌋₊
      have hk_lt : k < N := by
        dsimp [k]
        rw [Nat.floor_lt (div_nonneg hx0 hhpos.le)]
        calc x 2 / h < L / h := div_lt_div_of_pos_right hxlt hhpos
          _ = N := by dsimp [h]; field_simp [hL0.ne', hNpos.ne']
      refine ⟨k, Finset.mem_range.mpr hk_lt, hxs, ?_, ?_⟩
      · exact (le_div_iff₀ hhpos).mp (Nat.floor_le (div_nonneg hx0 hhpos.le))
      · refine (div_le_iff₀ hhpos).mp ?_
        push_cast
        exact le_of_lt (Nat.lt_floor_add_one (x 2 / h))
  let s : ℕ → ℝ := fun k => Real.sqrt (1 - ((k : ℝ) * h) ^ 2)
  have hband : ∀ k ∈ Finset.range N,
      (μHE[2] : Measure Vec3) (B k) ≤
        ENNReal.ofReal (2 * Real.pi * h * (s k / s (k + 1))) := by
    intro k hk
    rw [Finset.mem_range] at hk
    have ha : 0 ≤ (k : ℝ) * h := mul_nonneg (Nat.cast_nonneg k) hhpos.le
    have hab : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by
      push_cast; nlinarith
    have hb : ((k + 1 : ℕ) : ℝ) * h < 1 := by
      have hk1 : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk
      calc ((k + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h :=
            mul_le_mul_of_nonneg_right hk1 hhpos.le
        _ = L := mul_div_cancel₀ L hNpos.ne'
        _ < 1 := hL1
    have hle := euclideanHausdorffMeasure_sphereBand_le ha hab hb
    exact hle.trans_eq (by
      dsimp [s]
      congr 1
      push_cast
      ring)
  calc (μHE[2] : Measure Vec3) {x ∈ Metric.sphere (0 : Vec3) 1 | 0 ≤ x 2 ∧ x 2 ≤ L}
      ≤ (μHE[2] : Measure Vec3) (⋃ k ∈ Finset.range N, B k) := measure_mono hcov
    _ ≤ ∑ k ∈ Finset.range N, (μHE[2] : Measure Vec3) (B k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal (2 * Real.pi * h * (s k / s (k + 1))) :=
        Finset.sum_le_sum hband
    _ = ENNReal.ofReal (∑ k ∈ Finset.range N, 2 * Real.pi * h * (s k / s (k + 1))) := by
        rw [ENNReal.ofReal_sum_of_nonneg]
        intro k _
        have : 0 ≤ s k := Real.sqrt_nonneg _
        have : 0 ≤ s (k + 1) := Real.sqrt_nonneg _
        positivity
    _ ≤ ENNReal.ofReal (2 * Real.pi * (L + L / ((N : ℝ) * Real.sqrt (1 - L ^ 2)))) := by
        apply ENNReal.ofReal_le_ofReal
        have hterm : ∀ k ∈ Finset.range N,
            s k / s (k + 1) ≤ 1 + (s k - s (k + 1)) / Real.sqrt (1 - L ^ 2) := by
          intro k hk
          rw [Finset.mem_range] at hk
          have hk1 : ((k + 1 : ℕ) : ℝ) * h ≤ L := by
            have : ((k + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hk
            calc ((k + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right this hhpos.le
              _ = L := mul_div_cancel₀ L hNpos.ne'
          have hsk1_ge : Real.sqrt (1 - L ^ 2) ≤ s (k + 1) := by
            apply Real.sqrt_le_sqrt
            have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * h := by positivity
            nlinarith
          have hsk1_pos : 0 < s (k + 1) := lt_of_lt_of_le hsL hsk1_ge
          have hsk_ge : s (k + 1) ≤ s k := by
            apply Real.sqrt_le_sqrt
            have hnn : 0 ≤ (k : ℝ) * h := by positivity
            have hle1 : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h := by push_cast; linarith
            nlinarith
          have h1 : s k / s (k + 1) = 1 + (s k - s (k + 1)) / s (k + 1) := by
            field_simp [hsk1_pos.ne']; ring
          rw [h1]
          have hsnn : 0 ≤ s k - s (k + 1) := sub_nonneg.mpr hsk_ge
          gcongr
        have hsum_le :
            ∑ k ∈ Finset.range N, 2 * Real.pi * h * (s k / s (k + 1)) ≤
              ∑ k ∈ Finset.range N,
                2 * Real.pi * h * (1 + (s k - s (k + 1)) / Real.sqrt (1 - L ^ 2)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact mul_le_mul_of_nonneg_left (hterm k hk) (by positivity)
        have htele :
            ∑ k ∈ Finset.range N, (s k - s (k + 1)) = s 0 - s N := by
          simpa using (Finset.sum_range_sub' s N)
        have hs0 : s 0 = 1 := by simp [s]
        have hsN : s N = Real.sqrt (1 - L ^ 2) := by
          dsimp [s]
          rw [mul_div_cancel₀ L hNpos.ne']
        have hsum_eq :
            ∑ k ∈ Finset.range N,
              2 * Real.pi * h * (1 + (s k - s (k + 1)) / Real.sqrt (1 - L ^ 2)) =
              2 * Real.pi * ((N : ℝ) * h + h * ((s 0 - s N) / Real.sqrt (1 - L ^ 2))) := by
          have : ∑ k ∈ Finset.range N,
              2 * Real.pi * h * (1 + (s k - s (k + 1)) / Real.sqrt (1 - L ^ 2)) =
              (∑ _k ∈ Finset.range N, 2 * Real.pi * h) +
              (2 * Real.pi * h / Real.sqrt (1 - L ^ 2)) *
                (∑ k ∈ Finset.range N, (s k - s (k + 1))) := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
          rw [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul, htele]
          ring
        rw [hsum_eq, mul_div_cancel₀ L hNpos.ne', hs0, hsN] at hsum_le
        have hbound : 1 - Real.sqrt (1 - L ^ 2) ≤ 1 := by linarith [ hsL ]
        have hh_eq : h / Real.sqrt (1 - L ^ 2) = L / ((N : ℝ) * Real.sqrt (1 - L ^ 2)) := by
          dsimp [h]; rw [div_div]
        have hmul_le :
            h * ((1 - Real.sqrt (1 - L ^ 2)) / Real.sqrt (1 - L ^ 2)) ≤
              L / ((N : ℝ) * Real.sqrt (1 - L ^ 2)) := by
          calc h * ((1 - Real.sqrt (1 - L ^ 2)) / Real.sqrt (1 - L ^ 2))
              ≤ h * (1 / Real.sqrt (1 - L ^ 2)) := by
                gcongr
            _ = h / Real.sqrt (1 - L ^ 2) := by ring
            _ = L / ((N : ℝ) * Real.sqrt (1 - L ^ 2)) := hh_eq
        nlinarith [Real.pi_pos]

lemma euclideanHausdorffMeasure_unitSphere3_le :
    (μHE[2] : Measure Vec3) (Metric.sphere (0 : Vec3) 1) ≤ ENNReal.ofReal (4 * Real.pi) := by
  suffices hδ : ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 →
      (μHE[2] : Measure Vec3) (Metric.sphere (0 : Vec3) 1) ≤
        ENNReal.ofReal (4 * Real.pi * (1 - δ) +
          8 * Real.pi * Real.sqrt (2 * δ) / Real.sqrt (1 - 2 * δ)) by
    have ht : Tendsto (fun n : ℕ =>
        4 * Real.pi * (1 - (1 / ((n : ℝ) + 4))) +
          8 * Real.pi * Real.sqrt (2 * (1 / ((n : ℝ) + 4))) /
            Real.sqrt (1 - 2 * (1 / ((n : ℝ) + 4))))
        atTop (𝓝 (4 * Real.pi * (1 - 0) + 8 * Real.pi * Real.sqrt (2 * 0) / Real.sqrt (1 - 2 * 0))) := by
      have hd : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 4)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 4) atTop atTop :=
          Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop h1
      refine Tendsto.add (Tendsto.const_mul _ (tendsto_const_nhds.sub hd)) ?_
      refine Tendsto.div (Tendsto.const_mul _ ((Real.continuous_sqrt.tendsto _).comp (hd.const_mul 2)))
        ((Real.continuous_sqrt.tendsto _).comp (tendsto_const_nhds.sub (hd.const_mul 2))) ?_
      norm_num
    have hlim : 4 * Real.pi * (1 - 0) + 8 * Real.pi * Real.sqrt (2 * 0) / Real.sqrt (1 - 2 * 0) =
        4 * Real.pi := by simp
    rw [hlim] at ht
    refine ge_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp ht) fun n => ?_
    have hn1 : 0 < 1 / ((n : ℝ) + 4) := by positivity
    have hn2 : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact hδ _ hn1 hn2
  intro δ hδ0 hδ1
  let L : ℝ := 1 - δ
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hL1 : L < 1 := by dsimp [L]; linarith
  let r : ℝ := Real.sqrt (2 * δ)
  have hr0 : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr1 : r < 1 := by
    have : r ^ 2 < 1 ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]
      linarith
    nlinarith [hr0]
  let S_pos := {x ∈ Metric.sphere (0 : Vec3) 1 | 0 ≤ x 2 ∧ x 2 ≤ L}
  let S_neg := {x ∈ Metric.sphere (0 : Vec3) 1 | -L ≤ x 2 ∧ x 2 ≤ 0}
  let S_cap := {x ∈ Metric.sphere (0 : Vec3) 1 | L ≤ |x 2|}
  have hcov : Metric.sphere (0 : Vec3) 1 ⊆ S_pos ∪ S_neg ∪ S_cap := by
    intro x hxs
    by_cases hcap : L ≤ |x 2|
    · exact Or.inr ⟨hxs, hcap⟩
    · push Not at hcap
      rw [abs_lt] at hcap
      rcases le_total 0 (x 2) with hx0 | hx0
      · exact Or.inl (Or.inl ⟨hxs, hx0, hcap.2.le⟩)
      · exact Or.inl (Or.inr ⟨hxs, hcap.1.le, hx0⟩)
  have hpos_le : (μHE[2] : Measure Vec3) S_pos ≤ ENNReal.ofReal (2 * Real.pi * L) :=
    euclideanHausdorffMeasure_northBand_le hL0 hL1
  have hneg_eq : S_neg = reflectZIsometry3 '' S_pos := by
    ext x
    constructor
    · rintro ⟨hxs, hx1, hx2⟩
      refine ⟨reflectZIsometry3 x, ⟨?_, by simp [reflectZIsometry3]; linarith,
        by simp [reflectZIsometry3]; linarith⟩, reflectZIsometry3.left_inv x⟩
      rw [Metric.mem_sphere, dist_zero_right] at hxs ⊢
      have := reflectZIsometry3.isometry.dist_eq x 0
      have h0 : reflectZIsometry3 0 = 0 := by ext i; fin_cases i <;> simp [reflectZIsometry3]
      rw [h0, dist_zero_right, dist_zero_right] at this
      rw [this, hxs]
    · rintro ⟨y, ⟨hys, hy1, hy2⟩, rfl⟩
      refine ⟨?_, by simp [reflectZIsometry3]; linarith, by simp [reflectZIsometry3]; linarith⟩
      rw [Metric.mem_sphere, dist_zero_right] at hys ⊢
      have := reflectZIsometry3.isometry.dist_eq y 0
      have h0 : reflectZIsometry3 0 = 0 := by ext i; fin_cases i <;> simp [reflectZIsometry3]
      rw [h0, dist_zero_right, dist_zero_right] at this
      rw [this, hys]
  have hneg_le : (μHE[2] : Measure Vec3) S_neg ≤ ENNReal.ofReal (2 * Real.pi * L) := by
    rw [hneg_eq, reflectZIsometry3.isometry.euclideanHausdorffMeasure_image]
    exact hpos_le
  let C_pos := {y ∈ Metric.sphere (0 : Vec3) 1 | 0 ≤ y 2 ∧ y 2 ≤ r}
  let C_neg := {y ∈ Metric.sphere (0 : Vec3) 1 | -r ≤ y 2 ∧ y 2 ≤ 0}
  have hcap_sub : swapXZIsometry3 '' S_cap ⊆ C_pos ∪ C_neg := by
    rintro _ ⟨x, ⟨hxs, hxcap⟩, rfl⟩
    have hys : swapXZIsometry3 x ∈ Metric.sphere (0 : Vec3) 1 := by
      rw [Metric.mem_sphere, dist_zero_right] at hxs ⊢
      have := swapXZIsometry3.isometry.dist_eq x 0
      have h0 : swapXZIsometry3 0 = 0 := by ext i; fin_cases i <;> simp [swapXZIsometry3]
      rw [h0, dist_zero_right, dist_zero_right] at this
      rw [this, hxs]
    rw [Metric.mem_sphere, dist_zero_right] at hxs
    have hnorm : (x 0) ^ 2 + (x 1) ^ 2 + (x 2) ^ 2 = 1 := by
      have := norm_sq_eq_sum_fin3 x; rw [hxs] at this; linarith
    have hx2_sq : L ^ 2 ≤ (x 2) ^ 2 := by
      have := sq_le_sq.mpr (show |L| ≤ |x 2| by rwa [abs_of_pos hL0])
      exact this
    have hx0_sq : (x 0) ^ 2 ≤ r ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]
      dsimp [L] at hx2_sq
      nlinarith [sq_nonneg (x 1), sq_nonneg δ]
    have hx0_abs : -r ≤ x 0 ∧ x 0 ≤ r := abs_le_of_sq_le_sq' hx0_sq hr0.le
    rcases le_total 0 (x 0) with h0 | h0
    · exact Or.inl ⟨hys, by simp [swapXZIsometry3, h0], by simp [swapXZIsometry3, hx0_abs.2]⟩
    · exact Or.inr ⟨hys, by simp [swapXZIsometry3, hx0_abs.1], by simp [swapXZIsometry3, h0]⟩
  have hCpos_le : (μHE[2] : Measure Vec3) C_pos ≤
      ENNReal.ofReal (2 * Real.pi * r * (1 / Real.sqrt (1 - r ^ 2))) := by
    have h1 := euclideanHausdorffMeasure_sphereBand_le (le_refl 0) hr0.le hr1
    refine h1.trans_eq ?_
    congr 1
    simp
  have hCneg_eq : C_neg = reflectZIsometry3 '' C_pos := by
    ext x
    constructor
    · rintro ⟨hxs, hx1, hx2⟩
      refine ⟨reflectZIsometry3 x, ⟨?_, by simp [reflectZIsometry3]; linarith,
        by simp [reflectZIsometry3]; linarith⟩, reflectZIsometry3.left_inv x⟩
      rw [Metric.mem_sphere, dist_zero_right] at hxs ⊢
      have := reflectZIsometry3.isometry.dist_eq x 0
      have h0 : reflectZIsometry3 0 = 0 := by ext i; fin_cases i <;> simp [reflectZIsometry3]
      rw [h0, dist_zero_right, dist_zero_right] at this
      rw [this, hxs]
    · rintro ⟨y, ⟨hys, hy1, hy2⟩, rfl⟩
      refine ⟨?_, by simp [reflectZIsometry3]; linarith, by simp [reflectZIsometry3]; linarith⟩
      rw [Metric.mem_sphere, dist_zero_right] at hys ⊢
      have := reflectZIsometry3.isometry.dist_eq y 0
      have h0 : reflectZIsometry3 0 = 0 := by ext i; fin_cases i <;> simp [reflectZIsometry3]
      rw [h0, dist_zero_right, dist_zero_right] at this
      rw [this, hys]
  have hcap_le : (μHE[2] : Measure Vec3) S_cap ≤
      ENNReal.ofReal (4 * Real.pi * r / Real.sqrt (1 - 2 * δ)) := by
    rw [← swapXZIsometry3.isometry.euclideanHausdorffMeasure_image]
    calc (μHE[2] : Measure Vec3) (swapXZIsometry3 '' S_cap)
        ≤ (μHE[2] : Measure Vec3) (C_pos ∪ C_neg) := measure_mono hcap_sub
      _ ≤ (μHE[2] : Measure Vec3) C_pos + (μHE[2] : Measure Vec3) C_neg := measure_union_le _ _
      _ = (μHE[2] : Measure Vec3) C_pos + (μHE[2] : Measure Vec3) C_pos := by
          rw [hCneg_eq, reflectZIsometry3.isometry.euclideanHausdorffMeasure_image]
      _ ≤ ENNReal.ofReal (2 * Real.pi * r * (1 / Real.sqrt (1 - r ^ 2))) +
          ENNReal.ofReal (2 * Real.pi * r * (1 / Real.sqrt (1 - r ^ 2))) := add_le_add hCpos_le hCpos_le
      _ = ENNReal.ofReal (4 * Real.pi * r / Real.sqrt (1 - 2 * δ)) := by
          have hr2_eq : r ^ 2 = 2 * δ := Real.sq_sqrt (by linarith)
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), hr2_eq]
          congr 1; ring
  calc (μHE[2] : Measure Vec3) (Metric.sphere (0 : Vec3) 1)
      ≤ (μHE[2] : Measure Vec3) (S_pos ∪ S_neg ∪ S_cap) := measure_mono hcov
    _ ≤ (μHE[2] : Measure Vec3) (S_pos ∪ S_neg) + (μHE[2] : Measure Vec3) S_cap :=
        measure_union_le _ _
    _ ≤ (μHE[2] : Measure Vec3) S_pos + (μHE[2] : Measure Vec3) S_neg +
        (μHE[2] : Measure Vec3) S_cap := by
        gcongr; exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * Real.pi * L) + ENNReal.ofReal (2 * Real.pi * L) +
        ENNReal.ofReal (4 * Real.pi * r / Real.sqrt (1 - 2 * δ)) :=
        add_le_add (add_le_add hpos_le hneg_le) hcap_le
    _ ≤ ENNReal.ofReal (4 * Real.pi * (1 - δ) +
          8 * Real.pi * Real.sqrt (2 * δ) / Real.sqrt (1 - 2 * δ)) := by
        have hpos1 : 0 ≤ 2 * Real.pi * L := by positivity
        have hpos2 : 0 ≤ 4 * Real.pi * r / Real.sqrt (1 - 2 * δ) := by positivity
        rw [← ENNReal.ofReal_add hpos1 hpos1, ← ENNReal.ofReal_add (by positivity) hpos2]
        apply ENNReal.ofReal_le_ofReal
        have hterm : 4 * Real.pi * r / Real.sqrt (1 - 2 * δ) ≤
            8 * Real.pi * r / Real.sqrt (1 - 2 * δ) := by
          gcongr; norm_num
        dsimp [L, r] at hterm ⊢
        linarith

/-! ### 4. Lower bound `ENNReal.ofReal (4 * π) ≤ μHE[2] (Metric.sphere 0 1)` and sphere formula -/

def sphereChartInv (C₁ C₂ : ℝ) (z : Vec3) : Vec2 :=
  vec2Of (C₁⁻¹ * (z 2 / ‖z‖)) (C₂⁻¹ * Real.arctan (z 1 / z 0))

lemma hasFDerivAt_norm_vec3 {z : Vec3} (hz : z ≠ 0) :
    HasFDerivAt (fun w : Vec3 => ‖w‖) (innerSL ℝ (‖z‖⁻¹ • z)) z := by
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hfn : (fun w : Vec3 => ‖w‖) =
      fun w : Vec3 => Real.sqrt ((w 0) ^ 2 + (w 1) ^ 2 + (w 2) ^ 2) := by
    ext w
    rw [← norm_sq_eq_sum_fin3, Real.sqrt_sq (norm_nonneg w)]
  rw [hfn]
  have hd0 : HasFDerivAt (fun w : Vec3 => (w 0) ^ 2) ((2 * z 0) • coordCLM3 0) z := by
    simpa [two_mul, smul_smul, mul_comm] using (hasFDerivAt_coord3 0 z).pow 2
  have hd1 : HasFDerivAt (fun w : Vec3 => (w 1) ^ 2) ((2 * z 1) • coordCLM3 1) z := by
    simpa [two_mul, smul_smul, mul_comm] using (hasFDerivAt_coord3 1 z).pow 2
  have hd2 : HasFDerivAt (fun w : Vec3 => (w 2) ^ 2) ((2 * z 2) • coordCLM3 2) z := by
    simpa [two_mul, smul_smul, mul_comm] using (hasFDerivAt_coord3 2 z).pow 2
  have hsum_pos : 0 < (z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2 := by
    rw [← norm_sq_eq_sum_fin3]; positivity
  refine (((hd0.add hd1).add hd2).sqrt hsum_pos.ne').congr_fderiv ?_
  ext v
  have hsqrt : Real.sqrt ((z 0) ^ 2 + (z 1) ^ 2 + (z 2) ^ 2) = ‖z‖ := by
    rw [← norm_sq_eq_sum_fin3, Real.sqrt_sq (norm_nonneg z)]
  have hc0 : coordCLM3 0 v = v 0 := rfl
  have hc1 : coordCLM3 1 v = v 1 := rfl
  have hc2 : coordCLM3 2 v = v 2 := rfl
  simp only [_root_.smul_apply, _root_.add_apply, Pi.add_apply, smul_eq_mul, hsqrt,
    innerSL_apply_apply, real_inner_smul_left, inner_vec3_eq, hc0, hc1, hc2]
  field_simp [hpos.ne']

lemma hasFDerivAt_mul_vec3 {f g : Vec3 → ℝ} {f' g' : Vec3 →L[ℝ] ℝ} {z : Vec3}
    (hf : HasFDerivAt f f' z) (hg : HasFDerivAt g g' z) :
    HasFDerivAt (fun w : Vec3 => f w * g w) (f z • g' + g z • f') z :=
  hf.mul hg

lemma hasFDerivAt_const_mul_vec3 {f : Vec3 → ℝ} {f' : Vec3 →L[ℝ] ℝ} {z : Vec3}
    (c : ℝ) (hf : HasFDerivAt f f' z) :
    HasFDerivAt (fun w : Vec3 => c * f w) (c • f') z := by
  simpa using hasFDerivAt_mul_vec3 (hasFDerivAt_const (E := Vec3) (𝕜 := ℝ) c z) hf

lemma hasFDerivAt_smul_vec2 {f : Vec3 → ℝ} {f' : Vec3 →L[ℝ] ℝ} {z : Vec3}
    (hf : HasFDerivAt f f' z) (v : Vec2) :
    HasFDerivAt (fun w : Vec3 => f w • v) (f'.smulRight v) z :=
  hf.smul_const v

lemma hasFDerivAt_sphereChartInv {C₁ C₂ : ℝ} {z : Vec3} (hz : z ≠ 0) (hz0 : z 0 ≠ 0) :
    HasFDerivAt (sphereChartInv C₁ C₂)
      (mkCLM3to2
        ((C₁ * ‖z‖ ^ 3)⁻¹ • vec3Of (-(z 2 * z 0)) (-(z 2 * z 1)) ((z 0) ^ 2 + (z 1) ^ 2))
        ((C₂ * ((z 0) ^ 2 + (z 1) ^ 2))⁻¹ • vec3Of (-(z 1)) (z 0) 0)) z := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hxy_pos : 0 < (z 0) ^ 2 + (z 1) ^ 2 := by positivity
  have hdiv1 : HasFDerivAt (fun w : Vec3 => C₁⁻¹ * (w 2 / ‖w‖))
      (innerSL ℝ ((C₁ * ‖z‖ ^ 3)⁻¹ •
        vec3Of (-(z 2 * z 0)) (-(z 2 * z 1)) ((z 0) ^ 2 + (z 1) ^ 2))) z := by
    have hinv_n : HasFDerivAt (fun w : Vec3 => ‖w‖⁻¹)
        ((-(‖z‖ ^ 2)⁻¹) • innerSL ℝ (‖z‖⁻¹ • z)) z :=
      (hasDerivAt_inv hnorm_pos.ne').comp_hasFDerivAt z (hasFDerivAt_norm_vec3 hz)
    have hc2_fd : HasFDerivAt (fun w : Vec3 => (w 2 : ℝ)) (coordCLM3 2) z :=
      (coordCLM3 2).hasFDerivAt
    have hprod := hasFDerivAt_mul_vec3 hc2_fd hinv_n
    have hprod0 := hasFDerivAt_const_mul_vec3 C₁⁻¹ hprod
    have hfn1 : (fun w : Vec3 => C₁⁻¹ * (w 2 / ‖w‖)) = fun w : Vec3 => C₁⁻¹ * (w 2 * ‖w‖⁻¹) := by
      ext w; simp [div_eq_mul_inv]
    rw [hfn1]
    refine hprod0.congr_fderiv ?_
    ext v
    have hnsq := norm_sq_eq_sum_fin3 z
    have hc2 : coordCLM3 2 v = v 2 := rfl
    simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul, innerSL_apply_apply,
      real_inner_smul_left, inner_vec3_eq, vec3Of_zero, vec3Of_one, vec3Of_two, hc2]
    by_cases hC1 : C₁ = 0
    · simp [hC1]
    · field_simp [hC1, hnorm_pos.ne']
      linear_combination v 2 * hnsq
  have hdiv2 : HasFDerivAt (fun w : Vec3 => C₂⁻¹ * Real.arctan (w 1 / w 0))
      (innerSL ℝ ((C₂ * ((z 0) ^ 2 + (z 1) ^ 2))⁻¹ • vec3Of (-(z 1)) (z 0) 0)) z := by
    have hc0_fd : HasFDerivAt (fun w : Vec3 => (w 0 : ℝ)) (coordCLM3 0) z :=
      (coordCLM3 0).hasFDerivAt
    have hc1_fd : HasFDerivAt (fun w : Vec3 => (w 1 : ℝ)) (coordCLM3 1) z :=
      (coordCLM3 1).hasFDerivAt
    have hinv0 : HasFDerivAt (fun w : Vec3 => (w 0)⁻¹)
        ((-(z 0 ^ 2)⁻¹) • coordCLM3 0) z :=
      (hasDerivAt_inv hz0).comp_hasFDerivAt z hc0_fd
    have hq0 := hasFDerivAt_mul_vec3 hc1_fd hinv0
    have hfn2 : (fun w : Vec3 => C₂⁻¹ * Real.arctan (w 1 / w 0)) =
        fun w : Vec3 => C₂⁻¹ * Real.arctan (w 1 * (w 0)⁻¹) := by
      ext w; simp [div_eq_mul_inv]
    rw [hfn2]
    have ha0 := (Real.hasDerivAt_arctan (z 1 * (z 0)⁻¹)).comp_hasFDerivAt z hq0
    have ha := hasFDerivAt_const_mul_vec3 C₂⁻¹ ha0
    refine ha.congr_fderiv ?_
    ext v
    have hc0 : coordCLM3 0 v = v 0 := rfl
    have hc1 : coordCLM3 1 v = v 1 := rfl
    simp only [_root_.smul_apply, _root_.add_apply, smul_eq_mul, innerSL_apply_apply,
      real_inner_smul_left, inner_vec3_eq, vec3Of_zero, vec3Of_one, vec3Of_two, hc0, hc1,
      zero_mul]
    by_cases hC2 : C₂ = 0
    · simp [hC2]
    · field_simp [hC2, hz0, hxy_pos.ne']
      ring
  have he0 := hasFDerivAt_smul_vec2 hdiv1 (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have he1 := hasFDerivAt_smul_vec2 hdiv2 (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  exact he0.add he1

def basePatch3 (t₁ t₂ δ : ℝ) : Set Vec3 :=
  Metric.sphere (0 : Vec3) 1 ∩
    {x : Vec3 | t₁ < x 2 ∧ x 2 < t₂ ∧ 0 < x 0 ∧
      -δ < Real.arctan (x 1 / x 0) ∧ Real.arctan (x 1 / x 0) < δ}

def rotPatch3 (t₁ t₂ φ₀ δ : ℝ) : Set Vec3 :=
  rotZIsometry3 φ₀ '' basePatch3 t₁ t₂ δ

lemma measurableSet_basePatch3 (t₁ t₂ δ : ℝ) : MeasurableSet (basePatch3 t₁ t₂ δ) := by
  have hm0 : Measurable (fun x : Vec3 => x 0) := (coordCLM3 0).continuous.measurable
  have hm1 : Measurable (fun x : Vec3 => x 1) := (coordCLM3 1).continuous.measurable
  have hm2 : Measurable (fun x : Vec3 => x 2) := (coordCLM3 2).continuous.measurable
  have hma : Measurable (fun x : Vec3 => Real.arctan (x 1 / x 0)) :=
    Real.continuous_arctan.measurable.comp (hm1.div hm0)
  refine isClosed_sphere.measurableSet.inter ?_
  exact (measurableSet_Ioi.preimage hm2).inter <|
    (measurableSet_Iio.preimage hm2).inter <|
    (measurableSet_Ioi.preimage hm0).inter <|
    (measurableSet_Ioi.preimage hma).inter <|
    (measurableSet_Iio.preimage hma)

lemma measurableSet_rotPatch3 (t₁ t₂ φ₀ δ : ℝ) : MeasurableSet (rotPatch3 t₁ t₂ φ₀ δ) :=
  (rotZIsometry3 φ₀).toHomeomorph.measurableEmbedding.measurableSet_image.mpr
    (measurableSet_basePatch3 t₁ t₂ δ)

lemma sq_le_iff_le_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (abs_le_of_sq_le_sq' h hb).2

lemma sq_lt_iff_lt_of_nonneg {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 < b ^ 2) : a < b :=
  (abs_lt_of_sq_lt_sq' h hb).2

lemma sq_eq_iff_eq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  have h1 : a ≤ b := sq_le_iff_le_of_nonneg hb h.le
  have h2 : b ≤ a := sq_le_iff_le_of_nonneg ha h.symm.le
  linarith

lemma vec2BoxIoo_subset_sphereChartInv_image
    {t₁ t₂ δ r C₁ C₂ : ℝ} (ht1 : 0 < t₁) (ht12 : t₁ < t₂) (ht2 : t₂ < 1)
    (_hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2)
    (hC₁_pos : 0 < C₁) (hC₂_pos : 0 < C₂)
    (hr_cov : (1 + 2 / Real.sqrt (1 - t₂ ^ 2)) * ((t₂ - t₁) / 2) + δ ≤ r) :
    vec2BoxIoo (C₁⁻¹ * t₁) (C₁⁻¹ * t₂) (-C₂⁻¹ * δ) (C₂⁻¹ * δ) ⊆
      sphereChartInv C₁ C₂ '' (basePatch3 t₁ t₂ δ ∩
        Metric.ball (vec3Of (Real.sqrt (1 - ((t₁ + t₂) / 2) ^ 2)) 0 ((t₁ + t₂) / 2)) r) := by
  rintro u ⟨⟨hu0_lo, hu0_hi⟩, ⟨hu1_lo, hu1_hi⟩⟩
  set t_mid : ℝ := (t₁ + t₂) / 2 with ht_mid_def
  set s_mid : ℝ := Real.sqrt (1 - t_mid ^ 2)
  have htmid_pos : 0 < t_mid := by rw [ht_mid_def]; linarith
  have htmid_lt : t_mid < t₂ := by rw [ht_mid_def]; linarith
  have ht2_sq : 0 < 1 - t₂ ^ 2 := by
    have : t₂ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ ht2 (by linarith) (by decide)
    linarith
  have htmid_sq : 0 < 1 - t_mid ^ 2 := by
    have : t_mid ^ 2 < t₂ ^ 2 := pow_lt_pow_left₀ htmid_lt htmid_pos.le (by decide)
    linarith
  set s_lo : ℝ := Real.sqrt (1 - t₂ ^ 2)
  have hslo_pos : 0 < s_lo := Real.sqrt_pos.mpr ht2_sq
  set t : ℝ := C₁ * u 0
  set φ : ℝ := C₂ * u 1
  have ht_lo : t₁ < t := by
    have := (mul_lt_mul_iff_right₀ hC₁_pos).mpr hu0_lo
    rwa [mul_inv_cancel_left₀ hC₁_pos.ne'] at this
  have ht_hi : t < t₂ := by
    have := (mul_lt_mul_iff_right₀ hC₁_pos).mpr hu0_hi
    rwa [mul_inv_cancel_left₀ hC₁_pos.ne'] at this
  have hφ_lo : -δ < φ := by
    have := (mul_lt_mul_iff_right₀ hC₂_pos).mpr hu1_lo
    have h1 : C₂ * (-C₂⁻¹ * δ) = -δ := by field_simp [hC₂_pos.ne']
    rwa [h1] at this
  have hφ_hi : φ < δ := by
    have := (mul_lt_mul_iff_right₀ hC₂_pos).mpr hu1_hi
    rwa [mul_inv_cancel_left₀ hC₂_pos.ne'] at this
  have ht_pos : 0 < t := lt_trans ht1 ht_lo
  have ht_sq : 0 < 1 - t ^ 2 := by
    have : t ^ 2 < t₂ ^ 2 := pow_lt_pow_left₀ ht_hi ht_pos.le (by decide)
    linarith
  set st : ℝ := Real.sqrt (1 - t ^ 2)
  have hst_pos : 0 < st := Real.sqrt_pos.mpr ht_sq
  have hp_norm : ‖vec3Of (st * Real.cos φ) (st * Real.sin φ) t‖ = 1 := by
    have hsq : ‖vec3Of (st * Real.cos φ) (st * Real.sin φ) t‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sq_eq_sum_fin3]
      simp only [vec3Of_zero, vec3Of_one, vec3Of_two]
      have hcs := Real.cos_sq_add_sin_sq φ
      have hst2 : st ^ 2 = 1 - t ^ 2 := Real.sq_sqrt ht_sq.le
      calc (st * Real.cos φ) ^ 2 + (st * Real.sin φ) ^ 2 + t ^ 2
          = st ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) + t ^ 2 := by ring
        _ = 1 ^ 2 := by rw [hst2, hcs]; ring
    exact sq_eq_iff_eq_of_nonneg (norm_nonneg _) zero_le_one hsq
  have hcos_pos : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hp_tan : Real.arctan ((st * Real.sin φ) / (st * Real.cos φ)) = φ := by
    have hdiv : (st * Real.sin φ) / (st * Real.cos φ) = Real.tan φ := by
      rw [Real.tan_eq_sin_div_cos]; field_simp [hst_pos.ne', hcos_pos.ne']
    rw [hdiv]
    exact Real.arctan_tan (by linarith) (by linarith)
  have hp_base : vec3Of (st * Real.cos φ) (st * Real.sin φ) t ∈ basePatch3 t₁ t₂ δ := by
    refine ⟨by rw [Metric.mem_sphere, dist_zero_right, hp_norm], ?_, ?_, ?_, ?_, ?_⟩
    · simpa only [vec3Of_two] using ht_lo
    · simpa only [vec3Of_two] using ht_hi
    · simp only [vec3Of_zero]; positivity
    · simpa only [vec3Of_zero, vec3Of_one, hp_tan] using hφ_lo
    · simpa only [vec3Of_zero, vec3Of_one, hp_tan] using hφ_hi
  have hp_ball : vec3Of (st * Real.cos φ) (st * Real.sin φ) t ∈
      Metric.ball (vec3Of s_mid 0 t_mid) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hd1 : ‖vec3Of (st * Real.cos φ) (st * Real.sin φ) t - vec3Of st 0 t‖ < δ := by
      have hsq : ‖vec3Of (st * Real.cos φ) (st * Real.sin φ) t - vec3Of st 0 t‖ ^ 2 ≤ |φ| ^ 2 := by
        rw [sq_abs, norm_sq_eq_sum_fin3]
        simp only [PiLp.sub_apply, vec3Of_zero, vec3Of_one, vec3Of_two, sub_zero, sub_self]
        have hcs := Real.cos_sq_add_sin_sq φ
        have htrig : 1 - Real.cos φ = 2 * Real.sin (φ / 2) ^ 2 := by
          have hc2 := Real.cos_two_mul (φ / 2)
          have hs2 := Real.cos_sq_add_sin_sq (φ / 2)
          have harg : 2 * (φ / 2) = φ := by ring
          rw [harg] at hc2
          linarith
        have hsin_le : Real.sin (φ / 2) ^ 2 ≤ (φ / 2) ^ 2 := by
          have h1 : |Real.sin (φ / 2)| ≤ |φ / 2| := Real.abs_sin_le_abs
          exact sq_le_sq.mpr h1
        have hst_le1 : st ^ 2 ≤ 1 := by
          rw [Real.sq_sqrt ht_sq.le]; linarith [sq_nonneg t]
        have h1 : (st * Real.cos φ - st) ^ 2 + (st * Real.sin φ) ^ 2 + 0 ^ 2 =
            st ^ 2 * (4 * Real.sin (φ / 2) ^ 2) := by
          calc (st * Real.cos φ - st) ^ 2 + (st * Real.sin φ) ^ 2 + 0 ^ 2
              = st ^ 2 * ((Real.cos φ ^ 2 + Real.sin φ ^ 2) + 1 - 2 * Real.cos φ) := by ring
            _ = st ^ 2 * (2 * (1 - Real.cos φ)) := by rw [hcs]; ring
            _ = st ^ 2 * (4 * Real.sin (φ / 2) ^ 2) := by rw [htrig]; ring
        rw [h1]
        calc st ^ 2 * (4 * Real.sin (φ / 2) ^ 2)
            ≤ 1 * (4 * (φ / 2) ^ 2) :=
              mul_le_mul hst_le1 (mul_le_mul_of_nonneg_left hsin_le (by norm_num))
                (by positivity) zero_le_one
          _ = φ ^ 2 := by ring
      have habs : ‖vec3Of (st * Real.cos φ) (st * Real.sin φ) t - vec3Of st 0 t‖ ≤ |φ| :=
        sq_le_iff_le_of_nonneg (abs_nonneg φ) hsq
      have hφ_abs : |φ| < δ := abs_lt.mpr ⟨hφ_lo, hφ_hi⟩
      linarith
    have hd2 : ‖vec3Of st 0 t - vec3Of s_mid 0 t_mid‖ ≤ (1 + 2 / s_lo) * ((t₂ - t₁) / 2) := by
      have hst_ge : s_lo ≤ st := Real.sqrt_le_sqrt (by
        have : t ^ 2 ≤ t₂ ^ 2 := pow_le_pow_left₀ ht_pos.le ht_hi.le 2
        linarith)
      have hsmid_ge : s_lo ≤ s_mid := Real.sqrt_le_sqrt (by
        have : t_mid ^ 2 ≤ t₂ ^ 2 := pow_le_pow_left₀ htmid_pos.le htmid_lt.le 2
        linarith)
      have hdiff_s : |st - s_mid| ≤ (2 / s_lo) * |t - t_mid| := by
        have hsum_pos : 0 < st + s_mid := by linarith
        have hprod : (st - s_mid) * (st + s_mid) = t_mid ^ 2 - t ^ 2 := by
          calc (st - s_mid) * (st + s_mid) = st ^ 2 - s_mid ^ 2 := by ring
            _ = (1 - t ^ 2) - (1 - t_mid ^ 2) := by
              rw [Real.sq_sqrt ht_sq.le, Real.sq_sqrt htmid_sq.le]
            _ = t_mid ^ 2 - t ^ 2 := by ring
        have habs_eq : |st - s_mid| * (st + s_mid) = |t + t_mid| * |t - t_mid| := by
          calc |st - s_mid| * (st + s_mid) = |(st - s_mid) * (st + s_mid)| := by
                rw [abs_mul, abs_of_pos hsum_pos]
            _ = |t_mid ^ 2 - t ^ 2| := by rw [hprod]
            _ = |(t + t_mid) * (t_mid - t)| := by congr 1; ring
            _ = |t + t_mid| * |t - t_mid| := by rw [abs_mul, abs_sub_comm]
        have hsum_ge : 2 * s_lo ≤ st + s_mid := by linarith
        have htt_le : |t + t_mid| ≤ 2 := by
          rw [abs_of_pos (by linarith)]
          linarith
        have hmul1 : |st - s_mid| * (2 * s_lo) ≤ |st - s_mid| * (st + s_mid) :=
          mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
        have hmul2 : |t + t_mid| * |t - t_mid| ≤ 2 * |t - t_mid| :=
          mul_le_mul_of_nonneg_right htt_le (abs_nonneg _)
        have hmul3 : |st - s_mid| * s_lo ≤ 2 * |t - t_mid| := by
          have : |st - s_mid| * (2 * s_lo) ≤ 2 * |t - t_mid| := by linarith
          have : |st - s_mid| * s_lo * 2 ≤ 2 * |t - t_mid| := by linarith
          have hpos_p : 0 ≤ |st - s_mid| * s_lo := by positivity
          linarith
        -- Wait: |st - s_mid| * (2 * s_lo) <= 2 * |t - t_mid| => |st - s_mid| * s_lo <= |t - t_mid| <= 2 * |t - t_mid|!
        rw [div_mul_eq_mul_div, le_div_iff₀ hslo_pos]
        exact hmul3
      have htri_p0 : ‖vec3Of st 0 t - vec3Of s_mid 0 t_mid‖ ≤ |st - s_mid| + |t - t_mid| := by
        have hsq : ‖vec3Of st 0 t - vec3Of s_mid 0 t_mid‖ ^ 2 ≤ (|st - s_mid| + |t - t_mid|) ^ 2 := by
          rw [norm_sq_eq_sum_fin3]
          simp only [PiLp.sub_apply, vec3Of_zero, vec3Of_one, vec3Of_two, sub_self]
          have hcross : 0 ≤ 2 * |st - s_mid| * |t - t_mid| := by positivity
          have hs1 : (st - s_mid) ^ 2 = |st - s_mid| ^ 2 := (sq_abs _).symm
          have hs2 : (t - t_mid) ^ 2 = |t - t_mid| ^ 2 := (sq_abs _).symm
          calc (st - s_mid) ^ 2 + 0 ^ 2 + (t - t_mid) ^ 2
              = |st - s_mid| ^ 2 + |t - t_mid| ^ 2 := by rw [hs1, hs2]; ring
            _ ≤ |st - s_mid| ^ 2 + 2 * |st - s_mid| * |t - t_mid| + |t - t_mid| ^ 2 := by linarith
            _ = (|st - s_mid| + |t - t_mid|) ^ 2 := by ring
        exact sq_le_iff_le_of_nonneg (by positivity) hsq
      have ht_diff : |t - t_mid| ≤ (t₂ - t₁) / 2 := by
        rw [abs_le, ht_mid_def]; constructor <;> linarith
      calc ‖vec3Of st 0 t - vec3Of s_mid 0 t_mid‖ ≤ |st - s_mid| + |t - t_mid| := htri_p0
        _ ≤ (2 / s_lo) * |t - t_mid| + |t - t_mid| := by linarith
        _ = (1 + 2 / s_lo) * |t - t_mid| := by ring
        _ ≤ (1 + 2 / s_lo) * ((t₂ - t₁) / 2) :=
          mul_le_mul_of_nonneg_left ht_diff (by positivity)
    calc ‖vec3Of (st * Real.cos φ) (st * Real.sin φ) t - vec3Of s_mid 0 t_mid‖
        = ‖(vec3Of (st * Real.cos φ) (st * Real.sin φ) t - vec3Of st 0 t) +
            (vec3Of st 0 t - vec3Of s_mid 0 t_mid)‖ := by congr 1; abel
      _ ≤ ‖vec3Of (st * Real.cos φ) (st * Real.sin φ) t - vec3Of st 0 t‖ +
          ‖vec3Of st 0 t - vec3Of s_mid 0 t_mid‖ := norm_add_le _ _
      _ < r := by linarith
  refine ⟨vec3Of (st * Real.cos φ) (st * Real.sin φ) t, ⟨hp_base, hp_ball⟩, ?_⟩
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, sphereChartInv, vec2Of_zero, hp_norm, div_one, vec3Of_two]
    exact inv_mul_cancel_left₀ hC₁_pos.ne' (u 0)
  · simp only [Fin.mk_one, Fin.isValue, sphereChartInv, vec2Of_one, vec3Of_zero, vec3Of_one, hp_tan]
    exact inv_mul_cancel_left₀ hC₂_pos.ne' (u 1)

lemma euclideanHausdorffMeasure_basePatch3_ge
    {t₁ t₂ δ r : ℝ} (ht1 : 0 < t₁) (ht12 : t₁ < t₂) (ht2 : t₂ < 1)
    (hδ0 : 0 < δ) (hδpi : δ < Real.pi / 2)
    (hr0 : 0 < r) (hr1 : r < 1)
    (hr_smid : r < Real.sqrt (1 - ((t₁ + t₂) / 2) ^ 2))
    (hr_cov : (1 + 2 / Real.sqrt (1 - t₂ ^ 2)) * ((t₂ - t₁) / 2) + δ ≤ r) :
    ENNReal.ofReal
        ((1 - r) ^ 2 *
          ((Real.sqrt (1 - ((t₁ + t₂) / 2) ^ 2) - r) /
            (Real.sqrt (1 - ((t₁ + t₂) / 2) ^ 2) + r)) *
          (t₂ - t₁) * (2 * δ)) ≤
      (μHE[2] : Measure Vec3) (basePatch3 t₁ t₂ δ) := by
  set t_mid : ℝ := (t₁ + t₂) / 2 with ht_mid_def
  set s_mid : ℝ := Real.sqrt (1 - t_mid ^ 2)
  have htmid_pos : 0 < t_mid := by rw [ht_mid_def]; linarith
  have htmid_lt1 : t_mid < 1 := by rw [ht_mid_def]; linarith
  have htmid_sq : 0 < 1 - t_mid ^ 2 := by
    have : t_mid ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ htmid_lt1 htmid_pos.le (by decide)
    linarith
  have hsmid_pos : 0 < s_mid := Real.sqrt_pos.mpr htmid_sq
  set C₁ : ℝ := (s_mid + r) / (1 - r) ^ 2
  set C₂ : ℝ := 1 / (s_mid - r)
  have hC₁_pos : 0 < C₁ := by positivity
  have hsmr_pos : 0 < s_mid - r := sub_pos.mpr hr_smid
  have hC₂_pos : 0 < C₂ := by positivity
  have hnorm_xmid : ‖vec3Of s_mid 0 t_mid‖ = 1 := by
    have hsq : ‖vec3Of s_mid 0 t_mid‖ ^ 2 = 1 ^ 2 := by
      rw [norm_sq_eq_sum_fin3]
      simp only [vec3Of_zero, vec3Of_one, vec3Of_two]
      rw [Real.sq_sqrt htmid_sq.le]
      ring
    exact sq_eq_iff_eq_of_nonneg (norm_nonneg _) zero_le_one hsq
  have hball_bounds : ∀ z ∈ Metric.ball (vec3Of s_mid 0 t_mid) r,
      1 - r < ‖z‖ ∧ s_mid - r < z 0 ∧ (z 0) ^ 2 + (z 1) ^ 2 < (s_mid + r) ^ 2 := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have hdist2 : (z 0 - s_mid) ^ 2 + (z 1) ^ 2 + (z 2 - t_mid) ^ 2 < r ^ 2 := by
      have h1 : ‖z - vec3Of s_mid 0 t_mid‖ ^ 2 < r ^ 2 :=
        pow_lt_pow_left₀ hz (norm_nonneg _) (by decide)
      rw [norm_sq_eq_sum_fin3] at h1
      simpa only [PiLp.sub_apply, vec3Of_zero, vec3Of_one, vec3Of_two, sub_zero] using h1
    have hnz : 1 - r < ‖z‖ := by
      have htri : ‖vec3Of s_mid 0 t_mid‖ ≤ ‖z‖ + ‖z - vec3Of s_mid 0 t_mid‖ :=
        norm_le_insert z (vec3Of s_mid 0 t_mid)
      rw [hnorm_xmid] at htri
      linarith
    have hz0 : s_mid - r < z 0 := by
      have : (z 0 - s_mid) ^ 2 < r ^ 2 := by linarith [sq_nonneg (z 1), sq_nonneg (z 2 - t_mid)]
      have habs := abs_lt_of_sq_lt_sq' this hr0.le
      linarith
    have hxy : (z 0) ^ 2 + (z 1) ^ 2 < (s_mid + r) ^ 2 := by
      have hum : ‖vec2Of s_mid 0‖ = s_mid := by
        have hsq : ‖vec2Of s_mid 0‖ ^ 2 = s_mid ^ 2 := by
          rw [norm_sq_vec2]; simp
        exact sq_eq_iff_eq_of_nonneg (norm_nonneg _) hsmid_pos.le hsq
      have hdiff_u : ‖vec2Of (z 0) (z 1) - vec2Of s_mid 0‖ < r := by
        have hsq : ‖vec2Of (z 0) (z 1) - vec2Of s_mid 0‖ ^ 2 < r ^ 2 := by
          rw [norm_sq_vec2]; simp
          linarith [sq_nonneg (z 2 - t_mid)]
        exact sq_lt_iff_lt_of_nonneg hr0.le hsq
      have htri : ‖vec2Of (z 0) (z 1)‖ < s_mid + r := by
        calc ‖vec2Of (z 0) (z 1)‖ = ‖vec2Of s_mid 0 + (vec2Of (z 0) (z 1) - vec2Of s_mid 0)‖ := by
              congr 1; abel
          _ ≤ ‖vec2Of s_mid 0‖ + ‖vec2Of (z 0) (z 1) - vec2Of s_mid 0‖ := norm_add_le _ _
          _ < s_mid + r := by linarith
      have hu_sq : ‖vec2Of (z 0) (z 1)‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
        rw [norm_sq_vec2]; simp
      rw [← hu_sq]
      exact pow_lt_pow_left₀ htri (norm_nonneg _) (by decide)
    exact ⟨hnz, hz0, hxy⟩
  have hlip : LipschitzOnWith 1 (sphereChartInv C₁ C₂) (Metric.ball (vec3Of s_mid 0 t_mid) r) := by
    refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le (𝕜 := ℝ)
      (fun z hz => ?_) (fun z hz => ?_) (convex_ball (vec3Of s_mid 0 t_mid) r)
    · obtain ⟨hnz, hz0, _⟩ := hball_bounds z hz
      have hz_ne : z ≠ 0 := norm_pos_iff.mp (by linarith)
      have hz0_ne : z 0 ≠ 0 := by linarith
      exact (hasFDerivAt_sphereChartInv hz_ne hz0_ne).differentiableAt
    · obtain ⟨hnz, hz0, hxy⟩ := hball_bounds z hz
      have hnz_pos : 0 < ‖z‖ := by linarith
      have hz_ne : z ≠ 0 := norm_pos_iff.mp hnz_pos
      have hz0_pos : 0 < z 0 := by linarith
      have hdf := hasFDerivAt_sphereChartInv (C₁ := C₁) (C₂ := C₂) hz_ne hz0_pos.ne'
      rw [hdf.fderiv]
      apply opNorm_mkCLM3to2_le_one
      · simp only [real_inner_smul_left, real_inner_smul_right, inner_vec3_eq,
          vec3Of_zero, vec3Of_one, vec3Of_two]
        ring
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hvec_sq : ‖vec3Of (-(z 2 * z 0)) (-(z 2 * z 1)) ((z 0) ^ 2 + (z 1) ^ 2)‖ ^ 2 =
            ((z 0) ^ 2 + (z 1) ^ 2) * ‖z‖ ^ 2 := by
          rw [norm_sq_eq_sum_fin3, norm_sq_eq_sum_fin3]
          simp only [vec3Of_zero, vec3Of_one, vec3Of_two]
          ring
        have hle_sq : ((C₁ * ‖z‖ ^ 3)⁻¹ *
            ‖vec3Of (-(z 2 * z 0)) (-(z 2 * z 1)) ((z 0) ^ 2 + (z 1) ^ 2)‖) ^ 2 ≤ 1 ^ 2 := by
          rw [one_pow, mul_pow, hvec_sq]
          have h1 : (C₁ * ‖z‖ ^ 3)⁻¹ ^ 2 * (((z 0) ^ 2 + (z 1) ^ 2) * ‖z‖ ^ 2) =
              ((z 0) ^ 2 + (z 1) ^ 2) / (C₁ ^ 2 * ‖z‖ ^ 4) := by
            field_simp [hC₁_pos.ne', hnz_pos.ne']
          rw [h1, div_le_one (by positivity)]
          have h1mr : 0 < 1 - r := by linarith
          have hpow4 : (1 - r) ^ 4 ≤ ‖z‖ ^ 4 :=
            pow_le_pow_left₀ h1mr.le hnz.le 4
          have hC1_eq : (s_mid + r) ^ 2 = C₁ ^ 2 * (1 - r) ^ 4 := by
            have hlin : C₁ * (1 - r) ^ 2 = s_mid + r :=
              div_mul_cancel₀ _ (pow_ne_zero 2 h1mr.ne')
            calc (s_mid + r) ^ 2 = (C₁ * (1 - r) ^ 2) ^ 2 := by rw [hlin]
              _ = C₁ ^ 2 * (1 - r) ^ 4 := by ring
          calc (z 0) ^ 2 + (z 1) ^ 2 ≤ (s_mid + r) ^ 2 := hxy.le
            _ = C₁ ^ 2 * (1 - r) ^ 4 := hC1_eq
            _ ≤ C₁ ^ 2 * ‖z‖ ^ 4 := mul_le_mul_of_nonneg_left hpow4 (sq_nonneg C₁)
        exact sq_le_iff_le_of_nonneg zero_le_one hle_sq
      · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have hvec_sq : ‖vec3Of (-(z 1)) (z 0) 0‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 := by
          rw [norm_sq_eq_sum_fin3]; simp; ring
        have hxy_pos : 0 < (z 0) ^ 2 + (z 1) ^ 2 := by positivity
        have hle_sq : ((C₂ * ((z 0) ^ 2 + (z 1) ^ 2))⁻¹ * ‖vec3Of (-(z 1)) (z 0) 0‖) ^ 2 ≤ 1 ^ 2 := by
          rw [one_pow, mul_pow, hvec_sq]
          have h1 : (C₂ * ((z 0) ^ 2 + (z 1) ^ 2))⁻¹ ^ 2 * ((z 0) ^ 2 + (z 1) ^ 2) =
              1 / (C₂ ^ 2 * ((z 0) ^ 2 + (z 1) ^ 2)) := by
            field_simp [hC₂_pos.ne', hxy_pos.ne']
          rw [h1, div_le_one (by positivity)]
          have hz0_pos : 0 < s_mid - r := hsmr_pos
          have hxy_ge : (s_mid - r) ^ 2 ≤ (z 0) ^ 2 + (z 1) ^ 2 := by
            have : (s_mid - r) ^ 2 ≤ (z 0) ^ 2 := pow_le_pow_left₀ hz0_pos.le hz0.le 2
            linarith [sq_nonneg (z 1)]
          have hC2_eq : (1 : ℝ) = C₂ ^ 2 * (s_mid - r) ^ 2 := by
            have hlin : C₂ * (s_mid - r) = 1 := div_mul_cancel₀ 1 hsmr_pos.ne'
            calc (1 : ℝ) = (C₂ * (s_mid - r)) ^ 2 := by rw [hlin, one_pow]
              _ = C₂ ^ 2 * (s_mid - r) ^ 2 := by ring
          calc (1 : ℝ) = C₂ ^ 2 * (s_mid - r) ^ 2 := hC2_eq
            _ ≤ C₂ ^ 2 * ((z 0) ^ 2 + (z 1) ^ 2) :=
              mul_le_mul_of_nonneg_left hxy_ge (sq_nonneg C₂)
        exact sq_le_iff_le_of_nonneg zero_le_one hle_sq
  have hbox_sub := vec2BoxIoo_subset_sphereChartInv_image ht1 ht12 ht2 hδ0 hδpi hC₁_pos hC₂_pos hr_cov
  have hlip_sub : LipschitzOnWith 1 (sphereChartInv C₁ C₂)
      (basePatch3 t₁ t₂ δ ∩ Metric.ball (vec3Of s_mid 0 t_mid) r) :=
    hlip.mono inter_subset_right
  have hbox_vol :
      ENNReal.ofReal ((1 - r) ^ 2 * ((s_mid - r) / (s_mid + r)) * (t₂ - t₁) * (2 * δ)) =
        (μHE[2] : Measure Vec2) (vec2BoxIoo (C₁⁻¹ * t₁) (C₁⁻¹ * t₂) (-C₂⁻¹ * δ) (C₂⁻¹ * δ)) := by
    rw [euclideanHausdorffMeasure_vec2BoxIoo
      (mul_le_mul_of_nonneg_left ht12.le (inv_nonneg.mpr hC₁_pos.le))
      (by
        have hpos : 0 < C₂⁻¹ * δ := mul_pos (inv_pos.mpr hC₂_pos) hδ0
        linarith)]
    congr 1
    have hC1_inv : C₁⁻¹ = (1 - r) ^ 2 / (s_mid + r) := inv_div _ _
    have hC2_inv : C₂⁻¹ = s_mid - r := by dsimp [C₂]; field_simp [hsmr_pos.ne']
    rw [hC1_inv, hC2_inv]
    ring
  calc ENNReal.ofReal ((1 - r) ^ 2 * ((s_mid - r) / (s_mid + r)) * (t₂ - t₁) * (2 * δ))
      = (μHE[2] : Measure Vec2) (vec2BoxIoo (C₁⁻¹ * t₁) (C₁⁻¹ * t₂) (-C₂⁻¹ * δ) (C₂⁻¹ * δ)) :=
        hbox_vol
    _ ≤ (μHE[2] : Measure Vec2)
          (sphereChartInv C₁ C₂ '' (basePatch3 t₁ t₂ δ ∩ Metric.ball (vec3Of s_mid 0 t_mid) r)) :=
        measure_mono hbox_sub
    _ ≤ (1 : ℝ≥0∞) ^ 2 *
          (μHE[2] : Measure Vec3) (basePatch3 t₁ t₂ δ ∩ Metric.ball (vec3Of s_mid 0 t_mid) r) :=
        hlip_sub.euclideanHausdorffMeasure_image_le 2
    _ ≤ (μHE[2] : Measure Vec3) (basePatch3 t₁ t₂ δ) := by
        rw [one_pow, one_mul]
        exact measure_mono inter_subset_left

lemma disjoint_rotPatch3_grid
    {ε : ℝ} {N M : ℕ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hN : 1 ≤ N) (hM : 3 ≤ M) :
    let h := (1 - 2 * ε) / (N : ℝ)
    let δ := Real.pi / (M : ℝ)
    let P : ℕ × ℕ → Set Vec3 := fun km =>
      rotPatch3 (ε + (km.1 : ℝ) * h) (ε + ((km.1 + 1 : ℕ) : ℝ) * h)
        (2 * Real.pi * (km.2 : ℝ) / (M : ℝ)) δ
    Set.Pairwise (↑(Finset.range N ×ˢ Finset.range M) : Set (ℕ × ℕ)) (Function.onFun Disjoint P) := by
  intro h δ P km₁ hkm₁ km₂ hkm₂ hne
  rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hkm₁ hkm₂
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hhpos : 0 < h := div_pos (by linarith) hNpos
  change Disjoint (P km₁) (P km₂)
  rw [Set.disjoint_left]
  intro z hz1 hz2
  rcases hz1 with ⟨x₁, ⟨hx₁_sph, hx₁_lo, hx₁_hi, hx₁_0, hx₁_a1, hx₁_a2⟩, hrot₁⟩
  rcases hz2 with ⟨x₂, ⟨hx₂_sph, hx₂_lo, hx₂_hi, hx₂_0, hx₂_a1, hx₂_a2⟩, hrot₂⟩
  have hz2_1 : z 2 = x₁ 2 := by rw [← hrot₁, rotZIsometry3_apply_two]
  have hz2_2 : z 2 = x₂ 2 := by rw [← hrot₂, rotZIsometry3_apply_two]
  by_cases hk : km₁.1 = km₂.1
  · have hm_ne : km₁.2 ≠ km₂.2 := fun hm => hne (Prod.ext hk hm)
    have hnorm1 : (x₁ 0) ^ 2 + (x₁ 1) ^ 2 + (z 2) ^ 2 = 1 := by
      rw [Metric.mem_sphere, dist_zero_right] at hx₁_sph
      have := norm_sq_eq_sum_fin3 x₁
      rw [hx₁_sph, ← hz2_1] at this; linarith
    have hnorm2 : (x₂ 0) ^ 2 + (x₂ 1) ^ 2 + (z 2) ^ 2 = 1 := by
      rw [Metric.mem_sphere, dist_zero_right] at hx₂_sph
      have := norm_sq_eq_sum_fin3 x₂
      rw [hx₂_sph, ← hz2_2] at this; linarith
    have hs_pos_sq : 0 < 1 - (z 2) ^ 2 := by
      have : 0 < (x₁ 0) ^ 2 := sq_pos_of_pos hx₁_0
      linarith [sq_nonneg (x₁ 1)]
    let s := Real.sqrt (1 - (z 2) ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hs_pos_sq
    have hssq : s ^ 2 = 1 - (z 2) ^ 2 := Real.sq_sqrt hs_pos_sq.le
    let α₁ := Real.arctan (x₁ 1 / x₁ 0)
    let α₂ := Real.arctan (x₂ 1 / x₂ 0)
    have hx1_polar : x₁ 0 = s * Real.cos α₁ ∧ x₁ 1 = s * Real.sin α₁ := by
      have hden : Real.sqrt (1 + (x₁ 1 / x₁ 0) ^ 2) = s / x₁ 0 := by
        have h1 : 1 + (x₁ 1 / x₁ 0) ^ 2 = (s / x₁ 0) ^ 2 := by
          field_simp [hx₁_0.ne']
          linarith
        rw [h1, Real.sqrt_sq (div_nonneg hs_pos.le hx₁_0.le)]
      constructor
      · dsimp [α₁]; rw [Real.cos_arctan, hden]; field_simp [hs_pos.ne', hx₁_0.ne']
      · dsimp [α₁]; rw [Real.sin_arctan, hden]; field_simp [hs_pos.ne', hx₁_0.ne']
    have hx2_polar : x₂ 0 = s * Real.cos α₂ ∧ x₂ 1 = s * Real.sin α₂ := by
      have hden : Real.sqrt (1 + (x₂ 1 / x₂ 0) ^ 2) = s / x₂ 0 := by
        have h1 : 1 + (x₂ 1 / x₂ 0) ^ 2 = (s / x₂ 0) ^ 2 := by
          field_simp [hx₂_0.ne']
          linarith
        rw [h1, Real.sqrt_sq (div_nonneg hs_pos.le hx₂_0.le)]
      constructor
      · dsimp [α₂]; rw [Real.cos_arctan, hden]; field_simp [hs_pos.ne', hx₂_0.ne']
      · dsimp [α₂]; rw [Real.sin_arctan, hden]; field_simp [hs_pos.ne', hx₂_0.ne']
    let φ₁ := 2 * Real.pi * (km₁.2 : ℝ) / (M : ℝ)
    let φ₂ := 2 * Real.pi * (km₂.2 : ℝ) / (M : ℝ)
    have hz0_eq : s * Real.cos (φ₁ + α₁) = s * Real.cos (φ₂ + α₂) := by
      have h1 : (rotZIsometry3 φ₁ x₁) 0 = s * Real.cos (φ₁ + α₁) := by
        rw [rotZIsometry3_apply_zero, hx1_polar.1, hx1_polar.2, Real.cos_add]; ring
      have h2 : (rotZIsometry3 φ₂ x₂) 0 = s * Real.cos (φ₂ + α₂) := by
        rw [rotZIsometry3_apply_zero, hx2_polar.1, hx2_polar.2, Real.cos_add]; ring
      rw [← h1, ← h2, hrot₁, hrot₂]
    have hz1_eq : s * Real.sin (φ₁ + α₁) = s * Real.sin (φ₂ + α₂) := by
      have h1 : (rotZIsometry3 φ₁ x₁) 1 = s * Real.sin (φ₁ + α₁) := by
        rw [rotZIsometry3_apply_one, hx1_polar.1, hx1_polar.2, Real.sin_add]; ring
      have h2 : (rotZIsometry3 φ₂ x₂) 1 = s * Real.sin (φ₂ + α₂) := by
        rw [rotZIsometry3_apply_one, hx2_polar.1, hx2_polar.2, Real.sin_add]; ring
      rw [← h1, ← h2, hrot₁, hrot₂]
    have hcos_eq : Real.cos (φ₁ + α₁) = Real.cos (φ₂ + α₂) :=
      mul_left_cancel₀ hs_pos.ne' hz0_eq
    have hsin_eq : Real.sin (φ₁ + α₁) = Real.sin (φ₂ + α₂) :=
      mul_left_cancel₀ hs_pos.ne' hz1_eq
    let Δ := |(φ₂ + α₂) - (φ₁ + α₁)|
    have hcos_Δ : Real.cos Δ = 1 := by
      dsimp [Δ]
      rw [Real.cos_abs, Real.cos_sub, hcos_eq, hsin_eq, ← sq, ← sq]
      exact Real.cos_sq_add_sin_sq (φ₂ + α₂)
    have hΔ_bounds : 0 < Δ ∧ Δ < 2 * Real.pi := by
      rcases lt_or_gt_of_ne hm_ne with hlt | hgt
      · have hm_ge : (1 : ℝ) ≤ (km₂.2 : ℝ) - (km₁.2 : ℝ) := by
          have : km₁.2 + 1 ≤ km₂.2 := hlt
          have hcast : ((km₁.2 + 1 : ℕ) : ℝ) ≤ (km₂.2 : ℝ) := Nat.cast_le.mpr this
          push_cast at hcast; linarith
        have hm_le : (km₂.2 : ℝ) - (km₁.2 : ℝ) ≤ (M : ℝ) - 1 := by
          have h2 : km₂.2 + 1 ≤ M := hkm₂.2
          have hcast : ((km₂.2 + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr h2
          push_cast at hcast
          have h1 : (0 : ℝ) ≤ (km₁.2 : ℝ) := Nat.cast_nonneg _
          linarith
        have hφ_lo : 2 * δ ≤ φ₂ - φ₁ := by
          dsimp [φ₁, φ₂, δ]
          have h1 : 2 * Real.pi * (km₂.2 : ℝ) / (M : ℝ) -
              2 * Real.pi * (km₁.2 : ℝ) / (M : ℝ) =
              (2 * Real.pi / (M : ℝ)) * ((km₂.2 : ℝ) - (km₁.2 : ℝ)) := by ring
          rw [h1]
          have h2 : 2 * (Real.pi / (M : ℝ)) = (2 * Real.pi / (M : ℝ)) * 1 := by ring
          rw [h2]
          exact mul_le_mul_of_nonneg_left hm_ge (by positivity)
        have hφ_hi : φ₂ - φ₁ ≤ 2 * Real.pi - 2 * δ := by
          dsimp [φ₁, φ₂, δ]
          have h1 : 2 * Real.pi * (km₂.2 : ℝ) / (M : ℝ) -
              2 * Real.pi * (km₁.2 : ℝ) / (M : ℝ) =
              (2 * Real.pi / (M : ℝ)) * ((km₂.2 : ℝ) - (km₁.2 : ℝ)) := by ring
          have h2 : (2 * Real.pi / (M : ℝ)) * ((M : ℝ) - 1) =
              2 * Real.pi - 2 * (Real.pi / (M : ℝ)) := by field_simp [hMpos.ne']
          rw [h1, ← h2]
          exact mul_le_mul_of_nonneg_left hm_le (by positivity)
        have hpos : 0 < (φ₂ + α₂) - (φ₁ + α₁) := by linarith
        have hlt2 : (φ₂ + α₂) - (φ₁ + α₁) < 2 * Real.pi := by linarith
        dsimp [Δ]; rw [abs_of_pos hpos]; exact ⟨hpos, hlt2⟩
      · have hm_ge : (1 : ℝ) ≤ (km₁.2 : ℝ) - (km₂.2 : ℝ) := by
          have : km₂.2 + 1 ≤ km₁.2 := hgt
          have hcast : ((km₂.2 + 1 : ℕ) : ℝ) ≤ (km₁.2 : ℝ) := Nat.cast_le.mpr this
          push_cast at hcast; linarith
        have hm_le : (km₁.2 : ℝ) - (km₂.2 : ℝ) ≤ (M : ℝ) - 1 := by
          have h2 : km₁.2 + 1 ≤ M := hkm₁.2
          have hcast : ((km₁.2 + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr h2
          push_cast at hcast
          have h1 : (0 : ℝ) ≤ (km₂.2 : ℝ) := Nat.cast_nonneg _
          linarith
        have hφ_lo : 2 * δ ≤ φ₁ - φ₂ := by
          dsimp [φ₁, φ₂, δ]
          have h1 : 2 * Real.pi * (km₁.2 : ℝ) / (M : ℝ) -
              2 * Real.pi * (km₂.2 : ℝ) / (M : ℝ) =
              (2 * Real.pi / (M : ℝ)) * ((km₁.2 : ℝ) - (km₂.2 : ℝ)) := by ring
          rw [h1]
          have h2 : 2 * (Real.pi / (M : ℝ)) = (2 * Real.pi / (M : ℝ)) * 1 := by ring
          rw [h2]
          exact mul_le_mul_of_nonneg_left hm_ge (by positivity)
        have hφ_hi : φ₁ - φ₂ ≤ 2 * Real.pi - 2 * δ := by
          dsimp [φ₁, φ₂, δ]
          have h1 : 2 * Real.pi * (km₁.2 : ℝ) / (M : ℝ) -
              2 * Real.pi * (km₂.2 : ℝ) / (M : ℝ) =
              (2 * Real.pi / (M : ℝ)) * ((km₁.2 : ℝ) - (km₂.2 : ℝ)) := by ring
          have h2 : (2 * Real.pi / (M : ℝ)) * ((M : ℝ) - 1) =
              2 * Real.pi - 2 * (Real.pi / (M : ℝ)) := by field_simp [hMpos.ne']
          rw [h1, ← h2]
          exact mul_le_mul_of_nonneg_left hm_le (by positivity)
        have hneg : (φ₂ + α₂) - (φ₁ + α₁) < 0 := by linarith
        have hlt2 : -((φ₂ + α₂) - (φ₁ + α₁)) < 2 * Real.pi := by linarith
        dsimp [Δ]; rw [abs_of_neg hneg]; exact ⟨by linarith, hlt2⟩
    have hsin_pos : 0 < Real.sin (Δ / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hΔ_bounds.1]) (by linarith [hΔ_bounds.2])
    have htrig : 1 - Real.cos Δ = 2 * Real.sin (Δ / 2) ^ 2 := by
      have hc2 := Real.cos_two_mul (Δ / 2)
      have hs2 := Real.cos_sq_add_sin_sq (Δ / 2)
      have harg : 2 * (Δ / 2) = Δ := by ring
      rw [harg] at hc2
      linarith
    have hpos_diff : 0 < 1 - Real.cos Δ := by rw [htrig]; exact mul_pos zero_lt_two (sq_pos_of_pos hsin_pos)
    rw [hcos_Δ, sub_self] at hpos_diff
    exact lt_irrefl 0 hpos_diff
  · rcases lt_or_gt_of_ne hk with hlt | hgt
    · have hle : ((km₁.1 + 1 : ℕ) : ℝ) ≤ (km₂.1 : ℝ) := Nat.cast_le.mpr hlt
      have : ε + ((km₁.1 + 1 : ℕ) : ℝ) * h ≤ ε + (km₂.1 : ℝ) * h := by
        linarith [mul_le_mul_of_nonneg_right hle hhpos.le]
      linarith [hz2_1, hz2_2, hx₁_hi, hx₂_lo]
    · have hle : ((km₂.1 + 1 : ℕ) : ℝ) ≤ (km₁.1 : ℝ) := Nat.cast_le.mpr hgt
      have : ε + ((km₂.1 + 1 : ℕ) : ℝ) * h ≤ ε + (km₁.1 : ℝ) * h := by
        linarith [mul_le_mul_of_nonneg_right hle hhpos.le]
      linarith [hz2_1, hz2_2, hx₂_hi, hx₁_lo]

lemma ge_euclideanHausdorffMeasure_northOpen_of_eps
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) :
    ENNReal.ofReal (2 * Real.pi * (1 - 2 * ε)) ≤
      (μHE[2] : Measure Vec3) {x ∈ Metric.sphere (0 : Vec3) 1 | 0 < x 2} := by
  have hsε_sq : 0 < 1 - (1 - ε) ^ 2 := by nlinarith
  let s_ε : ℝ := Real.sqrt (1 - (1 - ε) ^ 2)
  have hsε_pos : 0 < s_ε := Real.sqrt_pos.mpr hsε_sq
  let C_rad : ℝ := (1 + 2 / s_ε) * ((1 - 2 * ε) / 2) + Real.pi
  have hCrad_pos : 0 < C_rad := by
    have : 0 < 1 - 2 * ε := by linarith
    have : 0 < Real.pi := Real.pi_pos
    positivity
  let K0 : ℕ := Nat.ceil (2 * C_rad / min s_ε 1) + 4
  have hK0_ge : 4 ≤ K0 := by dsimp [K0]; omega
  let rseq : ℕ → ℝ := fun n => C_rad / ((n + K0 : ℕ) : ℝ)
  have hr_tend : Tendsto rseq atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ => ((n + K0 : ℕ) : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat K0)
    exact tendsto_const_nhds.div_atTop hden
  have hlim : Tendsto (fun n : ℕ =>
      (1 - rseq n) ^ 2 * ((s_ε - rseq n) / (s_ε + rseq n)) * (2 * Real.pi * (1 - 2 * ε)))
      atTop (𝓝 ((1 - 0) ^ 2 * ((s_ε - 0) / (s_ε + 0)) * (2 * Real.pi * (1 - 2 * ε)))) := by
    refine Tendsto.mul_const _ (Tendsto.mul ((tendsto_const_nhds.sub hr_tend).pow 2) ?_)
    exact Tendsto.div (tendsto_const_nhds.sub hr_tend) (tendsto_const_nhds.add hr_tend)
      (by linarith)
  have hval : (1 - 0) ^ 2 * ((s_ε - 0) / (s_ε + 0)) * (2 * Real.pi * (1 - 2 * ε)) =
      2 * Real.pi * (1 - 2 * ε) := by
    field_simp [hsε_pos.ne']; ring
  rw [hval] at hlim
  refine le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp hlim) fun n => ?_
  let M : ℕ := n + K0
  have hM4 : 4 ≤ M := by dsimp [M]; omega
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  let r : ℝ := rseq n
  have hr_eq : r = C_rad / (M : ℝ) := rfl
  have hr0 : 0 < r := div_pos hCrad_pos hMpos
  have hr_lt_min : r < min s_ε 1 := by
    have hmin_pos : 0 < min s_ε 1 := lt_min hsε_pos zero_lt_one
    have hM_gt : 2 * C_rad / min s_ε 1 < (M : ℝ) := by
      have hceil : 2 * C_rad / min s_ε 1 ≤ (Nat.ceil (2 * C_rad / min s_ε 1) : ℝ) :=
        Nat.le_ceil _
      have hlt : (Nat.ceil (2 * C_rad / min s_ε 1) : ℝ) < (M : ℝ) := by
        exact_mod_cast (show Nat.ceil (2 * C_rad / min s_ε 1) < n + K0 by dsimp [K0]; omega)
      linarith
    rw [hr_eq, div_lt_iff₀ hMpos]
    have h1 : (2 * C_rad / min s_ε 1) * min s_ε 1 < (M : ℝ) * min s_ε 1 :=
      mul_lt_mul_of_pos_right hM_gt hmin_pos
    rw [div_mul_cancel₀ _ hmin_pos.ne'] at h1
    linarith
  have hr_sε : r < s_ε := lt_of_lt_of_le hr_lt_min (min_le_left _ _)
  have hr1 : r < 1 := lt_of_lt_of_le hr_lt_min (min_le_right _ _)
  let h : ℝ := (1 - 2 * ε) / (M : ℝ)
  let δ : ℝ := Real.pi / (M : ℝ)
  have hh_pos : 0 < h := div_pos (by linarith) hMpos
  have hδ_pos : 0 < δ := div_pos Real.pi_pos hMpos
  have hδ_pi : δ < Real.pi / 2 := by
    dsimp [δ]
    rw [div_lt_div_iff_of_pos_left Real.pi_pos hMpos zero_lt_two]
    exact_mod_cast (show 2 < M by omega)
  let G := Finset.range M ×ˢ Finset.range M
  let P : ℕ × ℕ → Set Vec3 := fun km =>
    rotPatch3 (ε + (km.1 : ℝ) * h) (ε + ((km.1 + 1 : ℕ) : ℝ) * h)
      (2 * Real.pi * (km.2 : ℝ) / (M : ℝ)) δ
  have hsub_north : (⋃ km ∈ G, P km) ⊆ {x ∈ Metric.sphere (0 : Vec3) 1 | 0 < x 2} := by
    intro z hz
    rw [Set.mem_iUnion₂] at hz
    rcases hz with ⟨km, _, x, ⟨hxs, hxlo, _, _, _, _⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_sphere, dist_zero_right] at hxs ⊢
      have := (rotZIsometry3 (2 * Real.pi * (km.2 : ℝ) / (M : ℝ))).isometry.dist_eq x 0
      have h0 : rotZIsometry3 (2 * Real.pi * (km.2 : ℝ) / (M : ℝ)) 0 = 0 := by
        ext i; fin_cases i <;> simp [rotZIsometry3]
      rw [h0, dist_zero_right, dist_zero_right] at this
      rw [this, hxs]
    · have hz2 : (rotZIsometry3 (2 * Real.pi * (km.2 : ℝ) / (M : ℝ)) x) 2 = x 2 := by
        simp [rotZIsometry3]
      rw [hz2]
      have : 0 ≤ (km.1 : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
      linarith
  have hdisj : Set.Pairwise (↑G : Set (ℕ × ℕ)) (Function.onFun Disjoint P) :=
    disjoint_rotPatch3_grid hε0 hε1 (by omega) (by omega)
  have hmeas : ∀ km ∈ G, MeasurableSet (P km) := fun km _ =>
    measurableSet_rotPatch3 _ _ _ _
  have hpatch_ge : ∀ km ∈ G,
      ENNReal.ofReal ((1 - r) ^ 2 * ((s_ε - r) / (s_ε + r)) * h * (2 * δ)) ≤
        (μHE[2] : Measure Vec3) (P km) := by
    intro km hkm
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hkm
    let t₁ := ε + (km.1 : ℝ) * h
    let t₂ := ε + ((km.1 + 1 : ℕ) : ℝ) * h
    have ht1 : 0 < t₁ := by
      have : 0 ≤ (km.1 : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
      dsimp [t₁]; linarith
    have ht12 : t₁ < t₂ := by
      dsimp [t₁, t₂]; push_cast; linarith
    have ht2_le : t₂ ≤ 1 - ε := by
      have hk1 : ((km.1 + 1 : ℕ) : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hkm.1
      calc t₂ ≤ ε + (M : ℝ) * h := by dsimp [t₂]; linarith [mul_le_mul_of_nonneg_right hk1 hh_pos.le]
        _ = ε + (1 - 2 * ε) := by dsimp [h]; rw [mul_div_cancel₀ _ hMpos.ne']
        _ = 1 - ε := by ring
    have ht2 : t₂ < 1 := by linarith
    have htmid_le : (t₁ + t₂) / 2 ≤ 1 - ε := by linarith
    have htmid_pos : 0 < (t₁ + t₂) / 2 := by linarith
    have hs_mid_ge : s_ε ≤ Real.sqrt (1 - ((t₁ + t₂) / 2) ^ 2) := by
      apply Real.sqrt_le_sqrt
      have : ((t₁ + t₂) / 2) ^ 2 ≤ (1 - ε) ^ 2 := pow_le_pow_left₀ htmid_pos.le htmid_le 2
      linarith
    have hs_lo_ge : s_ε ≤ Real.sqrt (1 - t₂ ^ 2) := by
      apply Real.sqrt_le_sqrt
      have ht2_pos : 0 < t₂ := lt_trans ht1 ht12
      have : t₂ ^ 2 ≤ (1 - ε) ^ 2 := pow_le_pow_left₀ ht2_pos.le ht2_le 2
      linarith
    have hr_smid : r < Real.sqrt (1 - ((t₁ + t₂) / 2) ^ 2) := lt_of_lt_of_le hr_sε hs_mid_ge
    have hr_cov : (1 + 2 / Real.sqrt (1 - t₂ ^ 2)) * ((t₂ - t₁) / 2) + δ ≤ r := by
      have hdiff : t₂ - t₁ = h := by dsimp [t₁, t₂]; push_cast; ring
      rw [hdiff]
      have hdiv_le : 2 / Real.sqrt (1 - t₂ ^ 2) ≤ 2 / s_ε :=
        div_le_div_of_nonneg_left (by norm_num) hsε_pos hs_lo_ge
      have h1 : (1 + 2 / Real.sqrt (1 - t₂ ^ 2)) * (h / 2) + δ ≤ (1 + 2 / s_ε) * (h / 2) + δ := by
        linarith [mul_le_mul_of_nonneg_right hdiv_le (show 0 ≤ h / 2 by positivity)]
      have h2 : (1 + 2 / s_ε) * (h / 2) + δ = r := by
        dsimp [h, δ, r, rseq, M, C_rad]
        field_simp [hMpos.ne']
      linarith
    have hbase := euclideanHausdorffMeasure_basePatch3_ge ht1 ht12 ht2 hδ_pos hδ_pi
      hr0 hr1 hr_smid hr_cov
    have hrot_eq : (μHE[2] : Measure Vec3) (P km) =
        (μHE[2] : Measure Vec3) (basePatch3 t₁ t₂ δ) :=
      (rotZIsometry3 _).isometry.euclideanHausdorffMeasure_image _
    rw [hrot_eq]
    refine le_trans ?_ hbase
    apply ENNReal.ofReal_le_ofReal
    have hdiff : t₂ - t₁ = h := by dsimp [t₁, t₂]; push_cast; ring
    rw [hdiff]
    let sm := Real.sqrt (1 - ((t₁ + t₂) / 2) ^ 2)
    have hfrac : (s_ε - r) / (s_ε + r) ≤ (sm - r) / (sm + r) := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]
      have : (sm - s_ε) * (2 * r) ≥ 0 := mul_nonneg (sub_nonneg.mpr hs_mid_ge) (by positivity)
      linarith
    have hfac : 0 ≤ (1 - r) ^ 2 * h * (2 * δ) := by
      have : 0 ≤ 1 - r := by linarith
      positivity
    calc (1 - r) ^ 2 * ((s_ε - r) / (s_ε + r)) * h * (2 * δ)
        = ((s_ε - r) / (s_ε + r)) * ((1 - r) ^ 2 * h * (2 * δ)) := by ring
      _ ≤ ((sm - r) / (sm + r)) * ((1 - r) ^ 2 * h * (2 * δ)) :=
          mul_le_mul_of_nonneg_right hfrac hfac
      _ = (1 - r) ^ 2 * ((sm - r) / (sm + r)) * h * (2 * δ) := by ring
  calc ENNReal.ofReal ((1 - r) ^ 2 * ((s_ε - r) / (s_ε + r)) * (2 * Real.pi * (1 - 2 * ε)))
      = ∑ _km ∈ G, ENNReal.ofReal ((1 - r) ^ 2 * ((s_ε - r) / (s_ε + r)) * h * (2 * δ)) := by
        rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
        have hnn : 0 ≤ (1 - r) ^ 2 * ((s_ε - r) / (s_ε + r)) * h * (2 * δ) := by
          have : 0 ≤ 1 - r := by linarith
          have : 0 ≤ s_ε - r := by linarith
          positivity
        have hcast : ((M * M : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((M : ℝ) * (M : ℝ)) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg M), ENNReal.ofReal_natCast, Nat.cast_mul]
        rw [hcast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [h, δ]
        field_simp [hMpos.ne']
    _ ≤ ∑ km ∈ G, (μHE[2] : Measure Vec3) (P km) := Finset.sum_le_sum hpatch_ge
    _ = (μHE[2] : Measure Vec3) (⋃ km ∈ G, P km) :=
        (measure_biUnion_finset hdisj hmeas).symm
    _ ≤ (μHE[2] : Measure Vec3) {x ∈ Metric.sphere (0 : Vec3) 1 | 0 < x 2} :=
        measure_mono hsub_north

lemma ge_euclideanHausdorffMeasure_unitSphere3 :
    ENNReal.ofReal (4 * Real.pi) ≤ (μHE[2] : Measure Vec3) (Metric.sphere (0 : Vec3) 1) := by
  have hnorth : ENNReal.ofReal (2 * Real.pi) ≤
      (μHE[2] : Measure Vec3) {x ∈ Metric.sphere (0 : Vec3) 1 | 0 < x 2} := by
    have hd : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 4)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 4) atTop atTop :=
        Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop h1
    have ht : Tendsto (fun n : ℕ => 2 * Real.pi * (1 - 2 * (1 / ((n : ℝ) + 4))))
        atTop (𝓝 (2 * Real.pi * (1 - 2 * 0))) :=
      Tendsto.const_mul _ (tendsto_const_nhds.sub (hd.const_mul 2))
    have hlim : 2 * Real.pi * (1 - 2 * 0) = 2 * Real.pi := by ring
    rw [hlim] at ht
    refine le_of_tendsto' ((ENNReal.continuous_ofReal.tendsto _).comp ht) fun n => ?_
    have hn1 : 0 < 1 / ((n : ℝ) + 4) := by positivity
    have hn2 : 1 / ((n : ℝ) + 4) ≤ 1 / 4 := by
      apply one_div_le_one_div_of_le (by norm_num)
      linarith [Nat.cast_nonneg (α := ℝ) n]
    exact ge_euclideanHausdorffMeasure_northOpen_of_eps hn1 hn2
  let S_n := {x ∈ Metric.sphere (0 : Vec3) 1 | 0 < x 2}
  let S_s := {x ∈ Metric.sphere (0 : Vec3) 1 | x 2 < 0}
  have hSs_eq : S_s = reflectZIsometry3 '' S_n := by
    ext x
    constructor
    · rintro ⟨hxs, hxn⟩
      refine ⟨reflectZIsometry3 x, ⟨?_, by simp [reflectZIsometry3]; linarith⟩,
        reflectZIsometry3.left_inv x⟩
      rw [Metric.mem_sphere, dist_zero_right] at hxs ⊢
      have := reflectZIsometry3.isometry.dist_eq x 0
      have h0 : reflectZIsometry3 0 = 0 := by ext i; fin_cases i <;> simp [reflectZIsometry3]
      rw [h0, dist_zero_right, dist_zero_right] at this
      rw [this, hxs]
    · rintro ⟨y, ⟨hys, hyp⟩, rfl⟩
      refine ⟨?_, by simp [reflectZIsometry3]; linarith⟩
      rw [Metric.mem_sphere, dist_zero_right] at hys ⊢
      have := reflectZIsometry3.isometry.dist_eq y 0
      have h0 : reflectZIsometry3 0 = 0 := by ext i; fin_cases i <;> simp [reflectZIsometry3]
      rw [h0, dist_zero_right, dist_zero_right] at this
      rw [this, hys]
  have hdisj : Disjoint S_n S_s := by
    rw [Set.disjoint_left]
    rintro x ⟨_, h1⟩ ⟨_, h2⟩
    linarith
  have hmeas_s : MeasurableSet S_s :=
    isClosed_sphere.measurableSet.inter (measurableSet_Iio.preimage (coordCLM3 2).continuous.measurable)
  have hsub : S_n ∪ S_s ⊆ Metric.sphere (0 : Vec3) 1 := by
    rintro x (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  calc ENNReal.ofReal (4 * Real.pi)
      = ENNReal.ofReal (2 * Real.pi) + ENNReal.ofReal (2 * Real.pi) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
    _ ≤ (μHE[2] : Measure Vec3) S_n + (μHE[2] : Measure Vec3) S_s := by
        have hsouth : ENNReal.ofReal (2 * Real.pi) ≤ (μHE[2] : Measure Vec3) S_s := by
          rw [hSs_eq, reflectZIsometry3.isometry.euclideanHausdorffMeasure_image]
          exact hnorth
        exact add_le_add hnorth hsouth
    _ = (μHE[2] : Measure Vec3) (S_n ∪ S_s) := (measure_union hdisj hmeas_s).symm
    _ ≤ (μHE[2] : Measure Vec3) (Metric.sphere (0 : Vec3) 1) := measure_mono hsub

/-- Exact 2D Euclidean Hausdorff measure of the unit 2-sphere in `ℝ³`: `μHE[2](S²) = 4π`. -/
theorem euclideanHausdorffMeasure_unitSphere3 :
    (μHE[2] : Measure Vec3) (Metric.sphere (0 : Vec3) 1) = ENNReal.ofReal (4 * Real.pi) :=
  le_antisymm euclideanHausdorffMeasure_unitSphere3_le ge_euclideanHausdorffMeasure_unitSphere3

/-- Exact 2D Euclidean Hausdorff measure of any 2-sphere of radius `R ≥ 0` in `ℝ³`:
`μHE[2]({‖x‖ = R}) = 4 * π * R ^ 2`. -/
theorem euclideanHausdorffMeasure_sphere3 {R : ℝ} (hR : 0 ≤ R) :
    (μHE[2] : Measure Vec3) (Metric.sphere (0 : Vec3) R) =
      ENNReal.ofReal (4 * Real.pi * R ^ 2) := by
  rcases eq_or_lt_of_le hR with rfl | hRpos
  · simp only [Metric.sphere_zero, sq, mul_zero, ENNReal.ofReal_zero]
    rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
    have : NullSingletonClass (μH[(2 : ℝ)] : Measure Vec3) :=
      MeasureTheory.Measure.nullSingletonClass_hausdorff Vec3 (by norm_num)
    simp
  · have hsmul : R • Metric.sphere (0 : Vec3) 1 = Metric.sphere (0 : Vec3) R := by
      ext x
      simp only [Metric.mem_sphere, dist_zero_right, Set.mem_smul_set]
      constructor
      · rintro ⟨y, hy, rfl⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hRpos, hy, mul_one]
      · intro hx
        refine ⟨R⁻¹ • x, ?_, smul_inv_smul₀ hRpos.ne' x⟩
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRpos), hx, inv_mul_cancel₀ hRpos.ne']
    rw [← hsmul, Measure.euclideanHausdorffMeasure_smul₀ 2 hRpos.ne',
      euclideanHausdorffMeasure_unitSphere3, ENNReal.smul_def, smul_eq_mul]
    have hcoe : ((‖R‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (R ^ 2) := by
      rw [ENNReal.coe_pow, ← ENNReal.ofReal_coe_nnreal, coe_nnnorm, Real.norm_eq_abs,
        abs_of_pos hRpos, ENNReal.ofReal_pow hRpos.le]
    rw [hcoe, ← ENNReal.ofReal_mul (sq_nonneg R)]
    congr 1; ring

/-! ### 5. Radial projection `x ↦ (R / ‖x‖) • x` and `BoundingSurfaceP3` area lower bound -/

/-- Radial projection from `ℝ³ \ {0}` onto `Metric.sphere (0 : Vec3) R`. -/
def radialProj3 (R : ℝ) (x : Vec3) : Vec3 :=
  (R / ‖x‖) • x

lemma radialProj3_lipschitzOnWith {R : ℝ} (hR : 0 < R) :
    LipschitzOnWith 1 (radialProj3 R) {x : Vec3 | R ≤ ‖x‖} := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le hR hx
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hR hy
  have hcs : @inner ℝ Vec3 _ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have h1 : ‖radialProj3 R x - radialProj3 R y‖ ^ 2 =
      2 * R ^ 2 * (1 - @inner ℝ Vec3 _ x y / (‖x‖ * ‖y‖)) := by
    unfold radialProj3
    rw [@norm_sub_sq_real Vec3, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (div_pos hR hx_pos),
      abs_of_pos (div_pos hR hy_pos)]
    field_simp [hx_pos.ne', hy_pos.ne']
    ring
  have h2 : 2 * R ^ 2 * (1 - @inner ℝ Vec3 _ x y / (‖x‖ * ‖y‖)) ≤ ‖x - y‖ ^ 2 := by
    rw [@norm_sub_sq_real Vec3]
    have hnonneg : 0 ≤ 1 - @inner ℝ Vec3 _ x y / (‖x‖ * ‖y‖) := by
      rw [sub_nonneg, div_le_one (mul_pos hx_pos hy_pos)]
      exact hcs
    have hR_le : R ^ 2 ≤ ‖x‖ * ‖y‖ := by
      calc R ^ 2 = R * R := sq R
        _ ≤ ‖x‖ * ‖y‖ := mul_le_mul hx hy hR.le hx_pos.le
    have hmul : 2 * R ^ 2 * (1 - @inner ℝ Vec3 _ x y / (‖x‖ * ‖y‖)) ≤
        2 * (‖x‖ * ‖y‖) * (1 - @inner ℝ Vec3 _ x y / (‖x‖ * ‖y‖)) :=
      mul_le_mul_of_nonneg_right (by linarith) hnonneg
    have h3 : 2 * (‖x‖ * ‖y‖) * (1 - @inner ℝ Vec3 _ x y / (‖x‖ * ‖y‖)) =
        2 * ‖x‖ * ‖y‖ - 2 * @inner ℝ Vec3 _ x y := by
      field_simp [hx_pos.ne', hy_pos.ne']
    have h4 : 0 ≤ (‖x‖ - ‖y‖) ^ 2 := sq_nonneg _
    linarith
  exact sq_le_iff_le_of_nonneg (norm_nonneg _) (h1.trans_le h2)

lemma sphere_subset_radialProj3_image (S : BoundingSurfaceP3) {R : ℝ} (hR : 0 < R) :
    Metric.sphere (0 : Vec3) R ⊆ radialProj3 R '' S.carrier := by
  intro y hy
  rw [Metric.mem_sphere, dist_zero_right] at hy
  obtain ⟨r_in, hr_in_pos, hr_in⟩ := S.inner_end_neg
  obtain ⟨r_out, hr_out_pos, hr_out⟩ := S.outer_end_pos
  let t₁ : ℝ := min r_in r_out
  let t₂ : ℝ := max r_in r_out
  have ht1_pos : 0 < t₁ := lt_min hr_in_pos hr_out_pos
  have ht12 : t₁ ≤ t₂ := le_trans (min_le_left _ _) (le_max_left _ _)
  let γ : ℝ → Vec3 := fun t => (t / R) • y
  have hγ_norm : ∀ t : ℝ, 0 < t → ‖γ t‖ = t := fun t ht => by
    dsimp [γ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht hR), hy, div_mul_cancel₀ _ hR.ne']
  have hγ_punc : Set.MapsTo γ (Icc t₁ t₂) puncturedSpace3 := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht1_pos ht.1
    change γ t ≠ 0
    exact norm_pos_iff.mp (by rw [hγ_norm t ht_pos]; exact ht_pos)
  have hγ_cont : ContinuousOn γ (Icc t₁ t₂) :=
    ((continuous_id.div_const R).smul continuous_const).continuousOn
  have hf_cont : ContinuousOn (S.definingFn ∘ γ) (Icc t₁ t₂) :=
    S.contDiffOn_definingFn.continuousOn.comp hγ_cont hγ_punc
  have hf1 : (S.definingFn ∘ γ) t₁ < 0 := by
    apply hr_in (γ t₁) (hγ_punc (left_mem_Icc.mpr ht12))
    rw [hγ_norm t₁ ht1_pos]
    exact min_le_left _ _
  have hf2 : 0 < (S.definingFn ∘ γ) t₂ := by
    apply hr_out (γ t₂)
    rw [hγ_norm t₂ (lt_of_lt_of_le ht1_pos ht12)]
    exact le_max_right _ _
  have h0_mem : (0 : ℝ) ∈ Icc ((S.definingFn ∘ γ) t₁) ((S.definingFn ∘ γ) t₂) :=
    ⟨hf1.le, hf2.le⟩
  obtain ⟨t_star, ht_star_mem, ht_star_eq⟩ := intermediate_value_Icc ht12 hf_cont h0_mem
  have ht_star_pos : 0 < t_star := lt_of_lt_of_le ht1_pos ht_star_mem.1
  refine ⟨γ t_star, ht_star_eq, ?_⟩
  unfold radialProj3
  rw [hγ_norm t_star ht_star_pos]
  dsimp [γ]
  rw [smul_smul, div_mul_div_cancel₀ ht_star_pos.ne', div_self hR.ne', one_smul]

/-- For every `BoundingSurfaceP3` whose carrier lies outside `Metric.ball 0 R` (`R > 0`), its 2D
Euclidean Hausdorff measure is at least `4 * π * R ^ 2`. -/
theorem euclideanHausdorffMeasure_boundingSurface_ge
    (S : BoundingSurfaceP3) {R : ℝ} (hR : 0 < R)
    (hsub : ∀ x ∈ S.carrier, R ≤ ‖x‖) :
    ENNReal.ofReal (4 * Real.pi * R ^ 2) ≤ (μHE[2] : Measure Vec3) S.carrier := by
  have hlip : LipschitzOnWith 1 (radialProj3 R) S.carrier :=
    (radialProj3_lipschitzOnWith hR).mono hsub
  calc ENNReal.ofReal (4 * Real.pi * R ^ 2)
      = (μHE[2] : Measure Vec3) (Metric.sphere (0 : Vec3) R) :=
        (euclideanHausdorffMeasure_sphere3 hR.le).symm
    _ ≤ (μHE[2] : Measure Vec3) (radialProj3 R '' S.carrier) :=
        measure_mono (sphere_subset_radialProj3_image S hR)
    _ ≤ (1 : ℝ≥0∞) ^ 2 * (μHE[2] : Measure Vec3) S.carrier :=
        hlip.euclideanHausdorffMeasure_image_le 2
    _ = (μHE[2] : Measure Vec3) S.carrier := by rw [one_pow, one_mul]

end TruthMines.VacuumApparentHorizonPenrose
