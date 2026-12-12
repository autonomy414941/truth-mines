import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TruthMines.UnitDistanceDensity24D.Defs
import TruthMines.UnitDistanceDensity24D.Spherical24DProfile
/-!
# Exact Eight-Dimensional Rotational Averaging on `B⁸ \ {0}` and `O(8)` Plane Frames

Proves exact isotropic Fourier phase averaging in `ℝ⁸`:

1. Explicit Householder reflections `householderEquiv w hw : Space24 ≃ₗᵢ[ℝ] Space24` act transitively
   on the unit sphere `S⁷ ⊂ ℝ⁸`.
2. Splitting `ℝ⁸ ≃ ℝ × ℝ⁷` (`volume_preserving_splitCoord24`) and applying 7D ball scaling
   (`Measure.addHaar_closedBall`, `Measure.addHaar_ball_of_pos`) yields the exact 8D spherical-cap
   cone volume inside `b24Ball = B⁸ \ {0}` for all `c ∈ (-1, 1]` and unit vectors `a ∈ S⁷`:
   `volume {y ∈ b24Ball | c ≤ ⟨a, y⟩ / ‖y‖} = ENNReal.ofReal (capFrac24 c) * volume b24Ball`,
   where `capFrac24 c = (1 / π) * (arccos c - c √(1 - c²) (1 + 2/3 (1 - c²) + 8/15 (1 - c²)²))`.
3. Layer-cake Fubini integration proves that for all `ξ ∈ ℝ⁸`:
   `∫ y in b24Ball, cos ⟨ξ, ‖y‖⁻¹ • y⟩ = omega24 ‖ξ‖ * (volume b24Ball).toReal`.
4. The two-vector orthonormal frame map `rot2D : (Space24 × Space24) → ℝ → ℝ → Space24` on the
   positive-measure `O(8)`-invariant domain `rotDomain ⊆ B⁸ × B⁸` preserves all planar Euclidean
   distances (`dist (rot2D p a₀ a₁) (rot2D p b₀ b₁) = √((a₀ - b₀)² + (a₁ - b₁)²)`) and satisfies
   `∫ p in rotDomain, cos ⟨ξ, rot2D p x₀ x₁⟩ = omega24 (‖ξ‖ * √(x₀² + x₁²)) * (volume rotDomain).toReal`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensity24D

noncomputable section

open MeasureTheory Set Filter Topology
open TruthMines.UnitDistanceDensity4D

/-- Seven-dimensional Euclidean space `ℝ⁷` for the orthogonal fiber of `ℝ⁸ ≃ ℝ × ℝ⁷`. -/
abbrev Space23 : Type := EuclideanSpace ℝ (Fin 23)

/-- Standard basis vector `e₀ = (1, 0, ..., 0) ∈ ℝ⁸`. -/
def basisFirst : Space24 := EuclideanSpace.single 0 (1 : ℝ)

/-- Standard basis vector `e₁ = (0, 1, 0, ..., 0) ∈ ℝ⁸`. -/
def basisSecond : Space24 := EuclideanSpace.single 1 (1 : ℝ)

@[simp] theorem e0_zero : basisFirst 0 = 1 := by simp [basisFirst]
@[simp] theorem e0_one : basisFirst 1 = 0 := by simp [basisFirst]
@[simp] theorem e1_one : basisSecond 1 = 1 := by simp [basisSecond]

theorem norm_basisFirst : ‖basisFirst‖ = 1 := by
  simp [basisFirst, PiLp.norm_single]

theorem norm_basisSecond : ‖basisSecond‖ = 1 := by
  simp [basisSecond, PiLp.norm_single]

theorem inner_basisFirst (y : Space24) : inner ℝ basisFirst y = y 0 := by
  simp [basisFirst, EuclideanSpace.inner_single_left]

theorem inner_basisSecond (y : Space24) : inner ℝ basisSecond y = y 1 := by
  simp [basisSecond, EuclideanSpace.inner_single_left]

private theorem abs_coord_le_norm24 (h : Space24) (i : Fin 24) : |h i| ≤ ‖h‖ := by
  have hle : (h i) ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : (h i) ^ 2 = ‖h i‖ ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
    rw [h1]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖h j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg h, sq_abs (h i), abs_nonneg (h i)]

/-- Coordinate negation `y ↦ -y` as a linear isometry equivalence of `ℝ⁸`. -/
def negIsometry24 : Space24 ≃ₗᵢ[ℝ] Space24 :=
  LinearIsometryEquiv.neg ℝ

@[simp] theorem negIsometry24_apply (y : Space24) : negIsometry24 y = -y := rfl

/-! ## Coordinate Splitting `ℝ⁸ ≃ ℝ × ℝ⁷` -/

/-- Split `y ∈ ℝ⁸` into `(y₀, (y₁, ..., y₇)) ∈ ℝ × ℝ⁷`. -/
def splitCoord24 (y : Space24) : ℝ × Space23 :=
  (y 0, WithLp.toLp 2 (fun i : Fin 23 => y i.succ))

theorem norm_sq_splitCoord24 (y : Space24) :
    ‖y‖ ^ 2 = (y 0) ^ 2 + ‖(splitCoord24 y).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [splitCoord24, Real.norm_eq_abs, sq_abs]

theorem continuous_splitCoord24 : Continuous splitCoord24 := by
  refine Continuous.prodMk (PiLp.continuous_apply 2 (fun _ : Fin 24 => ℝ) 0) ?_
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 23 => ℝ)).comp (continuous_pi fun i => ?_)
  exact PiLp.continuous_apply 2 (fun _ : Fin 24 => ℝ) i.succ

theorem volume_preserving_splitCoord24 :
    MeasurePreserving splitCoord24 (volume : Measure Space24)
      ((volume : Measure ℝ).prod (volume : Measure Space23)) := by
  let mp1 := PiLp.volume_preserving_ofLp (Fin 24)
  let mp2 := volume_preserving_piFinSuccAbove (fun _ : Fin 24 => ℝ) 0
  let mp3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin 23))
  have hcomp := mp3.comp (mp2.comp mp1)
  have hfun : (Prod.map id (WithLp.toLp 2) ∘
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin 24 => ℝ) 0 ∘ WithLp.ofLp) = splitCoord24 := by
    funext y
    ext
    · rfl
    · rfl
  rwa [hfun] at hcomp

/-! ## Householder Reflections & Transitivity on `S⁷` -/

/-- Householder reflection linear map across `w⊥` for `w ∈ ℝ⁸`. -/
def householderLinearMap (w : Space24) : Space24 →ₗ[ℝ] Space24 where
  toFun v := v - ((2 * inner ℝ w v) / ‖w‖ ^ 2) • w
  map_add' u v := by
    rw [inner_add_right, mul_add, add_div, add_smul]
    abel
  map_smul' c v := by
    rw [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
    congr 2
    ring

theorem householderLinearMap_apply (w v : Space24) :
    householderLinearMap w v = v - ((2 * inner ℝ w v) / ‖w‖ ^ 2) • w := rfl

theorem householder_norm (w : Space24) (hw : w ≠ 0) (v : Space24) :
    ‖householderLinearMap w v‖ = ‖v‖ := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hsq : ‖householderLinearMap w v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [householderLinearMap_apply, norm_sub_sq_real, inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm v w]
    field_simp [hw2]
    ring
  nlinarith [norm_nonneg (householderLinearMap w v), norm_nonneg v]

theorem householder_involutive (w : Space24) (hw : w ≠ 0) :
    Function.Involutive (householderLinearMap w) := by
  intro v
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  rw [householderLinearMap_apply, householderLinearMap_apply, inner_sub_right,
    inner_smul_right, real_inner_self_eq_norm_sq]
  have hcoeff : 2 * (inner ℝ w v - 2 * inner ℝ w v / ‖w‖ ^ 2 * ‖w‖ ^ 2) / ‖w‖ ^ 2 =
      -(2 * inner ℝ w v / ‖w‖ ^ 2) := by
    field_simp [hw2]
    ring
  rw [hcoeff, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- Householder orthogonal reflection `Space24 ≃ₗᵢ[ℝ] Space24` across `w⊥` (`w ≠ 0`). -/
def householderEquiv (w : Space24) (hw : w ≠ 0) : Space24 ≃ₗᵢ[ℝ] Space24 :=
  { LinearEquiv.ofInvolutive (householderLinearMap w) (householder_involutive w hw) with
    norm_map' := householder_norm w hw }

theorem exists_linearIsometryEquiv_unit_to_basisFirst {a : Space24} (ha : ‖a‖ = 1) :
    ∃ U : Space24 ≃ₗᵢ[ℝ] Space24, U a = basisFirst := by
  by_cases h : a = basisFirst
  · exact ⟨LinearIsometryEquiv.refl ℝ Space24, h⟩
  · let w : Space24 := a - basisFirst
    have hw : w ≠ 0 := sub_ne_zero.mpr h
    refine ⟨householderEquiv w hw, ?_⟩
    change householderLinearMap w a = basisFirst
    rw [householderLinearMap_apply]
    have hw_sq : ‖w‖ ^ 2 = 2 * (1 - inner ℝ basisFirst a) := by
      dsimp only [w]
      rw [norm_sub_sq_real, ha, norm_basisFirst, real_inner_comm a basisFirst]
      ring
    have hwa : 2 * inner ℝ w a = ‖w‖ ^ 2 := by
      rw [hw_sq]
      dsimp only [w]
      rw [inner_sub_left, real_inner_self_eq_norm_sq, ha]
      ring
    have hw2_ne : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
    rw [hwa, div_self hw2_ne, one_smul]
    dsimp only [w]
    abel

theorem exists_linearIsometryEquiv_unit_to_unit {a b : Space24} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ U : Space24 ≃ₗᵢ[ℝ] Space24, U a = b := by
  rcases exists_linearIsometryEquiv_unit_to_basisFirst ha with ⟨Ua, hUa⟩
  rcases exists_linearIsometryEquiv_unit_to_basisFirst hb with ⟨Ub, hUb⟩
  refine ⟨Ua.trans Ub.symm, ?_⟩
  simp only [LinearIsometryEquiv.trans_apply, hUa]
  rw [← hUb]
  exact Ub.symm_apply_apply b

/-! ## Exact 8D Spherical-Cap Cone Volume inside `B⁸ \ {0}` -/

/-- Punctured closed unit ball `B⁸ \ {0}` in `ℝ⁸`. -/
def b24Ball : Set Space24 := Metric.closedBall 0 1 \ {0}

theorem measurableSet_b24Ball : MeasurableSet b24Ball :=
  measurableSet_closedBall.diff (measurableSet_singleton 0)

theorem volume_b24Ball_eq :
    volume b24Ball = volume (Metric.closedBall (0 : Space24) 1) :=
  measure_sdiff_null (measure_singleton 0)

theorem volume_b24Ball_lt_top : volume b24Ball < ⊤ := by
  rw [volume_b24Ball_eq]
  exact measure_closedBall_lt_top

theorem volume_b24Ball_toReal_pos : 0 < (volume b24Ball).toReal := by
  rw [volume_b24Ball_eq]
  have hpos : 0 < volume (Metric.closedBall (0 : Space24) 1) :=
    (Metric.measure_ball_pos volume (0 : Space24) zero_lt_one).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  exact ENNReal.toReal_pos hpos.ne' measure_closedBall_lt_top.ne

/-- Seven-dimensional spheres have Lebesgue measure `0` in `ℝ⁷`. -/
private theorem volume_sphere_nine (r : ℝ) :
    volume (Metric.sphere (0 : Space23) r) = 0 := by
  rcases lt_trichotomy r 0 with hr_neg | rfl | hr_pos
  · rw [Metric.sphere_eq_empty_of_neg hr_neg, measure_empty]
  · simp
  · have hsub : Metric.sphere (0 : Space23) r =
        Metric.closedBall (0 : Space23) r \ Metric.ball (0 : Space23) r := by
      ext z
      rw [Metric.mem_sphere, Set.mem_sdiff, Metric.mem_closedBall, Metric.mem_ball, not_lt]
      exact ⟨fun h => ⟨h.le, h.ge⟩, fun ⟨h1, h2⟩ => le_antisymm h1 h2⟩
    rw [hsub, measure_sdiff Metric.ball_subset_closedBall measurableSet_ball.nullMeasurableSet
      measure_ball_lt_top.ne,
      Measure.addHaar_closedBall volume (0 : Space23) hr_pos.le,
      Measure.addHaar_ball_of_pos volume (0 : Space23) hr_pos, tsub_self]

/-- Ten-dimensional spherical cap fraction
`capFrac24(c) = (1 / π) * (arccos c - c √(1 - c²) (1 + 2/3 (1 - c²) + 8/15 (1 - c²)² + 16/35 (1 - c²)³))`. -/
def capFrac24 (c : ℝ) : ℝ :=
  (1 / Real.pi) * (Real.arccos c -
    c * Real.sqrt (1 - c ^ 2) *
      (1 + (2 / 3 : ℝ) * (1 - c ^ 2) + (8 / 15 : ℝ) * (1 - c ^ 2) ^ 2 + (16 / 35 : ℝ) * (1 - c ^ 2) ^ 3 + (128 / 315 : ℝ) * (1 - c ^ 2) ^ 4 + (256 / 693 : ℝ) * (1 - c ^ 2) ^ 5 + (1024 / 3003 : ℝ) * (1 - c ^ 2) ^ 6 + (2048 / 6435 : ℝ) * (1 - c ^ 2) ^ 7 + (32768 / 109395 : ℝ) * (1 - c ^ 2) ^ 8 + (65536 / 230945 : ℝ) * (1 - c ^ 2) ^ 9 + (262144 / 969969 : ℝ) * (1 - c ^ 2) ^ 10))

/-- Angular parameterization `capTheta24(θ) = capFrac24(cos θ)` on `θ ∈ [0, π]`. -/
def capTheta24 (θ : ℝ) : ℝ :=
  (1 / Real.pi) * (θ -
    Real.sin θ * Real.cos θ *
      (1 + (2 / 3 : ℝ) * (Real.sin θ) ^ 2 + (8 / 15 : ℝ) * (Real.sin θ) ^ 4 + (16 / 35 : ℝ) * (Real.sin θ) ^ 6 + (128 / 315 : ℝ) * (Real.sin θ) ^ 8 + (256 / 693 : ℝ) * (Real.sin θ) ^ 10 + (1024 / 3003 : ℝ) * (Real.sin θ) ^ 12 + (2048 / 6435 : ℝ) * (Real.sin θ) ^ 14 + (32768 / 109395 : ℝ) * (Real.sin θ) ^ 16 + (65536 / 230945 : ℝ) * (Real.sin θ) ^ 18 + (262144 / 969969 : ℝ) * (Real.sin θ) ^ 20))

theorem hasDerivAt_capTheta24 (θ : ℝ) :
    HasDerivAt capTheta24 ((524288 / (88179 * Real.pi)) * (Real.sin θ) ^ 22) θ := by
  unfold capTheta24
  have hθ := hasDerivAt_id' θ
  have hsc := (Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_cos θ)
  have hs2 : HasDerivAt (fun t : ℝ => (Real.sin t) ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    simpa using (Real.hasDerivAt_sin θ).fun_pow 2
  have hs4 : HasDerivAt (fun t : ℝ => (Real.sin t) ^ 4) (4 * (Real.sin θ) ^ 3 * Real.cos θ) θ := by
    simpa using (Real.hasDerivAt_sin θ).fun_pow 4
  have hs6 : HasDerivAt (fun t : ℝ => (Real.sin t) ^ 6) (6 * (Real.sin θ) ^ 5 * Real.cos θ) θ := by
    simpa using (Real.hasDerivAt_sin θ).fun_pow 6
  have hs8 : HasDerivAt (fun t : ℝ => (Real.sin t) ^ 8) (8 * (Real.sin θ) ^ 7 * Real.cos θ) θ := by
    simpa using (Real.hasDerivAt_sin θ).fun_pow 8
  have hs10 : HasDerivAt (fun t : ℝ => (Real.sin t) ^ 10) (10 * (Real.sin θ) ^ 9 * Real.cos θ) θ := by
    simpa using (Real.hasDerivAt_sin θ).fun_pow 10
  have hs12 : HasDerivAt (fun t : ℝ => (Real.sin t) ^ 12) (12 * (Real.sin θ) ^ 11 * Real.cos θ) θ := by
    simpa using (Real.hasDerivAt_sin θ).fun_pow 12
  have hs14 : HasDerivAt (fun t : ℝ => (Real.sin t) ^ 14) (14 * (Real.sin θ) ^ 13 * Real.cos θ) θ := by
    simpa using (Real.hasDerivAt_sin θ).fun_pow 14
  have hs16 : HasDerivAt (fun t : ℝ => (Real.sin t) ^ 16) (16 * (Real.sin θ) ^ 15 * Real.cos θ) θ := by
    simpa using (Real.hasDerivAt_sin θ).fun_pow 16
  have hs18 : HasDerivAt (fun t : ℝ => (Real.sin t) ^ 18) (18 * (Real.sin θ) ^ 17 * Real.cos θ) θ := by
    simpa using (Real.hasDerivAt_sin θ).fun_pow 18
  have hs20 : HasDerivAt (fun t : ℝ => (Real.sin t) ^ 20) (20 * (Real.sin θ) ^ 19 * Real.cos θ) θ := by
    simpa using (Real.hasDerivAt_sin θ).fun_pow 20
  have hpoly := (((((((((((hasDerivAt_const θ (1 : ℝ)).add (hs2.const_mul (2 / 3 : ℝ))).add (hs4.const_mul (8 / 15 : ℝ))).add (hs6.const_mul (16 / 35 : ℝ))).add (hs8.const_mul (128 / 315 : ℝ))).add (hs10.const_mul (256 / 693 : ℝ))).add (hs12.const_mul (1024 / 3003 : ℝ))).add (hs14.const_mul (2048 / 6435 : ℝ))).add (hs16.const_mul (32768 / 109395 : ℝ))).add (hs18.const_mul (65536 / 230945 : ℝ))).add (hs20.const_mul (262144 / 969969 : ℝ)))
  have hfull := (hθ.sub (hsc.mul hpoly)).const_mul (1 / Real.pi)
  refine hfull.congr_deriv ?_
  have hcs : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  calc (1 / Real.pi) * (1 -
        ((Real.cos θ * Real.cos θ + Real.sin θ * (-Real.sin θ)) *
          (1 + (2 / 3 : ℝ) * (Real.sin θ) ^ 2 + (8 / 15 : ℝ) * (Real.sin θ) ^ 4 + (16 / 35 : ℝ) * (Real.sin θ) ^ 6 + (128 / 315 : ℝ) * (Real.sin θ) ^ 8 + (256 / 693 : ℝ) * (Real.sin θ) ^ 10 + (1024 / 3003 : ℝ) * (Real.sin θ) ^ 12 + (2048 / 6435 : ℝ) * (Real.sin θ) ^ 14 + (32768 / 109395 : ℝ) * (Real.sin θ) ^ 16 + (65536 / 230945 : ℝ) * (Real.sin θ) ^ 18 + (262144 / 969969 : ℝ) * (Real.sin θ) ^ 20) +
         (Real.sin θ * Real.cos θ) *
          (0 + (2 / 3 : ℝ) * (2 * Real.sin θ * Real.cos θ) + (8 / 15 : ℝ) * (4 * (Real.sin θ) ^ 3 * Real.cos θ) + (16 / 35 : ℝ) * (6 * (Real.sin θ) ^ 5 * Real.cos θ) + (128 / 315 : ℝ) * (8 * (Real.sin θ) ^ 7 * Real.cos θ) + (256 / 693 : ℝ) * (10 * (Real.sin θ) ^ 9 * Real.cos θ) + (1024 / 3003 : ℝ) * (12 * (Real.sin θ) ^ 11 * Real.cos θ) + (2048 / 6435 : ℝ) * (14 * (Real.sin θ) ^ 13 * Real.cos θ) + (32768 / 109395 : ℝ) * (16 * (Real.sin θ) ^ 15 * Real.cos θ) + (65536 / 230945 : ℝ) * (18 * (Real.sin θ) ^ 17 * Real.cos θ) + (262144 / 969969 : ℝ) * (20 * (Real.sin θ) ^ 19 * Real.cos θ))))
    _ = (1 / Real.pi) * (1 - (Real.cos θ) ^ 2 *
          (1 + 2 * (Real.sin θ) ^ 2 + (8 / 3 : ℝ) * (Real.sin θ) ^ 4 + (16 / 5 : ℝ) * (Real.sin θ) ^ 6 + (128 / 35 : ℝ) * (Real.sin θ) ^ 8 + (256 / 63 : ℝ) * (Real.sin θ) ^ 10 + (1024 / 231 : ℝ) * (Real.sin θ) ^ 12 + (2048 / 429 : ℝ) * (Real.sin θ) ^ 14 + (32768 / 6435 : ℝ) * (Real.sin θ) ^ 16 + (65536 / 12155 : ℝ) * (Real.sin θ) ^ 18 + (262144 / 46189 : ℝ) * (Real.sin θ) ^ 20) +
        (Real.sin θ) ^ 2 *
          (1 + (2 / 3 : ℝ) * (Real.sin θ) ^ 2 + (8 / 15 : ℝ) * (Real.sin θ) ^ 4 + (16 / 35 : ℝ) * (Real.sin θ) ^ 6 + (128 / 315 : ℝ) * (Real.sin θ) ^ 8 + (256 / 693 : ℝ) * (Real.sin θ) ^ 10 + (1024 / 3003 : ℝ) * (Real.sin θ) ^ 12 + (2048 / 6435 : ℝ) * (Real.sin θ) ^ 14 + (32768 / 109395 : ℝ) * (Real.sin θ) ^ 16 + (65536 / 230945 : ℝ) * (Real.sin θ) ^ 18 + (262144 / 969969 : ℝ) * (Real.sin θ) ^ 20)) := by ring
    _ = (524288 / (88179 * Real.pi)) * (Real.sin θ) ^ 22 := by rw [hcs]; ring

/-- Antiderivative of `(sin θ)^24` vanishing at `0`. -/
def sinPow24Prim (θ : ℝ) : ℝ :=
  (676039 * Real.pi / 4194304) * capTheta24 θ - (1 / 24 : ℝ) * (Real.sin θ) ^ 23 * Real.cos θ

theorem hasDerivAt_sinPow24Prim (θ : ℝ) :
    HasDerivAt sinPow24Prim ((Real.sin θ) ^ 24) θ := by
  unfold sinPow24Prim
  have h1 := (hasDerivAt_capTheta24 θ).const_mul (676039 * Real.pi / 4194304)
  have hs23 : HasDerivAt (fun t : ℝ => (Real.sin t) ^ 23) (23 * (Real.sin θ) ^ 22 * Real.cos θ) θ := by
    simpa using (Real.hasDerivAt_sin θ).fun_pow 23
  have h2 := ((hs23.const_mul (1 / 24 : ℝ)).mul (Real.hasDerivAt_cos θ))
  refine (h1.sub h2).congr_deriv ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hcs : (Real.cos θ) ^ 2 = 1 - (Real.sin θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  have hfirst : (676039 * Real.pi / 4194304) * ((524288 / (88179 * Real.pi)) * (Real.sin θ) ^ 22) =
      (23 / 24 : ℝ) * (Real.sin θ) ^ 22 := by
    field_simp [hpi]; ring
  rw [hfirst]
  calc (23 / 24 : ℝ) * (Real.sin θ) ^ 22 -
        (((1 / 24 : ℝ) * (23 * (Real.sin θ) ^ 22 * Real.cos θ)) * Real.cos θ +
          ((1 / 24 : ℝ) * (Real.sin θ) ^ 23) * (-Real.sin θ))
    _ = (23 / 24 : ℝ) * (Real.sin θ) ^ 22 * (1 - (Real.cos θ) ^ 2) +
          (1 / 24 : ℝ) * (Real.sin θ) ^ 24 := by ring
    _ = (Real.sin θ) ^ 24 := by rw [hcs]; ring
theorem capTheta24_eq_capFrac24_cos {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    capTheta24 θ = capFrac24 (Real.cos θ) := by
  unfold capTheta24 capFrac24
  have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 hpi
  have h1c2 : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq θ]
  rw [Real.arccos_cos h0 hpi, h1c2, Real.sqrt_sq hsin_nn]
  ring

theorem capFrac24_nonneg {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) : 0 ≤ capFrac24 c := by
  let θ : ℝ := Real.arccos c
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg c
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi c
  have hcos : Real.cos θ = c := Real.cos_arccos hc1 hc2
  rw [← hcos, ← capTheta24_eq_capFrac24_cos hθ0 hθpi]
  have hmono : MonotoneOn capTheta24 (Set.Icc 0 θ) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 θ)
      (fun u _ => (hasDerivAt_capTheta24 u).continuousAt.continuousWithinAt)
      (fun u _ => (hasDerivAt_capTheta24 u).hasDerivWithinAt) ?_
    intro u _
    positivity
  have hz : capTheta24 0 = 0 := by unfold capTheta24; simp
  rw [← hz]
  exact hmono ⟨le_rfl, hθ0⟩ ⟨hθ0, le_rfl⟩ hθ0

private theorem lintegral_Icc_indicator_eq_intervalIntegral {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_nn : ∀ t ∈ Set.Icc a b, 0 ≤ f t) :
    (∫⁻ t : ℝ, ENNReal.ofReal ((Set.Icc a b).indicator f t)) =
      ENNReal.ofReal (∫ t in a..b, f t) := by
  let g : ℝ → ℝ := (Set.Icc a b).indicator f
  have hg_nn : 0 ≤ᵐ[volume] g := Filter.Eventually.of_forall fun t => by
    dsimp only [g]
    by_cases ht : t ∈ Set.Icc a b
    · rw [Set.indicator_of_mem ht]; exact hf_nn t ht
    · simp [ht]
  have hg_int : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hf_cont.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn]
  congr 1
  dsimp only [g]
  rw [MeasureTheory.integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]

/-- Volume of `Metric.closedBall (0 : Space24) 1` in terms of `V₇ = volume (Metric.ball (0 : Space23) 1)`. -/
theorem volume_closedBall_23 :
    volume (Metric.closedBall (0 : Space24) 1) =
      ENNReal.ofReal (676039 * Real.pi / 4194304) * volume (Metric.ball (0 : Space23) 1) := by
  let T : Set (ℝ × Space23) := {tz | tz.1 ^ 2 + ‖tz.2‖ ^ 2 ≤ 1}
  have hT_meas : MeasurableSet T :=
    (isClosed_le (by fun_prop : Continuous fun tz : ℝ × Space23 => tz.1 ^ 2 + ‖tz.2‖ ^ 2)
      continuous_const).measurableSet
  have hpre : splitCoord24 ⁻¹' T = Metric.closedBall (0 : Space24) 1 := by
    ext y
    simp only [mem_preimage, T, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    have h1 : (splitCoord24 y).1 = y 0 := rfl
    rw [h1, ← norm_sq_splitCoord24 y]
    exact ⟨fun h => by nlinarith [norm_nonneg y], fun h => by nlinarith [norm_nonneg y]⟩
  rw [← hpre, volume_preserving_splitCoord24.measure_preimage hT_meas.nullMeasurableSet,
    Measure.prod_apply hT_meas]
  let f : ℝ → ℝ := fun t => (Real.sqrt (1 - t ^ 2)) ^ 23
  let g : ℝ → ℝ := (Set.Icc (-1 : ℝ) 1).indicator f
  have hfiber : ∀ t : ℝ,
      volume (Prod.mk t ⁻¹' T) = ENNReal.ofReal (g t) * volume (Metric.ball (0 : Space23) 1) := by
    intro t
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have heq : Prod.mk t ⁻¹' T = Metric.closedBall (0 : Space23) (Real.sqrt (1 - t ^ 2)) := by
        ext z
        simp only [mem_preimage, T, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
        constructor
        · intro h; exact (Real.le_sqrt (norm_nonneg z) h1t).mpr (by linarith)
        · intro h
          have hz2 : ‖z‖ ^ 2 ≤ 1 - t ^ 2 := by
            have := sq_le_sq' (by linarith [norm_nonneg z, Real.sqrt_nonneg (1 - t ^ 2)]) h
            rwa [Real.sq_sqrt h1t] at this
          linarith
      rw [heq, Measure.addHaar_closedBall volume (0 : Space23) (Real.sqrt_nonneg _)]
      have hrank : Module.finrank ℝ Space23 = 23 := by simp
      rw [hrank]
      dsimp only [g, f]
      rw [Set.indicator_of_mem ht]
    · have ht2 : 1 < t ^ 2 := by
        by_contra hle; push Not at hle
        have habs : |t| ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
        exact ht (abs_le.mp habs)
      have hempty : Prod.mk t ⁻¹' T = ∅ := by
        ext z
        simp only [mem_preimage, T, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h; nlinarith [sq_nonneg ‖z‖]
      dsimp only [g]
      rw [hempty, measure_empty, Set.indicator_of_notMem ht, ENNReal.ofReal_zero, zero_mul]
  simp_rw [hfiber]
  have hg_meas : Measurable (fun t => ENNReal.ofReal (g t)) :=
    ENNReal.measurable_ofReal.comp (((by fun_prop : Continuous f).measurable).indicator measurableSet_Icc)
  rw [lintegral_mul_const _ hg_meas]
  congr 1
  dsimp only [g]
  rw [lintegral_Icc_indicator_eq_intervalIntegral (by norm_num)
    (by fun_prop : Continuous f).continuousOn (fun t _ => pow_nonneg (Real.sqrt_nonneg _) 23)]
  congr 1
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := Real.pi) (b := 0)
    (f := Real.cos) (f' := fun θ => -Real.sin θ)
    (g := f)
    (fun θ _ => Real.hasDerivAt_cos θ)
    (Real.continuous_sin.neg.continuousOn)
    (by fun_prop : Continuous f)
  rw [Real.cos_pi, Real.cos_zero] at hsub
  rw [← hsub, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
  simp only [Function.comp_apply]
  have htrig :
      (∫ θ in (0 : ℝ)..Real.pi, -(f (Real.cos θ) * (-Real.sin θ))) =
      ∫ θ in (0 : ℝ)..Real.pi, (Real.sin θ) ^ 24 := by
    refine intervalIntegral.integral_congr fun θ hθ => ?_
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    have hsin_nn : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
    have h1c : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    dsimp only [f]
    rw [h1c, Real.sqrt_sq hsin_nn]
    ring
  rw [htrig]
  have hwallis := integral_sin_pow_two_mul 12
  norm_num [Nat.factorial] at hwallis
  rw [hwallis]
  ring

/-- Positive-threshold north-pole cap volume (`0 < c < 1`) inside `b24Ball`. -/
private theorem volume_b24_north_cap_pos {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    volume {y : Space24 | y ∈ b24Ball ∧ c ≤ y 0 / ‖y‖} =
      ENNReal.ofReal (capFrac24 c) * volume b24Ball := by
  have hc_le1 : c ≤ 1 := hc1.le
  have hc_ge_neg1 : -1 ≤ c := by linarith
  have h1c2_pos : 0 < 1 - c ^ 2 := by nlinarith
  let κ : ℝ := Real.sqrt (1 - c ^ 2) / c
  have hκ_pos : 0 < κ := div_pos (Real.sqrt_pos.mpr h1c2_pos) hc0
  have hκ_sq : κ ^ 2 = (1 - c ^ 2) / c ^ 2 := by
    dsimp only [κ]; rw [div_pow, Real.sq_sqrt h1c2_pos.le]
  let T : Set (ℝ × Space23) :=
    {tz | tz.1 ∈ Set.Icc (0 : ℝ) 1 ∧ ‖tz.2‖ ≤ min (Real.sqrt (1 - tz.1 ^ 2)) (κ * tz.1)}
  have hT_meas : MeasurableSet T := by
    have h1 : MeasurableSet {tz : ℝ × Space23 | tz.1 ∈ Set.Icc (0 : ℝ) 1} :=
      measurableSet_Icc.preimage measurable_fst
    have h2 : Continuous (fun tz : ℝ × Space23 => ‖tz.2‖) :=
      continuous_norm.comp continuous_snd
    have h3 : Continuous (fun tz : ℝ × Space23 =>
        min (Real.sqrt (1 - tz.1 ^ 2)) (κ * tz.1)) := by fun_prop
    exact h1.inter (isClosed_le h2 h3).measurableSet
  have hset_eq : {y : Space24 | y ∈ b24Ball ∧ c ≤ y 0 / ‖y‖} = (splitCoord24 ⁻¹' T) \ {0} := by
    ext y
    simp only [b24Ball, T, Metric.mem_closedBall, dist_zero_right, Set.mem_ofPred_eq,
      Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_preimage, Set.mem_Icc]
    have hnorm8 := norm_sq_splitCoord24 y
    have hy0_fst : (splitCoord24 y).1 = y 0 := rfl
    set z : Space23 := (splitCoord24 y).2
    rw [hy0_fst]
    constructor
    · rintro ⟨⟨hy1, hyne⟩, hdiv⟩
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hyne
      have hcy : c * ‖y‖ ≤ y 0 := (le_div_iff₀ hy_pos).mp hdiv
      have hy0_nn : 0 ≤ y 0 := le_trans (mul_nonneg hc0.le hy_pos.le) hcy
      have hy0_le1 : y 0 ≤ 1 := by
        have hsq1 : y 0 ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z‖, hy1, norm_nonneg y]
        nlinarith
      have hz_ball : ‖z‖ ^ 2 ≤ 1 - y 0 ^ 2 := by nlinarith [hy1, norm_nonneg y]
      have hz_cone : ‖z‖ ^ 2 ≤ κ ^ 2 * y 0 ^ 2 := by
        have hcsq : c ^ 2 * (y 0 ^ 2 + ‖z‖ ^ 2) ≤ y 0 ^ 2 := by
          rw [← hnorm8]
          have := mul_self_le_mul_self (mul_nonneg hc0.le hy_pos.le) hcy
          nlinarith
        rw [hκ_sq]
        have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc0
        rw [div_mul_eq_mul_div, le_div_iff₀ hc2_pos]
        linarith
      refine ⟨⟨⟨hy0_nn, hy0_le1⟩, le_min ?_ ?_⟩, hyne⟩
      · have h1y0 : 0 ≤ 1 - y 0 ^ 2 := le_trans (sq_nonneg ‖z‖) hz_ball
        exact (Real.le_sqrt (norm_nonneg z) h1y0).mpr hz_ball
      · have hkt_nn : 0 ≤ κ * y 0 := mul_nonneg hκ_pos.le hy0_nn
        have hsq' : ‖z‖ ^ 2 ≤ (κ * y 0) ^ 2 := by simpa [mul_pow] using hz_cone
        exact (sq_le_sq₀ (norm_nonneg z) hkt_nn).mp hsq'
    · rintro ⟨⟨⟨hy0_nn, hy0_le1⟩, hz_min⟩, hyne⟩
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hyne
      have hz_b : ‖z‖ ≤ Real.sqrt (1 - y 0 ^ 2) := hz_min.trans (min_le_left _ _)
      have hz_c : ‖z‖ ≤ κ * y 0 := hz_min.trans (min_le_right _ _)
      have h1y0 : 0 ≤ 1 - y 0 ^ 2 := by
        have : y 0 ^ 2 ≤ 1 ^ 2 := (sq_le_sq₀ hy0_nn zero_le_one).mpr hy0_le1
        linarith
      have hz_b2 : ‖z‖ ^ 2 ≤ 1 - y 0 ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg z) hz_b
        rwa [← sq, ← sq, Real.sq_sqrt h1y0] at this
      have hz_c2 : ‖z‖ ^ 2 ≤ κ ^ 2 * y 0 ^ 2 := by
        have := mul_self_le_mul_self (norm_nonneg z) hz_c
        nlinarith
      have hy_le1 : ‖y‖ ≤ 1 := by
        have hy2 : ‖y‖ ^ 2 ≤ 1 := by linarith [hnorm8, hz_b2]
        nlinarith [norm_nonneg y]
      refine ⟨⟨hy_le1, hyne⟩, (le_div_iff₀ hy_pos).mpr ?_⟩
      have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc0
      rw [hκ_sq, div_mul_eq_mul_div, le_div_iff₀ hc2_pos] at hz_c2
      have hcsq : (c * ‖y‖) ^ 2 ≤ y 0 ^ 2 := by
        calc (c * ‖y‖) ^ 2 = c ^ 2 * (y 0 ^ 2 + ‖z‖ ^ 2) := by rw [← hnorm8]; ring
          _ ≤ y 0 ^ 2 := by linarith
      exact (sq_le_sq₀ (mul_nonneg hc0.le hy_pos.le) hy0_nn).mp hcsq
  rw [hset_eq, measure_sdiff_null (measure_singleton 0),
    volume_preserving_splitCoord24.measure_preimage hT_meas.nullMeasurableSet,
    Measure.prod_apply hT_meas]
  let f : ℝ → ℝ := fun u => (min (Real.sqrt (1 - u ^ 2)) (κ * u)) ^ 23
  let g : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator f
  let V7 : ENNReal := volume (Metric.ball (0 : Space23) 1)
  have hfiber : ∀ t : ℝ, volume (Prod.mk t ⁻¹' T) = ENNReal.ofReal (g t) * V7 := by
    intro t
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · let rt : ℝ := min (Real.sqrt (1 - t ^ 2)) (κ * t)
      have hrt_nn : 0 ≤ rt := le_min (Real.sqrt_nonneg _) (mul_nonneg hκ_pos.le ht.1)
      have hball : Prod.mk t ⁻¹' T = Metric.closedBall (0 : Space23) rt := by
        ext z
        simp only [T, rt, Set.mem_preimage, Set.mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
        exact ⟨fun h => h.2, fun h => ⟨ht, h⟩⟩
      rw [hball, Measure.addHaar_closedBall volume (0 : Space23) hrt_nn]
      have hrank : Module.finrank ℝ Space23 = 23 := by simp
      rw [hrank]
      dsimp only [g, f, rt, V7]
      rw [Set.indicator_of_mem ht]
    · have hempty : Prod.mk t ⁻¹' T = ∅ := by
        ext z
        simp only [T, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h => ht h.1
      dsimp only [g]
      rw [hempty, measure_empty, Set.indicator_of_notMem ht, ENNReal.ofReal_zero, zero_mul]
  simp_rw [hfiber]
  have hg_meas : Measurable (fun t => ENNReal.ofReal (g t)) :=
    ENNReal.measurable_ofReal.comp (((by fun_prop : Continuous f).measurable).indicator measurableSet_Icc)
  rw [lintegral_mul_const _ hg_meas]
  dsimp only [g]
  rw [lintegral_Icc_indicator_eq_intervalIntegral zero_le_one
    (by fun_prop : Continuous f).continuousOn
    (fun t ht => pow_nonneg (le_min (Real.sqrt_nonneg _) (mul_nonneg hκ_pos.le ht.1)) 23)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((by fun_prop : Continuous f).intervalIntegrable 0 c)
    ((by fun_prop : Continuous f).intervalIntegrable c 1)]
  have hpiece1 : (∫ u in (0 : ℝ)..c, f u) =
      (1 / 24 : ℝ) * c * (Real.sqrt (1 - c ^ 2)) ^ 23 := by
    have hcongr1 : (∫ u in (0 : ℝ)..c, f u) = ∫ u in (0 : ℝ)..c, κ ^ 23 * u ^ 23 := by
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
      dsimp only [f]
      rw [min_eq_right hle]; ring
    rw [hcongr1]
    have hd1 : ∀ u ∈ Set.uIcc (0 : ℝ) c,
        HasDerivAt (fun t : ℝ => κ ^ 23 * (t ^ 24 / 24)) (κ ^ 23 * u ^ 23) u := by
      intro u _
      have hp : HasDerivAt (fun t : ℝ => t ^ 24 / 24) (24 * u ^ (24 - 1) / 24) u :=
        (hasDerivAt_pow 24 u).div_const 24
      refine (hp.const_mul (κ ^ 23)).congr_deriv ?_
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1
      ((by fun_prop : Continuous fun u : ℝ => κ ^ 23 * u ^ 23).intervalIntegrable _ _)]
    dsimp only [κ]
    field_simp [hc0.ne']
    ring
  have hpiece2 : (∫ u in c..(1 : ℝ), f u) =
      (676039 * Real.pi / 4194304) * capFrac24 c - (1 / 24 : ℝ) * c * (Real.sqrt (1 - c ^ 2)) ^ 23 := by
    have hcongr2 : (∫ u in c..(1 : ℝ), f u) =
        ∫ u in c..(1 : ℝ), (Real.sqrt (1 - u ^ 2)) ^ 23 := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le hc_le1] at hu
      have hu_pos : 0 < u := lt_of_lt_of_le hc0 hu.1
      have hku_nn : 0 ≤ κ * u := mul_nonneg hκ_pos.le hu_pos.le
      have hle : Real.sqrt (1 - u ^ 2) ≤ κ * u := by
        refine (Real.sqrt_le_left hku_nn).mpr ?_
        rw [mul_pow, hκ_sq]
        have hc2_pos : 0 < c ^ 2 := sq_pos_of_pos hc0
        rw [div_mul_eq_mul_div, le_div_iff₀ hc2_pos]
        have hc2_le : c ^ 2 ≤ u ^ 2 := by nlinarith [hc0, hu.1]
        nlinarith
      dsimp only [f]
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
      (g := fun u => (Real.sqrt (1 - u ^ 2)) ^ 23)
      (fun θ _ => Real.hasDerivAt_cos θ)
      (Real.continuous_sin.neg.continuousOn)
      (by fun_prop)
    rw [hcosα, Real.cos_zero] at hsub
    rw [← hsub, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    simp only [Function.comp_apply]
    have htrig :
        (∫ θ in (0 : ℝ)..α, -(((Real.sqrt (1 - (Real.cos θ) ^ 2)) ^ 23) * (-Real.sin θ))) =
        ∫ θ in (0 : ℝ)..α, (Real.sin θ) ^ 24 := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le hα0] at hθ
      have hsin_nn : 0 ≤ Real.sin θ :=
        Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans hαpi)
      have h1cos : 1 - (Real.cos θ) ^ 2 = (Real.sin θ) ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq θ]
      rw [h1cos, Real.sqrt_sq hsin_nn]
      ring
    rw [htrig, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ => hasDerivAt_sinPow24Prim θ)
      ((by fun_prop : Continuous fun θ : ℝ => (Real.sin θ) ^ 24).intervalIntegrable _ _)]
    have hz0 : sinPow24Prim 0 = 0 := by unfold sinPow24Prim capTheta24; simp
    rw [hz0, sub_zero]
    unfold sinPow24Prim
    rw [capTheta24_eq_capFrac24_cos hα0 hαpi, hcosα, hsinα]
    ring
  rw [hpiece1, hpiece2]
  have hsum : (1 / 24 : ℝ) * c * (Real.sqrt (1 - c ^ 2)) ^ 23 +
      ((676039 * Real.pi / 4194304) * capFrac24 c - (1 / 24 : ℝ) * c * (Real.sqrt (1 - c ^ 2)) ^ 23) =
      capFrac24 c * (676039 * Real.pi / 4194304) := by ring
  rw [hsum, ENNReal.ofReal_mul (capFrac24_nonneg hc_ge_neg1 hc_le1), mul_assoc,
    volume_b24Ball_eq, volume_closedBall_23]

/-- Cone surface `{y ∈ b24Ball | y₀ / ‖y‖ = c}` has 8D measure `0` for `c ≠ 0`. -/
private theorem volume_b24_cone_surface_zero {c : ℝ} (hc : c ≠ 0) :
    volume {y : Space24 | y ∈ b24Ball ∧ y 0 / ‖y‖ = c} = 0 := by
  by_cases hc1 : 1 < |c|
  · have hempty : {y : Space24 | y ∈ b24Ball ∧ y 0 / ‖y‖ = c} = ∅ := by
      ext y
      simp only [b24Ball, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hy heq
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy.2
      have habs0 : |y 0| ≤ ‖y‖ := abs_coord_le_norm24 y 0
      have : |c| ≤ 1 := by
        rw [← heq, abs_div, abs_of_pos hy_pos]
        exact (div_le_one hy_pos).mpr habs0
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
    let S : Set (ℝ × Space23) := {tz | ‖tz.2‖ = κ * |tz.1|}
    have hS_meas : MeasurableSet S := by
      have h1 : Continuous (fun tz : ℝ × Space23 => ‖tz.2‖) := continuous_norm.comp continuous_snd
      have h2 : Continuous (fun tz : ℝ × Space23 => κ * |tz.1|) := by fun_prop
      exact (isClosed_eq h1 h2).measurableSet
    have hsub : {y : Space24 | y ∈ b24Ball ∧ y 0 / ‖y‖ = c} ⊆ splitCoord24 ⁻¹' S := by
      rintro y ⟨⟨_, hyne⟩, heq⟩
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hyne
      have hy0 : y 0 = c * ‖y‖ := (div_eq_iff hy_pos.ne').mp heq
      have h8 := norm_sq_splitCoord24 y
      change ‖(splitCoord24 y).2‖ = κ * |y 0|
      have hκ_nn : 0 ≤ κ := div_nonneg (Real.sqrt_nonneg _) (abs_pos.mpr hc).le
      have hrhs_nn : 0 ≤ κ * |y 0| := mul_nonneg hκ_nn (abs_nonneg _)
      have hsq_eq : ‖(splitCoord24 y).2‖ ^ 2 = (κ * |y 0|) ^ 2 := by
        have hz2 : ‖(splitCoord24 y).2‖ ^ 2 = ‖y‖ ^ 2 - (c * ‖y‖) ^ 2 := by
          rw [← hy0]; linarith
        rw [hz2, mul_pow κ, sq_abs, hκ_sq, hy0]
        have hc2_ne : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
        field_simp [hc2_ne]
      exact (sq_eq_sq₀ (norm_nonneg _) hrhs_nn).mp hsq_eq
    refine measure_mono_null hsub ?_
    rw [volume_preserving_splitCoord24.measure_preimage hS_meas.nullMeasurableSet,
      Measure.prod_apply hS_meas]
    have hfiber0 : ∀ t : ℝ, volume (Prod.mk t ⁻¹' S) = 0 := by
      intro t
      have hsph : Prod.mk t ⁻¹' S = Metric.sphere (0 : Space23) (κ * |t|) := by
        ext z; rw [Set.mem_preimage, Metric.mem_sphere, dist_zero_right]; rfl
      rw [hsph, volume_sphere_nine]
    simp [hfiber0]

/-- **Full 8D North-Pole Cap Volume Theorem**:
For all `c ∈ (-1, 1]`, `volume {y ∈ b24Ball | c ≤ y 0 / ‖y‖} = ENNReal.ofReal (capFrac24 c) * volume b24Ball`. -/
theorem volume_b24_north_cap_eq {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {y : Space24 | y ∈ b24Ball ∧ c ≤ y 0 / ‖y‖} =
      ENNReal.ofReal (capFrac24 c) * volume b24Ball := by
  have hVb_ne_top : volume b24Ball ≠ ⊤ := volume_b24Ball_lt_top.ne
  rcases lt_trichotomy c 0 with hc_neg | rfl | hc_pos
  · have hmc_pos : 0 < -c := by linarith
    have hmc_lt1 : -c < 1 := by linarith
    let A_ge : Set Space24 := {y | y ∈ b24Ball ∧ c ≤ y 0 / ‖y‖}
    let A_lt : Set Space24 := {y | y ∈ b24Ball ∧ y 0 / ‖y‖ < c}
    let B_gt : Set Space24 := {y | y ∈ b24Ball ∧ -c < y 0 / ‖y‖}
    let B_ge : Set Space24 := {y | y ∈ b24Ball ∧ -c ≤ y 0 / ‖y‖}
    let B_eq : Set Space24 := {y | y ∈ b24Ball ∧ y 0 / ‖y‖ = -c}
    have hmeas_div : Measurable (fun y : Space24 => y 0 / ‖y‖) :=
      ((PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable).div continuous_norm.measurable
    have hA_lt_meas : MeasurableSet A_lt :=
      measurableSet_b24Ball.inter (measurableSet_lt hmeas_div measurable_const)
    have hB_gt_meas : MeasurableSet B_gt :=
      measurableSet_b24Ball.inter (measurableSet_lt measurable_const hmeas_div)
    have hunion_A : b24Ball = A_ge ∪ A_lt := by
      ext y
      simp only [A_ge, A_lt, Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun hy => (le_or_gt c (y 0 / ‖y‖)).imp (fun h => ⟨hy, h⟩) (fun h => ⟨hy, h⟩),
        fun h => h.elim And.left And.left⟩
    have hdisj_A : Disjoint A_ge A_lt := by
      rw [Set.disjoint_left]; rintro y ⟨_, h1⟩ ⟨_, h2⟩; linarith
    have hpre_neg : negIsometry24 ⁻¹' B_gt = A_lt := by
      ext y
      simp only [negIsometry24_apply, B_gt, A_lt, b24Ball,
        Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
        Metric.mem_closedBall, dist_zero_right, norm_neg, neg_eq_zero, PiLp.neg_apply]
      constructor <;> rintro ⟨hy, hlt⟩ <;> refine ⟨hy, ?_⟩
      · rw [neg_div] at hlt; linarith
      · rw [neg_div]; linarith
    have hvol_Alt_Bgt : volume A_lt = volume B_gt := by
      rw [← hpre_neg, negIsometry24.measurePreserving.measure_preimage hB_gt_meas.nullMeasurableSet]
    have hB_ge_eq : B_ge = B_gt ∪ B_eq := by
      ext y
      simp only [B_ge, B_gt, B_eq, Set.mem_union, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hy, hle⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl ⟨hy, hlt⟩
        · exact Or.inr ⟨hy, heq.symm⟩
      · rintro (⟨hy, hlt⟩ | ⟨hy, heq⟩)
        · exact ⟨hy, hlt.le⟩
        · exact ⟨hy, heq.ge⟩
    have hBeq_zero : volume B_eq = 0 := volume_b24_cone_surface_zero hmc_pos.ne'
    have hvol_Bgt : volume B_gt = ENNReal.ofReal (capFrac24 (-c)) * volume b24Ball := by
      have h1 : volume B_ge = volume B_gt := by
        rw [hB_ge_eq]
        exact le_antisymm
          ((measure_union_le B_gt B_eq).trans (by rw [hBeq_zero, add_zero]))
          (measure_mono Set.subset_union_left)
      rw [← h1]
      exact volume_b24_north_cap_pos hmc_pos hmc_lt1
    have hsum_vol : volume b24Ball =
        volume A_ge + ENNReal.ofReal (capFrac24 (-c)) * volume b24Ball := by
      calc volume b24Ball = volume (A_ge ∪ A_lt) := by rw [← hunion_A]
        _ = volume A_ge + volume A_lt := measure_union hdisj_A hA_lt_meas
        _ = volume A_ge + volume B_gt := by rw [hvol_Alt_Bgt]
        _ = volume A_ge + ENNReal.ofReal (capFrac24 (-c)) * volume b24Ball := by rw [hvol_Bgt]
    have hcap_sum : capFrac24 c + capFrac24 (-c) = 1 := by
      unfold capFrac24
      rw [Real.arccos_neg, neg_sq]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hpi]
      ring
    have hfin : ENNReal.ofReal (capFrac24 (-c)) * volume b24Ball ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hVb_ne_top
    have hqvol : volume b24Ball =
        ENNReal.ofReal (capFrac24 c) * volume b24Ball +
          ENNReal.ofReal (capFrac24 (-c)) * volume b24Ball := by
      rw [← add_mul, ← ENNReal.ofReal_add (capFrac24_nonneg hc1.le hc2)
        (capFrac24_nonneg (by linarith) hmc_lt1.le), hcap_sum, ENNReal.ofReal_one, one_mul]
    have hsum_vol' : ENNReal.ofReal (capFrac24 c) * volume b24Ball +
        ENNReal.ofReal (capFrac24 (-c)) * volume b24Ball =
        volume A_ge + ENNReal.ofReal (capFrac24 (-c)) * volume b24Ball := by
      calc ENNReal.ofReal (capFrac24 c) * volume b24Ball +
            ENNReal.ofReal (capFrac24 (-c)) * volume b24Ball
        _ = volume b24Ball := hqvol.symm
        _ = volume A_ge + ENNReal.ofReal (capFrac24 (-c)) * volume b24Ball := hsum_vol
    exact (ENNReal.add_left_inj hfin).mp hsum_vol'.symm
  · -- Threshold `c = 0`: half of `b24Ball` via `y ↦ -y`.
    let A_pos : Set Space24 := {y | y ∈ b24Ball ∧ 0 < y 0 / ‖y‖}
    let A_neg : Set Space24 := {y | y ∈ b24Ball ∧ y 0 / ‖y‖ < 0}
    let A_zero : Set Space24 := {y | y ∈ b24Ball ∧ y 0 = 0}
    let A_ge : Set Space24 := {y | y ∈ b24Ball ∧ (0 : ℝ) ≤ y 0 / ‖y‖}
    have hmeas_div : Measurable (fun y : Space24 => y 0 / ‖y‖) :=
      ((PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable).div continuous_norm.measurable
    have hA_pos_meas : MeasurableSet A_pos :=
      measurableSet_b24Ball.inter (measurableSet_lt measurable_const hmeas_div)
    have hA_neg_meas : MeasurableSet A_neg :=
      measurableSet_b24Ball.inter (measurableSet_lt hmeas_div measurable_const)
    have hA_zero_vol : volume A_zero = 0 := by
      let Z : Set (ℝ × Space23) := {0} ×ˢ Set.univ
      have hZ_meas : MeasurableSet Z := (measurableSet_singleton 0).prod MeasurableSet.univ
      have hsub : A_zero ⊆ splitCoord24 ⁻¹' Z := fun _ ⟨_, hy0⟩ => ⟨hy0, trivial⟩
      refine measure_mono_null hsub ?_
      rw [volume_preserving_splitCoord24.measure_preimage hZ_meas.nullMeasurableSet,
        Measure.prod_prod, measure_singleton, zero_mul]
    have hA_ge_vol : volume A_ge = volume A_pos := by
      have hun : A_ge = A_pos ∪ A_zero := by
        ext y
        simp only [A_ge, A_pos, A_zero, b24Ball, Set.mem_union, Set.mem_ofPred_eq,
          Set.mem_sdiff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨hy1, hyne⟩, hle⟩
          have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hyne
          rcases lt_or_eq_of_le hle with hlt | heq
          · exact Or.inl ⟨⟨hy1, hyne⟩, hlt⟩
          · have hy0 : y 0 = 0 := by
              have := (div_eq_iff hy_pos.ne').mp heq.symm
              linarith
            exact Or.inr ⟨⟨hy1, hyne⟩, hy0⟩
        · rintro (⟨hy, hlt⟩ | ⟨hy, hy0⟩)
          · exact ⟨hy, hlt.le⟩
          · rw [hy0, zero_div]; exact ⟨hy, le_rfl⟩
      rw [hun]
      exact le_antisymm
        ((measure_union_le A_pos A_zero).trans (by rw [hA_zero_vol, add_zero]))
        (measure_mono Set.subset_union_left)
    have hpre_neg : negIsometry24 ⁻¹' A_pos = A_neg := by
      ext y
      simp only [negIsometry24_apply, A_pos, A_neg, b24Ball,
        Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
        Metric.mem_closedBall, dist_zero_right, norm_neg, neg_eq_zero, PiLp.neg_apply]
      constructor <;> rintro ⟨hy, hlt⟩ <;> refine ⟨hy, ?_⟩
      · rw [neg_div] at hlt; linarith
      · rw [neg_div]; linarith
    have hvol_eq : volume A_neg = volume A_pos := by
      rw [← hpre_neg, negIsometry24.measurePreserving.measure_preimage hA_pos_meas.nullMeasurableSet]
    have hdisj : Disjoint A_ge A_neg := by
      rw [Set.disjoint_left]; rintro y ⟨_, h1⟩ ⟨_, h2⟩; linarith
    have hunion : b24Ball = A_ge ∪ A_neg := by
      ext y
      simp only [A_ge, A_neg, Set.mem_union, Set.mem_ofPred_eq]
      exact ⟨fun hy => (le_or_gt 0 (y 0 / ‖y‖)).imp (fun h => ⟨hy, h⟩) (fun h => ⟨hy, h⟩),
        fun h => h.elim And.left And.left⟩
    have h2vol : volume b24Ball = 2 * volume A_ge := by
      calc volume b24Ball = volume (A_ge ∪ A_neg) := by rw [← hunion]
        _ = volume A_ge + volume A_neg := measure_union hdisj hA_neg_meas
        _ = volume A_ge + volume A_ge := by rw [hvol_eq, ← hA_ge_vol]
        _ = 2 * volume A_ge := (two_mul _).symm
    have hcap0 : capFrac24 0 = 1 / 2 := by
      unfold capFrac24
      rw [Real.arccos_zero]
      field_simp [Real.pi_ne_zero]; ring
    rw [hcap0]
    have hhalf : volume b24Ball = 2 * (ENNReal.ofReal (1 / 2) * volume b24Ball) := by
      rw [← mul_assoc]
      have h2 : (2 : ENNReal) * ENNReal.ofReal (1 / 2) = 1 := by
        have : (2 : ENNReal) = ENNReal.ofReal 2 := by norm_num
        rw [this, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
      rw [h2, one_mul]
    rw [hhalf] at h2vol
    exact (ENNReal.mul_right_inj (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)).mp
      (by simpa [mul_comm] using h2vol.symm)
  · rcases eq_or_lt_of_le hc2 with rfl | hc_lt1
    · have hcap1 : capFrac24 1 = 0 := by
        unfold capFrac24; rw [Real.arccos_one]; norm_num
      rw [hcap1, ENNReal.ofReal_zero, zero_mul]
      let Z7 : Set (ℝ × Space23) := Set.univ ×ˢ {0}
      have hZ7_meas : MeasurableSet Z7 := MeasurableSet.univ.prod (measurableSet_singleton 0)
      have hsub : {y : Space24 | y ∈ b24Ball ∧ 1 ≤ y 0 / ‖y‖} ⊆ splitCoord24 ⁻¹' Z7 := by
        rintro y ⟨⟨_, hyne⟩, h1⟩
        have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hyne
        have hy0 : ‖y‖ ≤ y 0 := by simpa using (le_div_iff₀ hy_pos).mp h1
        have h8 := norm_sq_splitCoord24 y
        have hz0 : ‖(splitCoord24 y).2‖ = 0 := by
          have hz2 : ‖(splitCoord24 y).2‖ ^ 2 ≤ 0 := by nlinarith [hy_pos]
          nlinarith [norm_nonneg (splitCoord24 y).2, sq_nonneg ‖(splitCoord24 y).2‖]
        exact ⟨trivial, norm_eq_zero.mp hz0⟩
      refine measure_mono_null hsub ?_
      rw [volume_preserving_splitCoord24.measure_preimage hZ7_meas.nullMeasurableSet,
        Measure.prod_prod, measure_singleton, mul_zero]
    · exact volume_b24_north_cap_pos hc_pos hc_lt1

/-- **General 8D Spherical-Cap Cone Volume Theorem**:
For every unit vector `a ∈ S⁷` (`‖a‖ = 1`) and `c ∈ (-1, 1]`,
`volume {y ∈ b24Ball | c ≤ ⟨a, y⟩ / ‖y‖} = ENNReal.ofReal (capFrac24 c) * volume b24Ball`. -/
theorem volume_b24_cap_eq (a : Space24) (ha : ‖a‖ = 1) {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {y : Space24 | y ∈ b24Ball ∧ c ≤ inner ℝ a y / ‖y‖} =
      ENNReal.ofReal (capFrac24 c) * volume b24Ball := by
  rcases exists_linearIsometryEquiv_unit_to_basisFirst ha with ⟨U, hU⟩
  let S₀ : Set Space24 := {u | u ∈ b24Ball ∧ c ≤ u 0 / ‖u‖}
  have hS₀_meas : MeasurableSet S₀ := by
    have hdiv : Measurable (fun u : Space24 => u 0 / ‖u‖) :=
      ((PiLp.continuous_apply 2 (fun _ => ℝ) 0).measurable).div continuous_norm.measurable
    exact measurableSet_b24Ball.inter (measurableSet_le measurable_const hdiv)
  have hpre : U ⁻¹' S₀ = {y : Space24 | y ∈ b24Ball ∧ c ≤ inner ℝ a y / ‖y‖} := by
    ext y
    have h0 : U y = 0 ↔ y = 0 := by rw [← norm_eq_zero, U.norm_map, norm_eq_zero]
    have hin : (U y) 0 = inner ℝ a y := by
      rw [← inner_basisFirst (U y), ← hU, U.inner_map_map]
    simp only [S₀, b24Ball, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_sdiff,
      Set.mem_singleton_iff, Metric.mem_closedBall, dist_zero_right, U.norm_map, h0, hin]
  rw [← hpre, U.measurePreserving.measure_preimage hS₀_meas.nullMeasurableSet]
  exact volume_b24_north_cap_eq hc1 hc2

/-! ## Layer-Cake Rotational Average on `b24Ball` -/

/-- **Single-Vector Rotational Average on `B⁸ \ {0}`**:
For all `ξ ∈ ℝ⁸`, `∫ y in b24Ball, cos ⟨ξ, ‖y‖⁻¹ • y⟩ = omega24 ‖ξ‖ * (volume b24Ball).toReal`. -/
theorem setIntegral_b24_cos_unit (ξ : Space24) :
    (∫ y in b24Ball, Real.cos (inner ℝ ξ (‖y‖⁻¹ • y))) =
      omega24 ‖ξ‖ * (volume b24Ball).toReal := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [Measure.real]
  · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    let x : ℝ := ‖ξ‖
    let a : Space24 := ‖ξ‖⁻¹ • ξ
    have ha_norm : ‖a‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξ_pos), inv_mul_cancel₀ hξ_pos.ne']
    let Y : Space24 → ℝ := fun y => inner ℝ a y / ‖y‖
    have hY_meas : Measurable Y :=
      ((continuous_const.inner continuous_id).measurable).div continuous_norm.measurable
    have hinner_eq : ∀ y ∈ b24Ball, inner ℝ ξ (‖y‖⁻¹ • y) = x * Y y := by
      intro y _
      have hξ_eq : ξ = x • a := by
        dsimp only [x, a]; rw [smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
      conv_lhs => rw [hξ_eq]
      rw [real_inner_smul_left, real_inner_smul_right]
      dsimp only [Y]; ring
    have hY_bounds : ∀ y ∈ b24Ball, -1 ≤ Y y ∧ Y y ≤ 1 := by
      intro y hy
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy.2
      have habs : |Y y| ≤ 1 := by
        dsimp only [Y]
        rw [abs_div, abs_of_pos hy_pos, div_le_one hy_pos]
        calc |inner ℝ a y| ≤ ‖a‖ * ‖y‖ := abs_real_inner_le_norm a y
          _ = ‖y‖ := by rw [ha_norm, one_mul]
      exact abs_le.mp habs
    let I : Set ℝ := Set.Ioc (-1 : ℝ) 1
    let S_le : Set (Space24 × ℝ) := {p | p.2 ≤ Y p.1}
    have hS_le_meas : MeasurableSet S_le :=
      measurableSet_le measurable_snd (hY_meas.comp measurable_fst)
    let F : Space24 × ℝ → ℝ := S_le.indicator (fun p => -x * Real.sin (x * p.2))
    have hF_meas : Measurable F :=
      (measurable_const.mul (Real.continuous_sin.measurable.comp
        (measurable_const.mul measurable_snd))).indicator hS_le_meas
    have hprod_lt_top : (volume.prod volume) (b24Ball ×ˢ I) < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top volume_b24Ball_lt_top measure_Ioc_lt_top
    have hF_int : IntegrableOn F (b24Ball ×ˢ I) (volume.prod volume) := by
      refine Measure.integrableOn_of_bounded hprod_lt_top.ne hF_meas.aestronglyMeasurable
        (M := x) (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [F]
      by_cases hp : p ∈ S_le
      · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hξ_pos]
        exact mul_le_of_le_one_right hξ_pos.le (Real.abs_sin_le_one _)
      · rw [Set.indicator_of_notMem hp, norm_zero]; exact hξ_pos.le
    have hfiber_y : ∀ y ∈ b24Ball, (∫ c in I, F (y, c)) = Real.cos (x * Y y) - Real.cos x := by
      intro y hy
      obtain ⟨hY1, hY2⟩ := hY_bounds y hy
      have hF_y : (fun c : ℝ => F (y, c)) =
          (Set.Iic (Y y)).indicator (fun c => -x * Real.sin (x * c)) := by
        ext c; simp [F, S_le, Set.indicator_apply]
      rw [hF_y, MeasureTheory.setIntegral_indicator measurableSet_Iic]
      have hinter : I ∩ Set.Iic (Y y) = Set.Ioc (-1) (Y y) := by
        ext c
        simp only [I, mem_inter_iff, mem_Ioc, mem_Iic]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h3⟩ => ⟨⟨h1, h3.trans hY2⟩, h3⟩⟩
      rw [hinter, ← intervalIntegral.integral_of_le hY1]
      have hderiv : ∀ c ∈ Set.uIcc (-1 : ℝ) (Y y),
          HasDerivAt (fun u : ℝ => Real.cos (x * u)) (-x * Real.sin (x * c)) c := by
        intro c _
        have h1 : HasDerivAt (fun u : ℝ => x * u) x c := by
          simpa using (hasDerivAt_id' c).const_mul x
        convert h1.cos using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun c : ℝ => -x * Real.sin (x * c)).intervalIntegrable _ _)]
      rw [mul_neg_one, Real.cos_neg]
    have hLHS :
        (∫ p in b24Ball ×ˢ I, F p ∂(volume.prod volume)) =
          (∫ y in b24Ball, Real.cos (inner ℝ ξ (‖y‖⁻¹ • y))) -
            Real.cos x * (volume b24Ball).toReal := by
      rw [MeasureTheory.setIntegral_prod F hF_int,
        MeasureTheory.setIntegral_congr_fun measurableSet_b24Ball hfiber_y]
      have hcos_int : IntegrableOn (fun y => Real.cos (x * Y y)) b24Ball volume := by
        have hm : Measurable (fun y => Real.cos (x * Y y)) :=
          Real.continuous_cos.measurable.comp (measurable_const.mul hY_meas)
        refine Measure.integrableOn_of_bounded volume_b24Ball_lt_top.ne hm.aestronglyMeasurable
          (M := 1) (Filter.Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
      have hconst_int : IntegrableOn (fun _ : Space24 => Real.cos x) b24Ball volume :=
        integrableOn_const volume_b24Ball_lt_top.ne
      rw [MeasureTheory.integral_sub hcos_int hconst_int, MeasureTheory.setIntegral_const,
        smul_eq_mul, mul_comm (volume.real b24Ball), Measure.real]
      congr 1
      refine MeasureTheory.setIntegral_congr_fun measurableSet_b24Ball fun y hy => ?_
      rw [hinner_eq y hy]
    have hF_swap_int :
        IntegrableOn (fun pc : ℝ × Space24 => F pc.swap) (I ×ˢ b24Ball) (volume.prod volume) := by
      have hswap_lt_top : (volume.prod volume) (I ×ˢ b24Ball) < ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_Ioc_lt_top volume_b24Ball_lt_top
      have hswap_meas : Measurable (fun pc : ℝ × Space24 => F pc.swap) :=
        hF_meas.comp measurable_swap
      refine Measure.integrableOn_of_bounded hswap_lt_top.ne hswap_meas.aestronglyMeasurable
        (M := x) (Filter.Eventually.of_forall fun pc => ?_)
      dsimp only [F]
      by_cases hp : pc.swap ∈ S_le
      · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hξ_pos]
        exact mul_le_of_le_one_right hξ_pos.le (Real.abs_sin_le_one _)
      · rw [Set.indicator_of_notMem hp, norm_zero]; exact hξ_pos.le
    have hfiber_c : ∀ c ∈ I,
        (∫ y in b24Ball, F (y, c)) =
          (capFrac24 c * (-x * Real.sin (x * c))) * (volume b24Ball).toReal := by
      intro c hc
      let C_cap : Set Space24 := {y | c ≤ Y y}
      have hC_meas : MeasurableSet C_cap := measurableSet_le measurable_const hY_meas
      have hF_c : (fun y : Space24 => F (y, c)) =
          C_cap.indicator (fun _ => -x * Real.sin (x * c)) := by
        ext y; simp [F, S_le, C_cap, Set.indicator_apply]
      rw [hF_c, MeasureTheory.setIntegral_indicator hC_meas, MeasureTheory.setIntegral_const,
        smul_eq_mul, Measure.real]
      have hcap_eq : b24Ball ∩ C_cap = {y : Space24 | y ∈ b24Ball ∧ c ≤ inner ℝ a y / ‖y‖} := rfl
      rw [hcap_eq, volume_b24_cap_eq a ha_norm hc.1 hc.2, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (capFrac24_nonneg hc.1.le hc.2)]
      ring
    have hRHS :
        (∫ p in b24Ball ×ˢ I, F p ∂(volume.prod volume)) =
          (omega24 x - Real.cos x) * (volume b24Ball).toReal := by
      rw [← MeasureTheory.setIntegral_prod_swap b24Ball I F,
        MeasureTheory.setIntegral_prod _ hF_swap_int]
      have hswap_apply : ∀ c ∈ I,
          (∫ y in b24Ball, F (Prod.swap (c, y))) =
            (capFrac24 c * (-x * Real.sin (x * c))) * (volume b24Ball).toReal :=
        fun c hc => hfiber_c c hc
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hswap_apply,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_mul_const]
      congr 1
      have hcont_cap : Continuous capFrac24 := by unfold capFrac24; fun_prop
      have hsub := intervalIntegral.integral_comp_mul_deriv
        (a := Real.pi) (b := 0)
        (f := Real.cos) (f' := fun θ => -Real.sin θ)
        (g := fun c => capFrac24 c * (-x * Real.sin (x * c)))
        (fun θ _ => Real.hasDerivAt_cos θ)
        (Real.continuous_sin.neg.continuousOn)
        (hcont_cap.mul (by fun_prop))
      rw [Real.cos_pi, Real.cos_zero] at hsub
      rw [← hsub, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      simp only [Function.comp_apply]
      have hcongr_theta :
          (∫ θ in (0 : ℝ)..Real.pi,
            -(((fun c => capFrac24 c * (-x * Real.sin (x * c))) (Real.cos θ)) * (-Real.sin θ))) =
          ∫ θ in (0 : ℝ)..Real.pi,
            (-x * Real.sin (x * Real.cos θ) * Real.sin θ) * capTheta24 θ := by
        refine intervalIntegral.integral_congr fun θ hθ => ?_
        rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
        dsimp only
        rw [← capTheta24_eq_capFrac24_cos hθ.1 hθ.2]
        ring
      rw [hcongr_theta]
      let P : ℝ → ℝ := fun θ => -Real.cos (x * Real.cos θ) * capTheta24 θ
      have hdP : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
          HasDerivAt P
            ((-x * Real.sin (x * Real.cos θ) * Real.sin θ) * capTheta24 θ -
              (524288 / (88179 * Real.pi)) * (Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 22)) θ := by
        intro θ _
        have harg : HasDerivAt (fun t : ℝ => x * Real.cos t) (x * (-Real.sin θ)) θ :=
          (Real.hasDerivAt_cos θ).const_mul x
        have hncos : HasDerivAt (fun t : ℝ => -Real.cos (x * Real.cos t))
            (-(-Real.sin (x * Real.cos θ) * (x * (-Real.sin θ)))) θ :=
          (harg.cos).neg
        have hmul := hncos.mul (hasDerivAt_capTheta24 θ)
        refine hmul.congr_deriv ?_
        ring
      have hi1 : IntervalIntegrable
          (fun θ => (-x * Real.sin (x * Real.cos θ) * Real.sin θ) * capTheta24 θ)
          volume 0 Real.pi := by
        unfold capTheta24; exact (by fun_prop : Continuous _).intervalIntegrable _ _
      have hi2 : IntervalIntegrable
          (fun θ => (524288 / (88179 * Real.pi)) * (Real.cos (x * Real.cos θ) * (Real.sin θ) ^ 22))
          volume 0 Real.pi :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hdP (hi1.sub hi2)
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
        ← omega24_eq_integral x] at hibp
      have hP0 : P 0 = 0 := by unfold P capTheta24; simp
      have hPpi : P Real.pi = -Real.cos x := by
        unfold P capTheta24
        simp only [Real.cos_pi, mul_neg_one, Real.cos_neg, Real.sin_pi]
        field_simp [Real.pi_ne_zero]; ring
      rw [hPpi, hP0, sub_zero] at hibp
      linarith
    dsimp only [x] at hLHS hRHS
    linarith

/-! ## Two-Vector Orthonormal Plane Frame `rot2D` on `rotDomain ⊆ B⁸ × B⁸` -/

/-- Component of `z` orthogonal to `y` in `ℝ⁸`. -/
def orthoProjPerp (y z : Space24) : Space24 :=
  z - (inner ℝ y z / ‖y‖ ^ 2) • y

/-- Positive-measure `O(8)`-invariant domain of non-collinear vector pairs in `B⁸ × B⁸`. -/
def rotDomain : Set (Space24 × Space24) :=
  {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 ∧ p.1 ≠ 0 ∧ orthoProjPerp p.1 p.2 ≠ 0}

/-- First unit frame vector `u₀(y, z) = ‖y‖⁻¹ • y`. -/
def rotUnitFirst (p : Space24 × Space24) : Space24 :=
  ‖p.1‖⁻¹ • p.1

/-- Second unit frame vector `u₁(y, z) = ‖orthoProjPerp y z‖⁻¹ • orthoProjPerp y z`. -/
def rotUnitSecond (p : Space24 × Space24) : Space24 :=
  ‖orthoProjPerp p.1 p.2‖⁻¹ • orthoProjPerp p.1 p.2

/-- Isometric planar embedding `(x₀, x₁) ↦ x₀ u₀(p) + x₁ u₁(p) ∈ ℝ⁸`. -/
def rot2D (p : Space24 × Space24) (x0 x1 : ℝ) : Space24 :=
  x0 • rotUnitFirst p + x1 • rotUnitSecond p

theorem measurable_orthoProjPerp : Measurable (fun p : Space24 × Space24 => orthoProjPerp p.1 p.2) := by
  unfold orthoProjPerp
  refine measurable_snd.sub ?_
  exact (((continuous_fst.inner continuous_snd).measurable.div
    ((continuous_norm.comp continuous_fst).pow 2).measurable).smul measurable_fst)

theorem measurableSet_rotDomain : MeasurableSet rotDomain := by
  have h1 : MeasurableSet {p : Space24 × Space24 | ‖p.1‖ ≤ 1} :=
    (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).measurableSet
  have h2 : MeasurableSet {p : Space24 × Space24 | ‖p.2‖ ≤ 1} :=
    (isClosed_le (continuous_norm.comp continuous_snd) continuous_const).measurableSet
  have h3 : MeasurableSet {p : Space24 × Space24 | p.1 ≠ 0} :=
    ((measurableSet_singleton (0 : Space24)).preimage measurable_fst).compl
  have h4 : MeasurableSet {p : Space24 × Space24 | orthoProjPerp p.1 p.2 ≠ 0} :=
    ((measurableSet_singleton (0 : Space24)).preimage measurable_orthoProjPerp).compl
  exact h1.inter (h2.inter (h3.inter h4))

theorem measurable_rot2D (x0 x1 : ℝ) : Measurable (fun p : Space24 × Space24 => rot2D p x0 x1) := by
  unfold rot2D rotUnitFirst rotUnitSecond
  have hu0 : Measurable (fun p : Space24 × Space24 => ‖p.1‖⁻¹ • p.1) :=
    ((continuous_norm.comp continuous_fst).measurable.inv).smul measurable_fst
  have hu1 : Measurable (fun p : Space24 × Space24 =>
      ‖orthoProjPerp p.1 p.2‖⁻¹ • orthoProjPerp p.1 p.2) :=
    ((continuous_norm.measurable.comp measurable_orthoProjPerp).inv).smul measurable_orthoProjPerp
  exact (hu0.const_smul x0).add (hu1.const_smul x1)

theorem volume_rotDomain_lt_top : volume rotDomain < ⊤ := by
  have hsub : rotDomain ⊆
      Metric.closedBall (0 : Space24) 1 ×ˢ Metric.closedBall (0 : Space24) 1 := by
    rintro ⟨y, z⟩ ⟨hy, hz, _, _⟩
    exact ⟨by simpa using hy, by simpa using hz⟩
  refine (measure_mono hsub).trans_lt ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top

theorem volume_rotDomain_toReal_pos : 0 < (volume rotDomain).toReal := by
  let B0 : Set Space24 := Metric.ball ((1 / 2 : ℝ) • basisFirst) (1 / 8)
  let B1 : Set Space24 := Metric.ball ((1 / 2 : ℝ) • basisSecond) (1 / 8)
  have hsub : B0 ×ˢ B1 ⊆ rotDomain := by
    rintro ⟨y, z⟩ ⟨hy, hz⟩
    dsimp only at hy hz
    rw [Metric.mem_ball, dist_eq_norm] at hy hz
    have hy_norm : ‖y‖ ≤ 1 := by
      calc ‖y‖ = ‖(y - (1 / 2 : ℝ) • basisFirst) + (1 / 2 : ℝ) • basisFirst‖ := by abel_nf
        _ ≤ ‖y - (1 / 2 : ℝ) • basisFirst‖ + ‖(1 / 2 : ℝ) • basisFirst‖ := norm_add_le _ _
        _ ≤ 1 / 8 + 1 / 2 := by
            rw [norm_smul, norm_basisFirst, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            linarith
        _ ≤ 1 := by norm_num
    have hz_norm58 : ‖z‖ ≤ 5 / 8 := by
      calc ‖z‖ = ‖(z - (1 / 2 : ℝ) • basisSecond) + (1 / 2 : ℝ) • basisSecond‖ := by abel_nf
        _ ≤ ‖z - (1 / 2 : ℝ) • basisSecond‖ + ‖(1 / 2 : ℝ) • basisSecond‖ := norm_add_le _ _
        _ ≤ 1 / 8 + 1 / 2 := by
            rw [norm_smul, norm_basisSecond, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            linarith
        _ = 5 / 8 := by norm_num
    have hy0_gt : 3 / 8 < y 0 := by
      have hcoord := abs_coord_le_norm24 (y - (1 / 2 : ℝ) • basisFirst) 0
      have hval : (y - (1 / 2 : ℝ) • basisFirst) 0 = y 0 - 1 / 2 := by
        simp [PiLp.sub_apply, PiLp.smul_apply]
      rw [hval] at hcoord
      have : |y 0 - 1 / 2| < 1 / 8 := lt_of_le_of_lt hcoord hy
      rw [abs_lt] at this; linarith
    have hy_norm_gt : 3 / 8 < ‖y‖ := by
      have h := abs_coord_le_norm24 y 0
      linarith [le_abs_self (y 0)]
    have hy1_abs : |y 1| < 1 / 8 := by
      have hcoord := abs_coord_le_norm24 (y - (1 / 2 : ℝ) • basisFirst) 1
      have hval : (y - (1 / 2 : ℝ) • basisFirst) 1 = y 1 := by
        simp [PiLp.sub_apply, PiLp.smul_apply]
      rw [hval] at hcoord
      exact lt_of_le_of_lt hcoord hy
    have hz1_gt : 3 / 8 < z 1 := by
      have hcoord := abs_coord_le_norm24 (z - (1 / 2 : ℝ) • basisSecond) 1
      have hval : (z - (1 / 2 : ℝ) • basisSecond) 1 = z 1 - 1 / 2 := by
        simp [PiLp.sub_apply, PiLp.smul_apply]
      rw [hval] at hcoord
      have : |z 1 - 1 / 2| < 1 / 8 := lt_of_le_of_lt hcoord hz
      rw [abs_lt] at this; linarith
    have hy_ne0 : y ≠ 0 := norm_pos_iff.mp (by linarith)
    have hperp_ne0 : orthoProjPerp y z ≠ 0 := by
      intro h0
      have h1 : (orthoProjPerp y z) 1 = 0 := by rw [h0]; simp
      unfold orthoProjPerp at h1
      simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h1
      have hy2_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (by linarith)
      have heq : z 1 * ‖y‖ ^ 2 = inner ℝ y z * y 1 := by
        have := sub_eq_zero.mp h1
        rw [this]; field_simp [hy2_pos.ne']
      have habs_eq : |z 1| * ‖y‖ ^ 2 = |inner ℝ y z| * |y 1| := by
        have := congr_arg abs heq
        rwa [abs_mul, abs_of_pos hy2_pos, abs_mul] at this
      have hcs : |inner ℝ y z| ≤ ‖y‖ * ‖z‖ := abs_real_inner_le_norm y z
      have hupper : |inner ℝ y z| * |y 1| ≤ ‖y‖ * (5 / 8) * (1 / 8) := by
        nlinarith [abs_nonneg (inner ℝ y z), abs_nonneg (y 1), norm_nonneg y, norm_nonneg z]
      have hlower : ‖y‖ * (3 / 8) * (3 / 8) < |z 1| * ‖y‖ ^ 2 := by
        rw [abs_of_pos (by linarith : 0 < z 1)]
        nlinarith
      nlinarith
    exact ⟨hy_norm, hz_norm58.trans (by norm_num), hy_ne0, hperp_ne0⟩
  have hpos_prod : 0 < volume (B0 ×ˢ B1) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_pos
      (Metric.measure_ball_pos volume _ (by norm_num)).ne'
      (Metric.measure_ball_pos volume _ (by norm_num)).ne'
  exact ENNReal.toReal_pos (hpos_prod.trans_le (measure_mono hsub)).ne' volume_rotDomain_lt_top.ne

theorem rotUnit_orthonormal {p : Space24 × Space24} (hp : p ∈ rotDomain) :
    ‖rotUnitFirst p‖ = 1 ∧ ‖rotUnitSecond p‖ = 1 ∧ inner ℝ (rotUnitFirst p) (rotUnitSecond p) = 0 := by
  rcases hp with ⟨_, _, hy_ne, hw_ne⟩
  have hy_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hy_ne
  have hw_pos : 0 < ‖orthoProjPerp p.1 p.2‖ := norm_pos_iff.mpr hw_ne
  refine ⟨?_, ?_, ?_⟩
  · unfold rotUnitFirst
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos), inv_mul_cancel₀ hy_pos.ne']
  · unfold rotUnitSecond
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
  · unfold rotUnitFirst rotUnitSecond orthoProjPerp
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hy2_ne : ‖p.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 hy_pos.ne'
    rw [div_mul_cancel₀ _ hy2_ne, sub_self, mul_zero, mul_zero]

theorem norm_rot2D {p : Space24 × Space24} (hp : p ∈ rotDomain) (x0 x1 : ℝ) :
    ‖rot2D p x0 x1‖ = Real.sqrt (x0 ^ 2 + x1 ^ 2) := by
  rcases rotUnit_orthonormal hp with ⟨hu0, hu1, hperp⟩
  have hsq : ‖rot2D p x0 x1‖ ^ 2 = x0 ^ 2 + x1 ^ 2 := by
    unfold rot2D
    rw [norm_add_sq_real, norm_smul, norm_smul, hu0, hu1, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hperp]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

theorem dist_rot2D {p : Space24 × Space24} (hp : p ∈ rotDomain) (a0 a1 b0 b1 : ℝ) :
    dist (rot2D p a0 a1) (rot2D p b0 b1) = Real.sqrt ((a0 - b0) ^ 2 + (a1 - b1) ^ 2) := by
  rw [dist_eq_norm]
  have hsub : rot2D p a0 a1 - rot2D p b0 b1 = rot2D p (a0 - b0) (a1 - b1) := by
    unfold rot2D
    rw [sub_smul, sub_smul]
    abel
  rw [hsub, norm_rot2D hp]

theorem orthoProjPerp_map (U : Space24 ≃ₗᵢ[ℝ] Space24) (y z : Space24) :
    orthoProjPerp (U y) (U z) = U (orthoProjPerp y z) := by
  unfold orthoProjPerp
  rw [U.inner_map_map, U.norm_map, map_sub, map_smul]

theorem rot2D_map (U : Space24 ≃ₗᵢ[ℝ] Space24) (p : Space24 × Space24) (x0 x1 : ℝ) :
    rot2D (U p.1, U p.2) x0 x1 = U (rot2D p x0 x1) := by
  unfold rot2D rotUnitFirst rotUnitSecond
  simp only [U.norm_map, orthoProjPerp_map, map_add, map_smul]

theorem preimage_prod_rotDomain (U : Space24 ≃ₗᵢ[ℝ] Space24) :
    (Prod.map U U) ⁻¹' rotDomain = rotDomain := by
  ext ⟨y, z⟩
  have h0 : ∀ v : Space24, U v = 0 ↔ v = 0 := fun v => by rw [← norm_eq_zero, U.norm_map, norm_eq_zero]
  simp only [mem_preimage, Prod.map_apply, rotDomain, mem_ofPred_eq, U.norm_map,
    orthoProjPerp_map, ne_eq, h0]

/-- **Two-Vector Plane Frame Rotational Average Theorem in `ℝ⁸`**:
For every `ξ ∈ ℝ⁸` and every planar displacement `(x₀, x₁) ∈ ℝ²`,
`∫ p in rotDomain, cos ⟨ξ, rot2D p x₀ x₁⟩ = omega24 (‖ξ‖ * √(x₀² + x₁²)) * (volume rotDomain).toReal`. -/
theorem setIntegral_rotDomain_cos_inner (ξ : Space24) (x0 x1 : ℝ) :
    (∫ p in rotDomain, Real.cos (inner ℝ ξ (rot2D p x0 x1))) =
      omega24 (‖ξ‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) * (volume rotDomain).toReal := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [Measure.real]
  · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    let Φ : Space24 → ℝ := fun η => ∫ p in rotDomain, Real.cos (inner ℝ η (rot2D p x0 x1))
    have hΦ_inv : ∀ (U : Space24 ≃ₗᵢ[ℝ] Space24) (η : Space24), Φ (U.symm η) = Φ η := by
      intro U η
      let ψ : Space24 × Space24 → Space24 × Space24 := Prod.map U U
      have hmp : MeasurePreserving ψ volume volume := by
        rw [Measure.volume_eq_prod]
        exact U.measurePreserving.prod U.measurePreserving
      have hemb : MeasurableEmbedding ψ :=
        (U.toHomeomorph.prodCongr U.toHomeomorph).measurableEmbedding
      dsimp only [Φ]
      have hset := hmp.setIntegral_preimage_emb hemb
        (fun q : Space24 × Space24 => Real.cos (inner ℝ η (rot2D q x0 x1))) rotDomain
      rw [preimage_prod_rotDomain U] at hset
      rw [← hset]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_rotDomain fun p _ => ?_
      change Real.cos (inner ℝ (U.symm η) (rot2D p x0 x1)) =
        Real.cos (inner ℝ η (rot2D (U p.1, U p.2) x0 x1))
      rw [rot2D_map U p x0 x1, ← U.inner_map_map (U.symm η) (rot2D p x0 x1), U.apply_symm_apply]
    have hΦ_ball : ∀ y ∈ b24Ball, Φ ξ = Φ (‖ξ‖ • (‖y‖⁻¹ • y)) := by
      intro y hy
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy.2
      have ha : ‖‖ξ‖⁻¹ • ξ‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξ_pos), inv_mul_cancel₀ hξ_pos.ne']
      have hb : ‖‖y‖⁻¹ • y‖ = 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos), inv_mul_cancel₀ hy_pos.ne']
      rcases exists_linearIsometryEquiv_unit_to_unit ha hb with ⟨U, hU⟩
      have hsymm : U.symm (‖ξ‖ • (‖y‖⁻¹ • y)) = ξ := by
        rw [map_smul, ← hU, U.symm_apply_apply, smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
      rw [← hΦ_inv U (‖ξ‖ • (‖y‖⁻¹ • y)), hsymm]
    let G : Space24 × (Space24 × Space24) → ℝ :=
      fun yp => Real.cos (inner ℝ (‖ξ‖ • (‖yp.1‖⁻¹ • yp.1)) (rot2D yp.2 x0 x1))
    have hG_meas : Measurable G := by
      refine Real.continuous_cos.measurable.comp ?_
      have hm1 : Measurable (fun yp : Space24 × (Space24 × Space24) => ‖ξ‖ • (‖yp.1‖⁻¹ • yp.1)) :=
        ((continuous_norm.comp continuous_fst).measurable.inv.smul measurable_fst).const_smul ‖ξ‖
      have hm2 : Measurable (fun yp : Space24 × (Space24 × Space24) => rot2D yp.2 x0 x1) :=
        (measurable_rot2D x0 x1).comp measurable_snd
      exact continuous_inner.measurable.comp (hm1.prodMk hm2)
    have hprod_lt_top : (volume.prod volume) (b24Ball ×ˢ rotDomain) < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top volume_b24Ball_lt_top volume_rotDomain_lt_top
    have hG_int : IntegrableOn G (b24Ball ×ˢ rotDomain) (volume.prod volume) := by
      refine Measure.integrableOn_of_bounded hprod_lt_top.ne hG_meas.aestronglyMeasurable
        (M := 1) (Filter.Eventually.of_forall fun _ => ?_)
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    have hG_swap_int : IntegrableOn (fun py : (Space24 × Space24) × Space24 => G py.swap)
        (rotDomain ×ˢ b24Ball) (volume.prod volume) := by
      have hswap_lt : (volume.prod volume) (rotDomain ×ˢ b24Ball) < ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top volume_rotDomain_lt_top volume_b24Ball_lt_top
      refine Measure.integrableOn_of_bounded hswap_lt.ne (hG_meas.comp measurable_swap).aestronglyMeasurable
        (M := 1) (Filter.Eventually.of_forall fun _ => ?_)
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    have h_avg1 :
        (∫ yp in b24Ball ×ˢ rotDomain, G yp ∂(volume.prod volume)) =
          Φ ξ * (volume b24Ball).toReal := by
      rw [MeasureTheory.setIntegral_prod G hG_int]
      have hcongr : EqOn (fun y : Space24 => ∫ p in rotDomain, G (y, p))
          (fun _ => Φ ξ) b24Ball := fun y hy => (hΦ_ball y hy).symm
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_b24Ball hcongr,
        MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    have h_avg2 :
        (∫ yp in b24Ball ×ˢ rotDomain, G yp ∂(volume.prod volume)) =
          (omega24 (‖ξ‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) * (volume rotDomain).toReal) *
            (volume b24Ball).toReal := by
      rw [← MeasureTheory.setIntegral_prod_swap b24Ball rotDomain G,
        MeasureTheory.setIntegral_prod _ hG_swap_int]
      have hcongr : EqOn (fun p : Space24 × Space24 => ∫ y in b24Ball, G (Prod.swap (p, y)))
          (fun _ => omega24 (‖ξ‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) * (volume b24Ball).toReal)
          rotDomain := by
        intro p hp
        have hin : ∀ y : Space24, G (y, p) =
            Real.cos (inner ℝ (‖ξ‖ • rot2D p x0 x1) (‖y‖⁻¹ • y)) := by
          intro y
          dsimp only [G]
          congr 1
          rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm,
            real_inner_smul_left, real_inner_smul_right]
        simp_rw [Prod.swap_prod_mk, hin]
        rw [setIntegral_b24_cos_unit (‖ξ‖ • rot2D p x0 x1), norm_smul, norm_rot2D hp,
          Real.norm_eq_abs, abs_of_pos hξ_pos]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_rotDomain hcongr,
        MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
      ring
    have hVb_ne : (volume b24Ball).toReal ≠ 0 := volume_b24Ball_toReal_pos.ne'
    exact mul_right_cancel₀ hVb_ne (h_avg1.symm.trans h_avg2)

end

end TruthMines.UnitDistanceDensity24D
