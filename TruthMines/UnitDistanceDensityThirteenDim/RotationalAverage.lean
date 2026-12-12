import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TruthMines.UnitDistanceDensityThirteenDim.Defs
import TruthMines.UnitDistanceDensityThirteenDim.SphericalProfiles

/-!
# Exact Thirteen-Dimensional Rotational Averaging on `B¹³ \ {0}` and `O(13)` Plane Frames

Proves exact isotropic Fourier phase averaging in `ℝ¹³` without manifold Haar-measure boilerplate:

1. Explicit Householder reflections `householderEquiv w hw : SpaceThirteen ≃ₗᵢ[ℝ] SpaceThirteen`
   act transitively on the unit sphere `S¹² ⊂ ℝ¹³`.
2. Splitting `ℝ¹³ ≃ ℝ × ℝ¹²` (`volume_preserving_splitOneByTwelve`) and applying 12D ball scaling
   (`Measure.addHaar_closedBall`, `Measure.addHaar_ball_of_pos`) yields the exact 13D spherical-cap
   cone volume inside `bThirteenBall = B¹³ \ {0}` for all `c ∈ (-1, 1]` and unit vectors `a ∈ S¹²`:
   `volume {y ∈ bThirteenBall | c ≤ ⟨a, y⟩ / ‖y‖} = ENNReal.ofReal (capPolyThirteen c) * volume bThirteenBall`.
3. Layer-cake Fubini integration proves that for all `ξ ∈ ℝ¹³`:
   `∫ y in bThirteenBall, cos ⟨ξ, ‖y‖⁻¹ • y⟩ = omegaThirteen ‖ξ‖ * (volume bThirteenBall).toReal`.
4. Bochner positive semidefiniteness `omegaThirteen_matrix_posSemidef` on arbitrary finite point
   configurations in `ℝ¹³`.
5. The two-vector orthonormal frame map `rotTwoDim : (SpaceThirteen × SpaceThirteen) → ℝ → ℝ → SpaceThirteen`
   on the positive-measure `O(13)`-invariant domain `rotDomain ⊆ B¹³ × B¹³` preserves all planar
   Euclidean distances and satisfies
   `∫ p in rotDomain, cos ⟨ξ, rotTwoDim p x₀ x₁⟩ = omegaThirteen (‖ξ‖ * √(x₀² + x₁²)) * (volume rotDomain).toReal`.
-/

set_option autoImplicit false

namespace TruthMines.UnitDistanceDensityThirteenDim

noncomputable section

open MeasureTheory Set Filter Topology

/-- Twelve-dimensional Euclidean space `ℝ¹²` for the orthogonal fiber of `ℝ¹³ ≃ ℝ × ℝ¹²`. -/
abbrev SpaceTwelve : Type := EuclideanSpace ℝ (Fin 12)

/-- Standard basis vector `e₀ = (1, 0, ..., 0) ∈ ℝ¹³`. -/
def eZero : SpaceThirteen := EuclideanSpace.single 0 (1 : ℝ)

/-- Standard basis vector `e₁ = (0, 1, 0, ..., 0) ∈ ℝ¹³`. -/
def eOne : SpaceThirteen := EuclideanSpace.single 1 (1 : ℝ)

@[simp] theorem eZero_zero : eZero 0 = 1 := by simp [eZero]
@[simp] theorem eZero_one : eZero 1 = 0 := by simp [eZero]
@[simp] theorem eOne_one : eOne 1 = 1 := by simp [eOne]

theorem norm_eZero : ‖eZero‖ = 1 := by
  simp [eZero, PiLp.norm_single]

theorem norm_eOne : ‖eOne‖ = 1 := by
  simp [eOne, PiLp.norm_single]

theorem inner_eZero (y : SpaceThirteen) : inner ℝ eZero y = y 0 := by
  simp [eZero, EuclideanSpace.inner_single_left]

theorem inner_eOne (y : SpaceThirteen) : inner ℝ eOne y = y 1 := by
  simp [eOne, EuclideanSpace.inner_single_left]

private theorem abs_coord_le_normThirteen (h : SpaceThirteen) (i : Fin 13) : |h i| ≤ ‖h‖ := by
  have hle : (h i) ^ 2 ≤ ‖h‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : (h i) ^ 2 = ‖h i‖ ^ 2 := by simp [Real.norm_eq_abs, sq_abs]
    rw [h1]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖h j‖) (Finset.mem_univ i)
  nlinarith [norm_nonneg h, sq_abs (h i), abs_nonneg (h i)]

/-! ## Coordinate Splitting `ℝ¹³ ≃ ℝ × ℝ¹²` -/

/-- Split `y ∈ ℝ¹³` into `(y₀, (y₁, ..., y₁₂)) ∈ ℝ × ℝ¹²`. -/
def splitOneByTwelve (y : SpaceThirteen) : ℝ × SpaceTwelve :=
  (y 0, WithLp.toLp 2 (fun i : Fin 12 => y i.succ))

theorem norm_sq_splitOneByTwelve (y : SpaceThirteen) :
    ‖y‖ ^ 2 = (y 0) ^ 2 + ‖(splitOneByTwelve y).2‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [splitOneByTwelve, Real.norm_eq_abs, sq_abs]

theorem continuous_splitOneByTwelve : Continuous splitOneByTwelve := by
  refine Continuous.prodMk (PiLp.continuous_apply 2 (fun _ : Fin 13 => ℝ) 0) ?_
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 12 => ℝ)).comp (continuous_pi fun i => ?_)
  exact PiLp.continuous_apply 2 (fun _ : Fin 13 => ℝ) i.succ

theorem volume_preserving_splitOneByTwelve :
    MeasurePreserving splitOneByTwelve (volume : Measure SpaceThirteen)
      ((volume : Measure ℝ).prod (volume : Measure SpaceTwelve)) := by
  let mp1 := PiLp.volume_preserving_ofLp (Fin 13)
  let mp2 := volume_preserving_piFinSuccAbove (fun _ : Fin 13 => ℝ) 0
  let mp3 := (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin 12))
  have hcomp := mp3.comp (mp2.comp mp1)
  have hfun : (Prod.map id (WithLp.toLp 2) ∘
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin 13 => ℝ) 0 ∘ WithLp.ofLp) = splitOneByTwelve := by
    funext y
    ext
    · rfl
    · rfl
  rwa [hfun] at hcomp

/-! ## Householder Reflections & Transitivity on `S¹²` -/

/-- Householder reflection linear map across `w⊥` for `w ∈ ℝ¹³`. -/
def householderLinearMap (w : SpaceThirteen) : SpaceThirteen →ₗ[ℝ] SpaceThirteen where
  toFun v := v - ((2 * inner ℝ w v) / ‖w‖ ^ 2) • w
  map_add' u v := by
    rw [inner_add_right, mul_add, add_div, add_smul]
    abel
  map_smul' c v := by
    rw [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
    congr 2
    ring

theorem householderLinearMap_apply (w v : SpaceThirteen) :
    householderLinearMap w v = v - ((2 * inner ℝ w v) / ‖w‖ ^ 2) • w := rfl

theorem householder_norm (w : SpaceThirteen) (hw : w ≠ 0) (v : SpaceThirteen) :
    ‖householderLinearMap w v‖ = ‖v‖ := by
  have hw2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)
  have hsq : ‖householderLinearMap w v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [householderLinearMap_apply, norm_sub_sq_real, inner_smul_right, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs, real_inner_comm v w]
    field_simp [hw2]
    ring
  nlinarith [norm_nonneg (householderLinearMap w v), norm_nonneg v]

theorem householder_involutive (w : SpaceThirteen) (hw : w ≠ 0) :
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

/-- Householder orthogonal reflection `SpaceThirteen ≃ₗᵢ[ℝ] SpaceThirteen` across `w⊥` (`w ≠ 0`). -/
def householderEquiv (w : SpaceThirteen) (hw : w ≠ 0) : SpaceThirteen ≃ₗᵢ[ℝ] SpaceThirteen :=
  { LinearEquiv.ofInvolutive (householderLinearMap w) (householder_involutive w hw) with
    norm_map' := householder_norm w hw }

theorem exists_linearIsometryEquiv_unit_to_eZero {a : SpaceThirteen} (ha : ‖a‖ = 1) :
    ∃ U : SpaceThirteen ≃ₗᵢ[ℝ] SpaceThirteen, U a = eZero := by
  by_cases h : a = eZero
  · exact ⟨LinearIsometryEquiv.refl ℝ SpaceThirteen, h⟩
  · let w : SpaceThirteen := a - eZero
    have hw : w ≠ 0 := sub_ne_zero.mpr h
    refine ⟨householderEquiv w hw, ?_⟩
    change householderLinearMap w a = eZero
    rw [householderLinearMap_apply]
    have hw_sq : ‖w‖ ^ 2 = 2 * (1 - inner ℝ eZero a) := by
      dsimp only [w]
      rw [norm_sub_sq_real, ha, norm_eZero, real_inner_comm a eZero]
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

theorem exists_linearIsometryEquiv_unit_to_unit {a b : SpaceThirteen} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∃ U : SpaceThirteen ≃ₗᵢ[ℝ] SpaceThirteen, U a = b := by
  rcases exists_linearIsometryEquiv_unit_to_eZero ha with ⟨Ua, hUa⟩
  rcases exists_linearIsometryEquiv_unit_to_eZero hb with ⟨Ub, hUb⟩
  refine ⟨Ua.trans Ub.symm, ?_⟩
  simp only [LinearIsometryEquiv.trans_apply, hUa]
  rw [← hUb]
  exact Ub.symm_apply_apply b

/-! ## Exact 13D Spherical-Cap Cone Volume inside `B¹³ \ {0}` -/

/-- Punctured closed unit ball `B¹³ \ {0}` in `ℝ¹³`. -/
def bThirteenBall : Set SpaceThirteen := Metric.closedBall 0 1 \ {0}

theorem measurableSet_bThirteenBall : MeasurableSet bThirteenBall :=
  measurableSet_closedBall.diff (measurableSet_singleton 0)

theorem volume_bThirteenBall_eq :
    volume bThirteenBall = volume (Metric.closedBall (0 : SpaceThirteen) 1) :=
  measure_sdiff_null (measure_singleton 0)

theorem volume_bThirteenBall_lt_top : volume bThirteenBall < ⊤ := by
  rw [volume_bThirteenBall_eq]
  exact measure_closedBall_lt_top

theorem volume_bThirteenBall_toReal_pos : 0 < (volume bThirteenBall).toReal := by
  rw [volume_bThirteenBall_eq]
  have hpos : 0 < volume (Metric.closedBall (0 : SpaceThirteen) 1) :=
    (Metric.measure_ball_pos volume (0 : SpaceThirteen) zero_lt_one).trans_le
      (measure_mono Metric.ball_subset_closedBall)
  exact ENNReal.toReal_pos hpos.ne' measure_closedBall_lt_top.ne

/-- Thirteen-dimensional ultraspherical cumulative cap polynomial
`P₁₃(c) = 1/2 - 693/512 c + 1155/512 c³ - 693/256 c⁵ + 495/256 c⁷ - 385/512 c⁹ + 63/512 c¹¹`. -/
def capPolyThirteen (c : ℝ) : ℝ :=
  1 / 2 - 693 / 512 * c + 1155 / 512 * c ^ 3 - 693 / 256 * c ^ 5 +
    495 / 256 * c ^ 7 - 385 / 512 * c ^ 9 + 63 / 512 * c ^ 11

private theorem hasDerivAt_capPolyThirteen (c : ℝ) :
    HasDerivAt capPolyThirteen (-(693 / 512 : ℝ) * (1 - c ^ 2) ^ 5) c := by
  unfold capPolyThirteen
  have h0 := hasDerivAt_const c (1 / 2 : ℝ)
  have h1 := (hasDerivAt_id' c).const_mul (693 / 512)
  have h3 := (hasDerivAt_pow 3 c).const_mul (1155 / 512)
  have h5 := (hasDerivAt_pow 5 c).const_mul (693 / 256)
  have h7 := (hasDerivAt_pow 7 c).const_mul (495 / 256)
  have h9 := (hasDerivAt_pow 9 c).const_mul (385 / 512)
  have h11 := (hasDerivAt_pow 11 c).const_mul (63 / 512)
  have h := (((((h0.sub h1).add h3).sub h5).add h7).sub h9).add h11
  convert h using 1
  push_cast; ring

theorem capPolyThirteen_nonneg {c : ℝ} (hc1 : -1 ≤ c) (hc2 : c ≤ 1) : 0 ≤ capPolyThirteen c := by
  have hanti : AntitoneOn capPolyThirteen (Set.Icc c 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc c 1)
      (fun u _ => (hasDerivAt_capPolyThirteen u).continuousAt.continuousWithinAt)
      (fun u _ => (hasDerivAt_capPolyThirteen u).hasDerivWithinAt) ?_
    intro u hu
    rw [interior_Icc] at hu
    have h5 : 0 ≤ (1 - u ^ 2) ^ 5 := pow_nonneg (by nlinarith [hc1, hu.1, hu.2]) 5
    linarith
  have h1 : capPolyThirteen 1 = 0 := by unfold capPolyThirteen; norm_num
  rw [← h1]
  exact hanti ⟨le_rfl, hc2⟩ ⟨hc2, le_rfl⟩ hc2

private theorem sqrt_pow_twelve {x : ℝ} (hx : 0 ≤ x) : Real.sqrt x ^ 12 = x ^ 6 := by
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  calc Real.sqrt x ^ 12 = (Real.sqrt x ^ 2) ^ 6 := by ring
    _ = x ^ 6 := by rw [hsq]

private def sliceAntiderivTwelve (u : ℝ) : ℝ :=
  u - 2 * u ^ 3 + 3 * u ^ 5 - 20 * u ^ 7 / 7 + 5 * u ^ 9 / 3 - 6 * u ^ 11 / 11 + u ^ 13 / 13

private theorem hasDerivAt_sliceTwelve (t : ℝ) :
    HasDerivAt sliceAntiderivTwelve ((1 - t ^ 2) ^ 6) t := by
  unfold sliceAntiderivTwelve
  have h1 := hasDerivAt_id' t
  have h3 := (hasDerivAt_pow 3 t).const_mul 2
  have h5 := (hasDerivAt_pow 5 t).const_mul 3
  have h7 := ((hasDerivAt_pow 7 t).const_mul 20).div_const 7
  have h9 := ((hasDerivAt_pow 9 t).const_mul 5).div_const 3
  have h11 := ((hasDerivAt_pow 11 t).const_mul 6).div_const 11
  have h13 := (hasDerivAt_pow 13 t).div_const 13
  have h := (((((h1.sub h3).add h5).sub h7).add h9).sub h11).add h13
  convert h using 1
  push_cast; ring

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

/-- Volume of `Metric.closedBall (0 : SpaceThirteen) 1` in terms of `V₁₂ = volume (Metric.ball (0 : SpaceTwelve) 1)`. -/
theorem volume_closedBall_thirteen_one :
    volume (Metric.closedBall (0 : SpaceThirteen) 1) =
      ENNReal.ofReal (2048 / 3003) * volume (Metric.ball (0 : SpaceTwelve) 1) := by
  let T : Set (ℝ × SpaceTwelve) := {tz | tz.1 ^ 2 + ‖tz.2‖ ^ 2 ≤ 1}
  have hT_meas : MeasurableSet T :=
    (isClosed_le (by fun_prop : Continuous fun tz : ℝ × SpaceTwelve => tz.1 ^ 2 + ‖tz.2‖ ^ 2)
      continuous_const).measurableSet
  have hpre : splitOneByTwelve ⁻¹' T = Metric.closedBall (0 : SpaceThirteen) 1 := by
    ext y
    simp only [mem_preimage, T, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
    have h1 : (splitOneByTwelve y).1 = y 0 := rfl
    rw [h1, ← norm_sq_splitOneByTwelve y]
    exact ⟨fun h => by nlinarith [norm_nonneg y], fun h => by nlinarith [norm_nonneg y]⟩
  rw [← hpre, volume_preserving_splitOneByTwelve.measure_preimage hT_meas.nullMeasurableSet,
    Measure.prod_apply hT_meas]
  let f : ℝ → ℝ := fun t => (1 - t ^ 2) ^ 6
  let g : ℝ → ℝ := (Set.Icc (-1 : ℝ) 1).indicator f
  have hfiber : ∀ t : ℝ,
      volume (Prod.mk t ⁻¹' T) = ENNReal.ofReal (g t) * volume (Metric.ball (0 : SpaceTwelve) 1) := by
    intro t
    by_cases ht : t ∈ Set.Icc (-1 : ℝ) 1
    · have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have heq : Prod.mk t ⁻¹' T = Metric.closedBall (0 : SpaceTwelve) (Real.sqrt (1 - t ^ 2)) := by
        ext z
        simp only [mem_preimage, T, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
        constructor
        · intro h; exact (Real.le_sqrt (norm_nonneg z) h1t).mpr (by linarith)
        · intro h
          have hz2 : ‖z‖ ^ 2 ≤ 1 - t ^ 2 := by
            have := sq_le_sq' (by linarith [norm_nonneg z, Real.sqrt_nonneg (1 - t ^ 2)]) h
            rwa [Real.sq_sqrt h1t] at this
          linarith
      rw [heq, Measure.addHaar_closedBall volume (0 : SpaceTwelve) (Real.sqrt_nonneg _)]
      have hrank : Module.finrank ℝ SpaceTwelve = 12 := by simp
      rw [hrank, sqrt_pow_twelve h1t]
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
    (by fun_prop : Continuous f).continuousOn (fun t ht => pow_nonneg (by nlinarith [ht.1, ht.2]) 6)]
  congr 1
  have hd : ∀ t ∈ Set.uIcc (-1 : ℝ) 1, HasDerivAt sliceAntiderivTwelve (f t) t :=
    fun t _ => hasDerivAt_sliceTwelve t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous f).intervalIntegrable _ _)]
  unfold sliceAntiderivTwelve; norm_num

/-- North-pole cone-cap volume inside `bThirteenBall` for all `c ∈ (-1, 1]`:
`volume {y ∈ bThirteenBall | c ≤ y 0 / ‖y‖} = ENNReal.ofReal (capPolyThirteen c) * volume bThirteenBall`. -/
theorem volume_bThirteen_north_cap_eq {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {y : SpaceThirteen | y ∈ bThirteenBall ∧ c ≤ y 0 / ‖y‖} =
      ENNReal.ofReal (capPolyThirteen c) * volume bThirteenBall := by
  let C : Set SpaceThirteen := {y : SpaceThirteen | ‖y‖ ≤ 1 ∧ c * ‖y‖ ≤ y 0}
  have hcap_eq : {y : SpaceThirteen | y ∈ bThirteenBall ∧ c ≤ y 0 / ‖y‖} = C \ {0} := by
    ext y
    simp only [bThirteenBall, C, mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff, Metric.mem_closedBall,
      dist_zero_right]
    constructor
    · rintro ⟨⟨hy1, hy0⟩, hcy⟩
      have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      exact ⟨⟨hy1, (le_div_iff₀ hpos).mp hcy⟩, hy0⟩
    · rintro ⟨⟨hy1, hcy⟩, hy0⟩
      have hpos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      exact ⟨⟨hy1, hy0⟩, (le_div_iff₀ hpos).mpr hcy⟩
  rw [hcap_eq, measure_sdiff_null (measure_singleton 0), volume_bThirteenBall_eq,
    volume_closedBall_thirteen_one, ← mul_assoc]
  let T : Set (ℝ × SpaceTwelve) :=
    {tz | tz.1 ^ 2 + ‖tz.2‖ ^ 2 ≤ 1 ∧ c * Real.sqrt (tz.1 ^ 2 + ‖tz.2‖ ^ 2) ≤ tz.1}
  have hT_meas : MeasurableSet T := by
    have hm1 : IsClosed {tz : ℝ × SpaceTwelve | tz.1 ^ 2 + ‖tz.2‖ ^ 2 ≤ 1} :=
      isClosed_le (by fun_prop) continuous_const
    have hm2 : IsClosed {tz : ℝ × SpaceTwelve | c * Real.sqrt (tz.1 ^ 2 + ‖tz.2‖ ^ 2) ≤ tz.1} :=
      isClosed_le (by fun_prop) continuous_fst
    exact (hm1.inter hm2).measurableSet
  have hpre : splitOneByTwelve ⁻¹' T = C := by
    ext y
    have hnorm_eq : Real.sqrt ((splitOneByTwelve y).1 ^ 2 + ‖(splitOneByTwelve y).2‖ ^ 2) = ‖y‖ := by
      have h1 : (splitOneByTwelve y).1 = y 0 := rfl
      rw [h1, ← norm_sq_splitOneByTwelve y, Real.sqrt_sq (norm_nonneg y)]
    have hsq_eq : (splitOneByTwelve y).1 ^ 2 + ‖(splitOneByTwelve y).2‖ ^ 2 = ‖y‖ ^ 2 := by
      have h1 : (splitOneByTwelve y).1 = y 0 := rfl
      rw [h1, ← norm_sq_splitOneByTwelve y]
    change ((splitOneByTwelve y).1 ^ 2 + ‖(splitOneByTwelve y).2‖ ^ 2 ≤ 1 ∧
      c * Real.sqrt ((splitOneByTwelve y).1 ^ 2 + ‖(splitOneByTwelve y).2‖ ^ 2) ≤ (splitOneByTwelve y).1) ↔
      (‖y‖ ≤ 1 ∧ c * ‖y‖ ≤ y 0)
    rw [hnorm_eq, hsq_eq]
    have h1 : (splitOneByTwelve y).1 = y 0 := rfl
    rw [h1]
    exact and_congr_left fun _ =>
      ⟨fun h => by nlinarith [norm_nonneg y], fun h => by nlinarith [norm_nonneg y]⟩
  rw [← hpre, volume_preserving_splitOneByTwelve.measure_preimage hT_meas.nullMeasurableSet,
    Measure.prod_apply hT_meas]
  let V12 : ENNReal := volume (Metric.ball (0 : SpaceTwelve) 1)
  have hV12_ne_top : V12 ≠ ⊤ := measure_ball_lt_top.ne
  let B_bad : Set ℝ := {-1, 0, c, 1}
  have hbad_zero : volume B_bad = 0 := by
    refine Set.Finite.measure_zero ?_ volume
    exact ((Set.finite_singleton 1).insert c |>.insert 0 |>.insert (-1))
  have hae_good : ∀ᵐ t : ℝ ∂volume, t ∉ B_bad :=
    compl_mem_ae_iff.mpr hbad_zero
  by_cases hc0 : 0 ≤ c
  · rcases eq_or_lt_of_le hc0 with rfl | hc_pos
    · let f0 : ℝ → ℝ := fun t => (1 - t ^ 2) ^ 6
      let g0 : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator f0
      have hcongr : (fun t : ℝ => volume (Prod.mk t ⁻¹' T)) =ᵐ[volume]
          (fun t : ℝ => ENNReal.ofReal (g0 t) * V12) := by
        filter_upwards [hae_good] with t ht
        have ht_ne0 : t ≠ 0 := fun h => ht (by simp [B_bad, h])
        have ht_ne1 : t ≠ 1 := fun h => ht (by simp [B_bad, h])
        by_cases hmem : t ∈ Set.Icc (0 : ℝ) 1
        · have ht_pos : 0 < t := lt_of_le_of_ne hmem.1 ht_ne0.symm
          have ht_lt1 : t < 1 := lt_of_le_of_ne hmem.2 ht_ne1
          have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith
          have heq : Prod.mk t ⁻¹' T = Metric.closedBall (0 : SpaceTwelve) (Real.sqrt (1 - t ^ 2)) := by
            ext z
            simp only [mem_preimage, T, mem_ofPred_eq, zero_mul, Metric.mem_closedBall, dist_zero_right]
            constructor
            · rintro ⟨h1, _⟩; exact (Real.le_sqrt (norm_nonneg z) h1t).mpr (by linarith)
            · intro h
              have hz2 : ‖z‖ ^ 2 ≤ 1 - t ^ 2 := by
                have := sq_le_sq' (by linarith [norm_nonneg z, Real.sqrt_nonneg (1 - t ^ 2)]) h
                rwa [Real.sq_sqrt h1t] at this
              exact ⟨by linarith, ht_pos.le⟩
          rw [heq, Measure.addHaar_closedBall volume (0 : SpaceTwelve) (Real.sqrt_nonneg _)]
          have hrank : Module.finrank ℝ SpaceTwelve = 12 := by simp
          rw [hrank, sqrt_pow_twelve h1t]
          dsimp only [g0, f0, V12]
          rw [Set.indicator_of_mem hmem]
        · have hempty : Prod.mk t ⁻¹' T = ∅ := by
            ext z
            simp only [mem_preimage, T, mem_ofPred_eq, zero_mul, mem_empty_iff_false, iff_false]
            rintro ⟨h1, h2⟩
            exact hmem ⟨h2, by nlinarith [sq_nonneg ‖z‖]⟩
          dsimp only [g0]
          rw [hempty, measure_empty, Set.indicator_of_notMem hmem, ENNReal.ofReal_zero, zero_mul]
      have hg0_meas : Measurable (fun t => ENNReal.ofReal (g0 t)) :=
        ENNReal.measurable_ofReal.comp (((by fun_prop : Continuous f0).measurable).indicator measurableSet_Icc)
      rw [lintegral_congr_ae hcongr, lintegral_mul_const _ hg0_meas]
      congr 1
      dsimp only [g0]
      rw [lintegral_Icc_indicator_eq_intervalIntegral zero_le_one
        (by fun_prop : Continuous f0).continuousOn (fun t ht => pow_nonneg (by nlinarith [ht.1, ht.2]) 6)]
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt sliceAntiderivTwelve (f0 t) t :=
        fun t _ => hasDerivAt_sliceTwelve t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous f0).intervalIntegrable _ _)]
      rw [← ENNReal.ofReal_mul (capPolyThirteen_nonneg (by norm_num) (by norm_num))]
      congr 1; unfold capPolyThirteen sliceAntiderivTwelve; norm_num
    · let k : ℝ := (1 - c ^ 2) / c ^ 2
      have hk_nn : 0 ≤ k := div_nonneg (by nlinarith) (sq_nonneg c)
      let fp : ℝ → ℝ := fun t => (min (1 - t ^ 2) (k * t ^ 2)) ^ 6
      let gp : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator fp
      have hcongr : (fun t : ℝ => volume (Prod.mk t ⁻¹' T)) =ᵐ[volume]
          (fun t : ℝ => ENNReal.ofReal (gp t) * V12) := by
        filter_upwards [hae_good] with t _
        by_cases hmem : t ∈ Set.Icc (0 : ℝ) 1
        · let R2 : ℝ := min (1 - t ^ 2) (k * t ^ 2)
          have hR2_nn : 0 ≤ R2 := le_min (by nlinarith [hmem.1, hmem.2]) (mul_nonneg hk_nn (sq_nonneg t))
          have heq : Prod.mk t ⁻¹' T = Metric.closedBall (0 : SpaceTwelve) (Real.sqrt R2) := by
            ext z
            simp only [mem_preimage, T, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
            constructor
            · rintro ⟨h1, h2⟩
              refine (Real.le_sqrt (norm_nonneg z) hR2_nn).mpr (le_min (by linarith) ?_)
              have hsq : (c * Real.sqrt (t ^ 2 + ‖z‖ ^ 2)) ^ 2 ≤ t ^ 2 := by
                have hnn : 0 ≤ c * Real.sqrt (t ^ 2 + ‖z‖ ^ 2) :=
                  mul_nonneg hc_pos.le (Real.sqrt_nonneg _)
                nlinarith
              rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
              dsimp only [k]
              rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hc_pos)]
              linarith
            · intro hz
              have hz2 : ‖z‖ ^ 2 ≤ R2 := by
                have := sq_le_sq' (by linarith [norm_nonneg z, Real.sqrt_nonneg R2]) hz
                rwa [Real.sq_sqrt hR2_nn] at this
              have hz_1 : ‖z‖ ^ 2 ≤ 1 - t ^ 2 := hz2.trans (min_le_left _ _)
              have hz_k : ‖z‖ ^ 2 ≤ k * t ^ 2 := hz2.trans (min_le_right _ _)
              dsimp only [k] at hz_k
              rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hc_pos)] at hz_k
              have hcsq : (c * Real.sqrt (t ^ 2 + ‖z‖ ^ 2)) ^ 2 ≤ t ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by positivity)]
                linarith
              have hcnn : 0 ≤ c * Real.sqrt (t ^ 2 + ‖z‖ ^ 2) :=
                mul_nonneg hc_pos.le (Real.sqrt_nonneg _)
              exact ⟨by linarith, by nlinarith [hmem.1]⟩
          rw [heq, Measure.addHaar_closedBall volume (0 : SpaceTwelve) (Real.sqrt_nonneg _)]
          have hrank : Module.finrank ℝ SpaceTwelve = 12 := by simp
          rw [hrank, sqrt_pow_twelve hR2_nn]
          dsimp only [gp, fp, R2, V12]
          rw [Set.indicator_of_mem hmem]
        · have hempty : Prod.mk t ⁻¹' T = ∅ := by
            ext z
            simp only [mem_preimage, T, mem_ofPred_eq, mem_empty_iff_false, iff_false]
            rintro ⟨h1, h2⟩
            have ht0 : 0 ≤ t := le_trans (mul_nonneg hc_pos.le (Real.sqrt_nonneg _)) h2
            exact hmem ⟨ht0, by nlinarith [sq_nonneg ‖z‖]⟩
          dsimp only [gp]
          rw [hempty, measure_empty, Set.indicator_of_notMem hmem, ENNReal.ofReal_zero, zero_mul]
      have hgp_meas : Measurable (fun t => ENNReal.ofReal (gp t)) :=
        ENNReal.measurable_ofReal.comp (((by fun_prop : Continuous fp).measurable).indicator measurableSet_Icc)
      rw [lintegral_congr_ae hcongr, lintegral_mul_const _ hgp_meas]
      congr 1
      dsimp only [gp]
      rw [lintegral_Icc_indicator_eq_intervalIntegral zero_le_one
        (by fun_prop : Continuous fp).continuousOn
        (fun t ht => pow_nonneg (le_min (by nlinarith [ht.1, ht.2]) (mul_nonneg hk_nn (sq_nonneg t))) 6)]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fp).intervalIntegrable (μ := volume) 0 c)
        ((by fun_prop : Continuous fp).intervalIntegrable (μ := volume) c 1)
      rw [← hsplit]
      have h1_eq : EqOn fp (fun t : ℝ => k ^ 6 * t ^ 12) (Set.uIcc 0 c) := by
        rw [Set.uIcc_of_le hc_pos.le]
        intro t ht
        dsimp only [fp]
        have hle : k * t ^ 2 ≤ 1 - t ^ 2 := by
          dsimp only [k]
          rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos hc_pos)]
          have ht2 : t ^ 2 ≤ c ^ 2 := by nlinarith [ht.1, ht.2]
          nlinarith
        rw [min_eq_right hle]; ring
      have h2_eq : EqOn fp (fun t : ℝ => (1 - t ^ 2) ^ 6) (Set.uIcc c 1) := by
        rw [Set.uIcc_of_le hc2]
        intro t ht
        dsimp only [fp]
        have hle : 1 - t ^ 2 ≤ k * t ^ 2 := by
          dsimp only [k]
          rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hc_pos)]
          have ht2 : c ^ 2 ≤ t ^ 2 := by nlinarith [ht.1, hc_pos.le]
          nlinarith
        rw [min_eq_left hle]
      rw [intervalIntegral.integral_congr h1_eq, intervalIntegral.integral_congr h2_eq]
      have hd1 : ∀ t ∈ Set.uIcc 0 c, HasDerivAt (fun u : ℝ => k ^ 6 * u ^ 13 / 13) (k ^ 6 * t ^ 12) t := by
        intro t _
        have h := ((hasDerivAt_pow 13 t).const_mul (k ^ 6)).div_const 13
        convert h using 1; push_cast; ring
      have hd2 : ∀ t ∈ Set.uIcc c 1, HasDerivAt sliceAntiderivTwelve ((1 - t ^ 2) ^ 6) t :=
        fun t _ => hasDerivAt_sliceTwelve t
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 ((by fun_prop : Continuous _).intervalIntegrable _ _),
        intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      rw [← ENNReal.ofReal_mul (capPolyThirteen_nonneg hc1.le hc2)]
      congr 1
      dsimp only [k]
      unfold capPolyThirteen sliceAntiderivTwelve
      field_simp [hc_pos.ne']
      ring
  · push Not at hc0
    let k : ℝ := (1 - c ^ 2) / c ^ 2
    have hc_sq_pos : 0 < c ^ 2 := sq_pos_of_ne_zero hc0.ne
    have h1c2_pos : 0 < 1 - c ^ 2 := by nlinarith
    have hk_pos : 0 < k := div_pos h1c2_pos hc_sq_pos
    let fn : ℝ → ℝ := fun t => (1 - t ^ 2) ^ 6 - (min (1 - t ^ 2) (k * (min t 0) ^ 2)) ^ 6
    let gn : ℝ → ℝ := (Set.Icc c 1).indicator fn
    have hfn_cont : Continuous fn := by fun_prop
    have hcongr : (fun t : ℝ => volume (Prod.mk t ⁻¹' T)) =ᵐ[volume]
        (fun t : ℝ => ENNReal.ofReal (gn t) * V12) := by
      filter_upwards [hae_good] with t ht
      have ht_ne0 : t ≠ 0 := fun h => ht (by simp [B_bad, h])
      have ht_nec : t ≠ c := fun h => ht (by simp [B_bad, h])
      by_cases hmem : t ∈ Set.Icc c 1
      · by_cases ht_pos : 0 < t
        · have h1t : 0 ≤ 1 - t ^ 2 := by nlinarith [hmem.2]
          have heq : Prod.mk t ⁻¹' T = Metric.closedBall (0 : SpaceTwelve) (Real.sqrt (1 - t ^ 2)) := by
            ext z
            simp only [mem_preimage, T, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right]
            constructor
            · rintro ⟨h1, _⟩; exact (Real.le_sqrt (norm_nonneg z) h1t).mpr (by linarith)
            · intro hz
              have hz2 : ‖z‖ ^ 2 ≤ 1 - t ^ 2 := by
                have := sq_le_sq' (by linarith [norm_nonneg z, Real.sqrt_nonneg (1 - t ^ 2)]) hz
                rwa [Real.sq_sqrt h1t] at this
              have hneg : c * Real.sqrt (t ^ 2 + ‖z‖ ^ 2) ≤ 0 :=
                mul_nonpos_of_nonpos_of_nonneg hc0.le (Real.sqrt_nonneg _)
              exact ⟨by linarith, hneg.trans ht_pos.le⟩
          rw [heq, Measure.addHaar_closedBall volume (0 : SpaceTwelve) (Real.sqrt_nonneg _)]
          have hrank : Module.finrank ℝ SpaceTwelve = 12 := by simp
          rw [hrank, sqrt_pow_twelve h1t]
          dsimp only [gn, fn, V12]
          rw [Set.indicator_of_mem hmem, min_eq_right ht_pos.le]
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
            min_eq_right h1t, sub_zero]
        · push Not at ht_pos
          have ht_lt0 : t < 0 := lt_of_le_of_ne ht_pos ht_ne0
          have hc_lt_t : c < t := lt_of_le_of_ne hmem.1 ht_nec.symm
          have ht2_lt_c2 : t ^ 2 < c ^ 2 := by nlinarith
          have hkt_pos : 0 < k * t ^ 2 := mul_pos hk_pos (sq_pos_of_ne_zero ht_ne0)
          have hkt_lt : k * t ^ 2 < 1 - t ^ 2 := by
            dsimp only [k]
            rw [div_mul_eq_mul_div, div_lt_iff₀ hc_sq_pos]
            nlinarith
          have h1t : 0 ≤ 1 - t ^ 2 := by linarith
          let r_in : ℝ := Real.sqrt (k * t ^ 2)
          let r_out : ℝ := Real.sqrt (1 - t ^ 2)
          have hrin_pos : 0 < r_in := Real.sqrt_pos.mpr hkt_pos
          have hrin_lt : r_in < r_out := Real.sqrt_lt_sqrt hkt_pos.le hkt_lt
          have heq : Prod.mk t ⁻¹' T =
              Metric.closedBall (0 : SpaceTwelve) r_out \ Metric.ball (0 : SpaceTwelve) r_in := by
            ext z
            simp only [mem_preimage, T, mem_ofPred_eq, Set.mem_sdiff, Metric.mem_closedBall,
              Metric.mem_ball, dist_zero_right, not_lt]
            constructor
            · rintro ⟨h1, h2⟩
              refine ⟨(Real.le_sqrt (norm_nonneg z) h1t).mpr (by linarith), ?_⟩
              have hsq : t ^ 2 ≤ c ^ 2 * (t ^ 2 + ‖z‖ ^ 2) := by
                have hneg1 : (-t) ≤ (-c) * Real.sqrt (t ^ 2 + ‖z‖ ^ 2) := by linarith
                have hms := mul_self_le_mul_self (by linarith : 0 ≤ -t) hneg1
                have hrt := Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + ‖z‖ ^ 2)
                nlinarith
              have hkz : k * t ^ 2 ≤ ‖z‖ ^ 2 := by
                dsimp only [k]
                rw [div_mul_eq_mul_div, div_le_iff₀ hc_sq_pos]
                linarith
              exact (Real.sqrt_le_left (norm_nonneg z)).mpr hkz
            · rintro ⟨hout, hin⟩
              have hz_out : ‖z‖ ^ 2 ≤ 1 - t ^ 2 := by
                have := sq_le_sq' (by linarith [norm_nonneg z, Real.sqrt_nonneg (1 - t ^ 2)]) hout
                rwa [Real.sq_sqrt h1t] at this
              have hz_in : k * t ^ 2 ≤ ‖z‖ ^ 2 := by
                have := sq_le_sq' (by linarith [norm_nonneg z, hrin_pos.le]) hin
                rwa [Real.sq_sqrt hkt_pos.le] at this
              dsimp only [k] at hz_in
              rw [div_mul_eq_mul_div, div_le_iff₀ hc_sq_pos] at hz_in
              have hcsq : (-t) ^ 2 ≤ ((-c) * Real.sqrt (t ^ 2 + ‖z‖ ^ 2)) ^ 2 := by
                rw [mul_pow, Real.sq_sqrt (by positivity)]
                linarith
              have hneg_le : -t ≤ (-c) * Real.sqrt (t ^ 2 + ‖z‖ ^ 2) := by
                have h1 : 0 ≤ -t := by linarith
                have h2 : 0 ≤ (-c) * Real.sqrt (t ^ 2 + ‖z‖ ^ 2) :=
                  mul_nonneg (by linarith) (Real.sqrt_nonneg _)
                nlinarith
              exact ⟨by linarith, by linarith⟩
          have hsub_ball : Metric.ball (0 : SpaceTwelve) r_in ⊆ Metric.closedBall (0 : SpaceTwelve) r_out :=
            (Metric.ball_subset_ball hrin_lt.le).trans Metric.ball_subset_closedBall
          rw [heq, measure_sdiff hsub_ball measurableSet_ball.nullMeasurableSet measure_ball_lt_top.ne,
            Measure.addHaar_closedBall volume (0 : SpaceTwelve) (Real.sqrt_nonneg _),
            Measure.addHaar_ball_of_pos volume (0 : SpaceTwelve) hrin_pos]
          have hrank : Module.finrank ℝ SpaceTwelve = 12 := by simp
          rw [hrank]
          dsimp only [r_out, r_in]
          rw [sqrt_pow_twelve h1t, sqrt_pow_twelve hkt_pos.le]
          change ENNReal.ofReal ((1 - t ^ 2) ^ 6) * V12 - ENNReal.ofReal ((k * t ^ 2) ^ 6) * V12 = _
          rw [← ENNReal.sub_mul (fun _ _ => hV12_ne_top),
            ← ENNReal.ofReal_sub _ (pow_nonneg hkt_pos.le 6)]
          dsimp only [gn, fn]
          rw [Set.indicator_of_mem hmem, min_eq_left ht_pos, min_eq_right hkt_lt.le]
      · have hempty : Prod.mk t ⁻¹' T = ∅ := by
          ext z
          simp only [mem_preimage, T, mem_ofPred_eq, mem_empty_iff_false, iff_false]
          rintro ⟨h1, h2⟩
          have ht_le1 : t ≤ 1 := by
            have : t ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖z‖]
            have habs : |t| ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
            exact (abs_le.mp habs).2
          have ht_lt_c : t < c := lt_of_not_ge fun hge => hmem ⟨hge, ht_le1⟩
          have ht_neg : t < 0 := lt_trans ht_lt_c hc0
          have hsq : t ^ 2 ≤ c ^ 2 * (t ^ 2 + ‖z‖ ^ 2) := by
            have hneg1 : (-t) ≤ (-c) * Real.sqrt (t ^ 2 + ‖z‖ ^ 2) := by linarith
            have hms := mul_self_le_mul_self (by linarith : 0 ≤ -t) hneg1
            have hrt := Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + ‖z‖ ^ 2)
            nlinarith
          have ht2_gt_c2 : c ^ 2 < t ^ 2 := by nlinarith
          have : t ^ 2 ≤ c ^ 2 := by nlinarith [hc_sq_pos, h1c2_pos]
          linarith
        dsimp only [gn]
        rw [hempty, measure_empty, Set.indicator_of_notMem hmem, ENNReal.ofReal_zero, zero_mul]
    have hgn_meas : Measurable (fun t => ENNReal.ofReal (gn t)) :=
      ENNReal.measurable_ofReal.comp (hfn_cont.measurable.indicator measurableSet_Icc)
    rw [lintegral_congr_ae hcongr, lintegral_mul_const _ hgn_meas]
    congr 1
    have hfn_nn : ∀ t ∈ Set.Icc c 1, 0 ≤ fn t := by
      intro t ht
      dsimp only [fn]
      have h1t : 0 ≤ 1 - t ^ 2 := by
        have ht2 : t ^ 2 ≤ 1 := by
          by_cases h0 : 0 ≤ t
          · nlinarith [ht.2]
          · nlinarith [ht.1, hc1]
        linarith
      have hmin_le : min (1 - t ^ 2) (k * (min t 0) ^ 2) ≤ 1 - t ^ 2 := min_le_left _ _
      have hmin_nn : 0 ≤ min (1 - t ^ 2) (k * (min t 0) ^ 2) :=
        le_min h1t (mul_nonneg hk_pos.le (sq_nonneg _))
      exact sub_nonneg.mpr (pow_le_pow_left₀ hmin_nn hmin_le 6)
    dsimp only [gn]
    rw [lintegral_Icc_indicator_eq_intervalIntegral hc2 hfn_cont.continuousOn hfn_nn]
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hfn_cont.intervalIntegrable (μ := volume) c 0) (hfn_cont.intervalIntegrable (μ := volume) 0 1)
    rw [← hsplit]
    have h1_eq : EqOn fn (fun t : ℝ => (1 - t ^ 2) ^ 6 - k ^ 6 * t ^ 12) (Set.uIcc c 0) := by
      rw [Set.uIcc_of_le hc0.le]
      intro t ht
      dsimp only [fn]
      rw [min_eq_left ht.2]
      have hle : k * t ^ 2 ≤ 1 - t ^ 2 := by
        dsimp only [k]
        rw [div_mul_eq_mul_div, div_le_iff₀ hc_sq_pos]
        have ht2 : t ^ 2 ≤ c ^ 2 := by nlinarith [ht.1, ht.2]
        nlinarith
      rw [min_eq_right hle]; ring
    have h2_eq : EqOn fn (fun t : ℝ => (1 - t ^ 2) ^ 6) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      intro t ht
      dsimp only [fn]
      rw [min_eq_right ht.1]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      rw [min_eq_right (by nlinarith [ht.1, ht.2])]
      ring
    rw [intervalIntegral.integral_congr h1_eq, intervalIntegral.integral_congr h2_eq]
    have hd1 : ∀ t ∈ Set.uIcc c 0,
        HasDerivAt (fun u : ℝ => sliceAntiderivTwelve u - k ^ 6 * u ^ 13 / 13)
          ((1 - t ^ 2) ^ 6 - k ^ 6 * t ^ 12) t := by
      intro t _
      have hk13 : HasDerivAt (fun u : ℝ => k ^ 6 * u ^ 13 / 13) (k ^ 6 * t ^ 12) t := by
        have h := ((hasDerivAt_pow 13 t).const_mul (k ^ 6)).div_const 13
        convert h using 1; push_cast; ring
      exact (hasDerivAt_sliceTwelve t).sub hk13
    have hd2 : ∀ t ∈ Set.uIcc 0 1, HasDerivAt sliceAntiderivTwelve ((1 - t ^ 2) ^ 6) t :=
      fun t _ => hasDerivAt_sliceTwelve t
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    rw [← ENNReal.ofReal_mul (capPolyThirteen_nonneg hc1.le hc2)]
    congr 1
    dsimp only [k]
    unfold capPolyThirteen sliceAntiderivTwelve
    field_simp [hc0.ne]
    ring

/-- General `S¹²` cone-cap volume inside `bThirteenBall` for any unit vector `a ∈ S¹²` (`‖a‖ = 1`) and
`c ∈ (-1, 1]`. -/
theorem volume_bThirteen_cap_eq (a : SpaceThirteen) (ha : ‖a‖ = 1) {c : ℝ} (hc1 : -1 < c) (hc2 : c ≤ 1) :
    volume {y : SpaceThirteen | y ∈ bThirteenBall ∧ c ≤ inner ℝ a y / ‖y‖} =
      ENNReal.ofReal (capPolyThirteen c) * volume bThirteenBall := by
  rcases exists_linearIsometryEquiv_unit_to_eZero ha with ⟨U, hUa⟩
  let S₀ : Set SpaceThirteen := {y : SpaceThirteen | y ∈ bThirteenBall ∧ c ≤ y 0 / ‖y‖}
  have hS₀_meas : MeasurableSet S₀ := by
    have hm : Measurable (fun y : SpaceThirteen => y 0 / ‖y‖) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin 13 => ℝ) 0).measurable).div continuous_norm.measurable
    exact measurableSet_bThirteenBall.inter (measurableSet_le measurable_const hm)
  have hpre : U ⁻¹' S₀ = {y : SpaceThirteen | y ∈ bThirteenBall ∧ c ≤ inner ℝ a y / ‖y‖} := by
    ext y
    have hin : (U y) 0 = inner ℝ a y := by
      rw [← inner_eZero (U y), ← hUa, U.inner_map_map]
    have h0 : U y = 0 ↔ y = 0 := by rw [← norm_eq_zero, U.norm_map, norm_eq_zero]
    simp only [mem_preimage, S₀, bThirteenBall, mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff,
      Metric.mem_closedBall, dist_zero_right, U.norm_map, hin, h0]
  rw [← hpre, U.measurePreserving.measure_preimage hS₀_meas.nullMeasurableSet,
    volume_bThirteen_north_cap_eq hc1 hc2]

/-- **Single-Ball Isotropic Fourier Phase Average on `B¹³ \ {0}`**:
For all `ξ ∈ ℝ¹³`, integrating `cos ⟨ξ, ‖y‖⁻¹ • y⟩` over `y ∈ bThirteenBall` equals
`omegaThirteen ‖ξ‖ * (volume bThirteenBall).toReal`. -/
theorem setIntegral_bThirteen_cos_unit (ξ : SpaceThirteen) :
    (∫ y in bThirteenBall, Real.cos (inner ℝ ξ (‖y‖⁻¹ • y))) =
      omegaThirteen ‖ξ‖ * (volume bThirteenBall).toReal := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [omegaThirteen, Measure.real]
  · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    let x : ℝ := ‖ξ‖
    let a : SpaceThirteen := x⁻¹ • ξ
    have ha_norm : ‖a‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξ_pos), inv_mul_cancel₀ hξ_pos.ne']
    let Y : SpaceThirteen → ℝ := fun y => inner ℝ a y / ‖y‖
    have hY_meas : Measurable Y :=
      ((continuous_const.inner continuous_id).measurable).div continuous_norm.measurable
    have hinner_eq : ∀ y ∈ bThirteenBall, inner ℝ ξ (‖y‖⁻¹ • y) = x * Y y := by
      intro y _
      have hξ_eq : ξ = x • a := by
        dsimp only [a, x]; rw [smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
      conv_lhs => rw [hξ_eq]
      rw [real_inner_smul_left, real_inner_smul_right]
      dsimp only [Y]; ring
    have hY_bounds : ∀ y ∈ bThirteenBall, -1 ≤ Y y ∧ Y y ≤ 1 := by
      intro y hy
      have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy.2
      have habs : |Y y| ≤ 1 := by
        dsimp only [Y]
        rw [abs_div, abs_of_pos hy_pos, div_le_one hy_pos]
        calc |inner ℝ a y| ≤ ‖a‖ * ‖y‖ := abs_real_inner_le_norm a y
          _ = ‖y‖ := by rw [ha_norm, one_mul]
      exact abs_le.mp habs
    let I : Set ℝ := Set.Ioc (-1 : ℝ) 1
    let S_le : Set (SpaceThirteen × ℝ) := {p | p.2 ≤ Y p.1}
    have hS_le_meas : MeasurableSet S_le :=
      measurableSet_le measurable_snd (hY_meas.comp measurable_fst)
    let F : SpaceThirteen × ℝ → ℝ := S_le.indicator (fun p => -x * Real.sin (x * p.2))
    have hF_meas : Measurable F :=
      (measurable_const.mul (Real.continuous_sin.measurable.comp (measurable_const.mul measurable_snd))).indicator
        hS_le_meas
    have hprod_lt_top : (volume.prod volume) (bThirteenBall ×ˢ I) < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top volume_bThirteenBall_lt_top measure_Ioc_lt_top
    have hF_int : IntegrableOn F (bThirteenBall ×ˢ I) (volume.prod volume) := by
      refine Measure.integrableOn_of_bounded hprod_lt_top.ne hF_meas.aestronglyMeasurable
        (M := x) (Filter.Eventually.of_forall fun p => ?_)
      dsimp only [F]
      by_cases hp : p ∈ S_le
      · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hξ_pos]
        exact mul_le_of_le_one_right hξ_pos.le (Real.abs_sin_le_one _)
      · rw [Set.indicator_of_notMem hp, norm_zero]; exact hξ_pos.le
    have hfiber_y : ∀ y ∈ bThirteenBall, (∫ c in I, F (y, c)) = Real.cos (x * Y y) - Real.cos x := by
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
        (∫ p in bThirteenBall ×ˢ I, F p ∂(volume.prod volume)) =
          (∫ y in bThirteenBall, Real.cos (inner ℝ ξ (‖y‖⁻¹ • y))) -
            Real.cos x * (volume bThirteenBall).toReal := by
      rw [MeasureTheory.setIntegral_prod F hF_int,
        MeasureTheory.setIntegral_congr_fun measurableSet_bThirteenBall hfiber_y]
      have hcos_int : IntegrableOn (fun y => Real.cos (x * Y y)) bThirteenBall volume := by
        have hm : Measurable (fun y => Real.cos (x * Y y)) :=
          Real.continuous_cos.measurable.comp (measurable_const.mul hY_meas)
        refine Measure.integrableOn_of_bounded volume_bThirteenBall_lt_top.ne hm.aestronglyMeasurable
          (M := 1) (Filter.Eventually.of_forall fun y => ?_)
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
      have hconst_int : IntegrableOn (fun _ : SpaceThirteen => Real.cos x) bThirteenBall volume :=
        integrableOn_const volume_bThirteenBall_lt_top.ne
      rw [MeasureTheory.integral_sub hcos_int hconst_int, MeasureTheory.setIntegral_const,
        smul_eq_mul, mul_comm (volume.real bThirteenBall), Measure.real]
      congr 1
      refine MeasureTheory.setIntegral_congr_fun measurableSet_bThirteenBall fun y hy => ?_
      rw [hinner_eq y hy]
    have hF_swap_int :
        IntegrableOn (fun pc : ℝ × SpaceThirteen => F pc.swap) (I ×ˢ bThirteenBall) (volume.prod volume) := by
      have hswap_lt_top : (volume.prod volume) (I ×ˢ bThirteenBall) < ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top measure_Ioc_lt_top volume_bThirteenBall_lt_top
      have hswap_meas : Measurable (fun pc : ℝ × SpaceThirteen => F pc.swap) :=
        hF_meas.comp measurable_swap
      refine Measure.integrableOn_of_bounded hswap_lt_top.ne hswap_meas.aestronglyMeasurable
        (M := x) (Filter.Eventually.of_forall fun pc => ?_)
      dsimp only [F]
      by_cases hp : pc.swap ∈ S_le
      · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hξ_pos]
        exact mul_le_of_le_one_right hξ_pos.le (Real.abs_sin_le_one _)
      · rw [Set.indicator_of_notMem hp, norm_zero]; exact hξ_pos.le
    have hfiber_c : ∀ c ∈ I,
        (∫ y in bThirteenBall, F (y, c)) =
          (capPolyThirteen c * (-x * Real.sin (x * c))) * (volume bThirteenBall).toReal := by
      intro c hc
      let C_cap : Set SpaceThirteen := {y | c ≤ Y y}
      have hC_meas : MeasurableSet C_cap := measurableSet_le measurable_const hY_meas
      have hF_c : (fun y : SpaceThirteen => F (y, c)) =
          C_cap.indicator (fun _ => -x * Real.sin (x * c)) := by
        ext y; simp [F, S_le, C_cap, Set.indicator_apply]
      rw [hF_c, MeasureTheory.setIntegral_indicator hC_meas, MeasureTheory.setIntegral_const,
        smul_eq_mul, Measure.real]
      have hcap_eq : bThirteenBall ∩ C_cap = {y : SpaceThirteen | y ∈ bThirteenBall ∧ c ≤ inner ℝ a y / ‖y‖} := rfl
      rw [hcap_eq, volume_bThirteen_cap_eq a ha_norm hc.1 hc.2, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (capPolyThirteen_nonneg hc.1.le hc.2)]
      ring
    have hRHS :
        (∫ p in bThirteenBall ×ˢ I, F p ∂(volume.prod volume)) =
          (omegaThirteen x - Real.cos x) * (volume bThirteenBall).toReal := by
      rw [← MeasureTheory.setIntegral_prod_swap bThirteenBall I F,
        MeasureTheory.setIntegral_prod _ hF_swap_int]
      have hswap_apply : ∀ c ∈ I,
          (∫ y in bThirteenBall, F (Prod.swap (c, y))) =
            (capPolyThirteen c * (-x * Real.sin (x * c))) * (volume bThirteenBall).toReal :=
        fun c hc => hfiber_c c hc
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hswap_apply,
        ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      have hcont_cap : Continuous capPolyThirteen := by unfold capPolyThirteen; fun_prop
      have hibp :
          (∫ c in (-1 : ℝ)..1,
            (capPolyThirteen c * (-x * Real.sin (x * c)) -
              (693 / 512 : ℝ) * (1 - c ^ 2) ^ 5 * Real.cos (x * c))) =
            -Real.cos x := by
        have hd : ∀ c ∈ Set.uIcc (-1 : ℝ) 1,
            HasDerivAt (fun u : ℝ => capPolyThirteen u * Real.cos (x * u))
              (capPolyThirteen c * (-x * Real.sin (x * c)) -
                (693 / 512 : ℝ) * (1 - c ^ 2) ^ 5 * Real.cos (x * c)) c := by
          intro c _
          have hp := hasDerivAt_capPolyThirteen c
          have hlin : HasDerivAt (fun u : ℝ => x * u) x c := by
            simpa using (hasDerivAt_id' c).const_mul x
          have hcos : HasDerivAt (fun u : ℝ => Real.cos (x * u)) (-Real.sin (x * c) * x) c :=
            hlin.cos
          convert hp.mul hcos using 1; ring
        have hc_diff : Continuous (fun c : ℝ =>
            capPolyThirteen c * (-x * Real.sin (x * c)) -
              (693 / 512 : ℝ) * (1 - c ^ 2) ^ 5 * Real.cos (x * c)) :=
          (hcont_cap.mul (by fun_prop)).sub (by fun_prop)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_diff.intervalIntegrable _ _)]
        unfold capPolyThirteen
        simp only [mul_one, mul_neg_one, Real.cos_neg]
        ring
      have hi1 : IntervalIntegrable (fun c : ℝ => capPolyThirteen c * (-x * Real.sin (x * c))) volume (-1) 1 :=
        (hcont_cap.mul (by fun_prop)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun c : ℝ => (693 / 512 : ℝ) * (1 - c ^ 2) ^ 5 * Real.cos (x * c)) volume (-1) 1 :=
        (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub hi1 hi2] at hibp
      have hom : (∫ c in (-1 : ℝ)..1, (693 / 512 : ℝ) * (1 - c ^ 2) ^ 5 * Real.cos (x * c)) = omegaThirteen x := by
        have hmul : (fun c : ℝ => (693 / 512 : ℝ) * (1 - c ^ 2) ^ 5 * Real.cos (x * c)) =
            (fun c : ℝ => (693 / 512 : ℝ) * ((1 - c ^ 2) ^ 5 * Real.cos (x * c))) := by
          ext c; ring
        rw [hmul, intervalIntegral.integral_const_mul, ← omegaThirteen_eq_integral x]
      rw [hom] at hibp
      rw [intervalIntegral.integral_mul_const]
      have hval : (∫ c in (-1 : ℝ)..1, capPolyThirteen c * (-x * Real.sin (x * c))) = omegaThirteen x - Real.cos x := by linarith
      rw [hval]
    dsimp only [x] at hLHS hRHS
    linarith

/-! ## Bochner Positive Semidefiniteness & Orthonormal Plane Frame `rotTwoDim` -/

/-- **Bochner Positive Semidefiniteness of the 13D Spherical Fourier Kernel `omegaThirteen`**:
For every `r ≥ 0`, finite point configuration `pts : Fin m → SpaceThirteen`, and real weights
`z : Fin m → ℝ`, `0 ≤ ∑ i, ∑ j, z i * z j * omegaThirteen (r * dist (pts i) (pts j))`. -/
theorem omegaThirteen_matrix_posSemidef {m : ℕ} {r : ℝ} (hr : 0 ≤ r)
    (pts : Fin m → SpaceThirteen) (z : Fin m → ℝ) :
    0 ≤ ∑ i : Fin m, ∑ j : Fin m, z i * z j * omegaThirteen (r * dist (pts i) (pts j)) := by
  let V : ℝ := (volume bThirteenBall).toReal
  have hV_pos : 0 < V := volume_bThirteenBall_toReal_pos
  have hpair : ∀ i j : Fin m,
      (∫ y in bThirteenBall,
        z i * z j * Real.cos (inner ℝ (r • (pts i - pts j)) (‖y‖⁻¹ • y))) =
        (z i * z j * omegaThirteen (r * dist (pts i) (pts j))) * V := by
    intro i j
    rw [MeasureTheory.integral_const_mul, setIntegral_bThirteen_cos_unit, norm_smul,
      Real.norm_eq_abs, abs_of_nonneg hr, ← dist_eq_norm]
    dsimp only [V]; ring
  have hint_pair : ∀ i j : Fin m,
      IntegrableOn
        (fun y : SpaceThirteen => z i * z j * Real.cos (inner ℝ (r • (pts i - pts j)) (‖y‖⁻¹ • y)))
        bThirteenBall volume := by
    intro i j
    have hm : Measurable (fun y : SpaceThirteen =>
        z i * z j * Real.cos (inner ℝ (r • (pts i - pts j)) (‖y‖⁻¹ • y))) :=
      measurable_const.mul (Real.continuous_cos.measurable.comp
        (continuous_inner.measurable.comp
          (measurable_const.prodMk ((continuous_norm.measurable.inv).smul measurable_id))))
    refine Measure.integrableOn_of_bounded volume_bThirteenBall_lt_top.ne hm.aestronglyMeasurable
      (M := |z i * z j|) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hsum_int :
      (∫ y in bThirteenBall,
        ∑ i : Fin m, ∑ j : Fin m,
          z i * z j * Real.cos (inner ℝ (r • (pts i - pts j)) (‖y‖⁻¹ • y))) =
        (∑ i : Fin m, ∑ j : Fin m, z i * z j * omegaThirteen (r * dist (pts i) (pts j))) * V := by
    rw [MeasureTheory.integral_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => hint_pair i j]
    simp_rw [MeasureTheory.integral_finsetSum _ fun j _ => hint_pair _ j, hpair,
      ← Finset.sum_mul]
  have hpoint_nn : ∀ y : SpaceThirteen,
      0 ≤ ∑ i : Fin m, ∑ j : Fin m,
        z i * z j * Real.cos (inner ℝ (r • (pts i - pts j)) (‖y‖⁻¹ • y)) := by
    intro y
    let θ : Fin m → ℝ := fun i => inner ℝ (r • pts i) (‖y‖⁻¹ • y)
    have hcos : ∀ i j : Fin m,
        Real.cos (inner ℝ (r • (pts i - pts j)) (‖y‖⁻¹ • y)) =
          Real.cos (θ i) * Real.cos (θ j) + Real.sin (θ i) * Real.sin (θ j) := by
      intro i j
      have hsub : inner ℝ (r • (pts i - pts j)) (‖y‖⁻¹ • y) = θ i - θ j := by
        dsimp only [θ]
        rw [smul_sub, inner_sub_left]
      rw [hsub, Real.cos_sub]
    have hsq :
        (∑ i : Fin m, ∑ j : Fin m,
          z i * z j * Real.cos (inner ℝ (r • (pts i - pts j)) (‖y‖⁻¹ • y))) =
          (∑ i : Fin m, z i * Real.cos (θ i)) ^ 2 +
            (∑ i : Fin m, z i * Real.sin (θ i)) ^ 2 := by
      simp_rw [hcos, sq, Finset.sum_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsq]
    positivity
  have hint_nn : 0 ≤ (∑ i : Fin m, ∑ j : Fin m, z i * z j * omegaThirteen (r * dist (pts i) (pts j))) * V := by
    rw [← hsum_int]
    exact MeasureTheory.setIntegral_nonneg measurableSet_bThirteenBall fun y _ => hpoint_nn y
  exact nonneg_of_mul_nonneg_left hint_nn hV_pos

/-- Component of `z` orthogonal to `y` in `ℝ¹³`. -/
def orthoProjPerp (y z : SpaceThirteen) : SpaceThirteen :=
  z - (inner ℝ y z / ‖y‖ ^ 2) • y

/-- Positive-measure `O(13)`-invariant domain of non-collinear vector pairs in `B¹³ × B¹³`. -/
def rotDomain : Set (SpaceThirteen × SpaceThirteen) :=
  {p | ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1 ∧ p.1 ≠ 0 ∧ orthoProjPerp p.1 p.2 ≠ 0}

/-- First unit frame vector `u₀(y, z) = ‖y‖⁻¹ • y`. -/
def rotUnitZero (p : SpaceThirteen × SpaceThirteen) : SpaceThirteen :=
  ‖p.1‖⁻¹ • p.1

/-- Second unit frame vector `u₁(y, z) = ‖orthoProjPerp y z‖⁻¹ • orthoProjPerp y z`. -/
def rotUnitOne (p : SpaceThirteen × SpaceThirteen) : SpaceThirteen :=
  ‖orthoProjPerp p.1 p.2‖⁻¹ • orthoProjPerp p.1 p.2

/-- Isometric planar embedding `(x₀, x₁) ↦ x₀ u₀(p) + x₁ u₁(p) ∈ ℝ¹³`. -/
def rotTwoDim (p : SpaceThirteen × SpaceThirteen) (x0 x1 : ℝ) : SpaceThirteen :=
  x0 • rotUnitZero p + x1 • rotUnitOne p

theorem measurable_orthoProjPerp : Measurable (fun p : SpaceThirteen × SpaceThirteen => orthoProjPerp p.1 p.2) := by
  unfold orthoProjPerp
  refine measurable_snd.sub ?_
  exact (((continuous_fst.inner continuous_snd).measurable.div
    ((continuous_norm.comp continuous_fst).pow 2).measurable).smul measurable_fst)

theorem measurableSet_rotDomain : MeasurableSet rotDomain := by
  have h1 : MeasurableSet {p : SpaceThirteen × SpaceThirteen | ‖p.1‖ ≤ 1} :=
    (isClosed_le (continuous_norm.comp continuous_fst) continuous_const).measurableSet
  have h2 : MeasurableSet {p : SpaceThirteen × SpaceThirteen | ‖p.2‖ ≤ 1} :=
    (isClosed_le (continuous_norm.comp continuous_snd) continuous_const).measurableSet
  have h3 : MeasurableSet {p : SpaceThirteen × SpaceThirteen | p.1 ≠ 0} :=
    ((measurableSet_singleton (0 : SpaceThirteen)).preimage measurable_fst).compl
  have h4 : MeasurableSet {p : SpaceThirteen × SpaceThirteen | orthoProjPerp p.1 p.2 ≠ 0} :=
    ((measurableSet_singleton (0 : SpaceThirteen)).preimage measurable_orthoProjPerp).compl
  exact h1.inter (h2.inter (h3.inter h4))

theorem measurable_rotTwoDim (x0 x1 : ℝ) : Measurable (fun p : SpaceThirteen × SpaceThirteen => rotTwoDim p x0 x1) := by
  unfold rotTwoDim rotUnitZero rotUnitOne
  have hu0 : Measurable (fun p : SpaceThirteen × SpaceThirteen => ‖p.1‖⁻¹ • p.1) :=
    ((continuous_norm.comp continuous_fst).measurable.inv).smul measurable_fst
  have hu1 : Measurable (fun p : SpaceThirteen × SpaceThirteen =>
      ‖orthoProjPerp p.1 p.2‖⁻¹ • orthoProjPerp p.1 p.2) :=
    ((continuous_norm.measurable.comp measurable_orthoProjPerp).inv).smul measurable_orthoProjPerp
  exact (hu0.const_smul x0).add (hu1.const_smul x1)

theorem volume_rotDomain_lt_top : volume rotDomain < ⊤ := by
  have hsub : rotDomain ⊆
      Metric.closedBall (0 : SpaceThirteen) 1 ×ˢ Metric.closedBall (0 : SpaceThirteen) 1 := by
    rintro ⟨y, z⟩ ⟨hy, hz, _, _⟩
    exact ⟨by simpa using hy, by simpa using hz⟩
  refine (measure_mono hsub).trans_lt ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_closedBall_lt_top measure_closedBall_lt_top

theorem volume_rotDomain_toReal_pos : 0 < (volume rotDomain).toReal := by
  let B0 : Set SpaceThirteen := Metric.ball ((1 / 2 : ℝ) • eZero) (1 / 8)
  let B1 : Set SpaceThirteen := Metric.ball ((1 / 2 : ℝ) • eOne) (1 / 8)
  have hsub : B0 ×ˢ B1 ⊆ rotDomain := by
    rintro ⟨y, z⟩ ⟨hy, hz⟩
    dsimp only at hy hz
    rw [Metric.mem_ball, dist_eq_norm] at hy hz
    have hy_norm : ‖y‖ ≤ 1 := by
      calc ‖y‖ = ‖(y - (1 / 2 : ℝ) • eZero) + (1 / 2 : ℝ) • eZero‖ := by abel_nf
        _ ≤ ‖y - (1 / 2 : ℝ) • eZero‖ + ‖(1 / 2 : ℝ) • eZero‖ := norm_add_le _ _
        _ ≤ 1 / 8 + 1 / 2 := by
            rw [norm_smul, norm_eZero, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            linarith
        _ ≤ 1 := by norm_num
    have hz_norm58 : ‖z‖ ≤ 5 / 8 := by
      calc ‖z‖ = ‖(z - (1 / 2 : ℝ) • eOne) + (1 / 2 : ℝ) • eOne‖ := by abel_nf
        _ ≤ ‖z - (1 / 2 : ℝ) • eOne‖ + ‖(1 / 2 : ℝ) • eOne‖ := norm_add_le _ _
        _ ≤ 1 / 8 + 1 / 2 := by
            rw [norm_smul, norm_eOne, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
            linarith
        _ = 5 / 8 := by norm_num
    have hy0_gt : 3 / 8 < y 0 := by
      have hcoord := abs_coord_le_normThirteen (y - (1 / 2 : ℝ) • eZero) 0
      have hval : (y - (1 / 2 : ℝ) • eZero) 0 = y 0 - 1 / 2 := by
        simp [PiLp.sub_apply, PiLp.smul_apply]
      rw [hval] at hcoord
      have : |y 0 - 1 / 2| < 1 / 8 := lt_of_le_of_lt hcoord hy
      rw [abs_lt] at this; linarith
    have hy_norm_gt : 3 / 8 < ‖y‖ := by
      have h := abs_coord_le_normThirteen y 0
      linarith [le_abs_self (y 0)]
    have hy1_abs : |y 1| < 1 / 8 := by
      have hcoord := abs_coord_le_normThirteen (y - (1 / 2 : ℝ) • eZero) 1
      have hval : (y - (1 / 2 : ℝ) • eZero) 1 = y 1 := by
        simp [PiLp.sub_apply, PiLp.smul_apply]
      rw [hval] at hcoord
      exact lt_of_le_of_lt hcoord hy
    have hz1_gt : 3 / 8 < z 1 := by
      have hcoord := abs_coord_le_normThirteen (z - (1 / 2 : ℝ) • eOne) 1
      have hval : (z - (1 / 2 : ℝ) • eOne) 1 = z 1 - 1 / 2 := by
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

theorem rotUnit_orthonormal {p : SpaceThirteen × SpaceThirteen} (hp : p ∈ rotDomain) :
    ‖rotUnitZero p‖ = 1 ∧ ‖rotUnitOne p‖ = 1 ∧ inner ℝ (rotUnitZero p) (rotUnitOne p) = 0 := by
  rcases hp with ⟨_, _, hy_ne, hw_ne⟩
  have hy_pos : 0 < ‖p.1‖ := norm_pos_iff.mpr hy_ne
  have hw_pos : 0 < ‖orthoProjPerp p.1 p.2‖ := norm_pos_iff.mpr hw_ne
  refine ⟨?_, ?_, ?_⟩
  · unfold rotUnitZero
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos), inv_mul_cancel₀ hy_pos.ne']
  · unfold rotUnitOne
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hw_pos), inv_mul_cancel₀ hw_pos.ne']
  · unfold rotUnitZero rotUnitOne orthoProjPerp
    rw [real_inner_smul_left, real_inner_smul_right, inner_sub_right, inner_smul_right,
      real_inner_self_eq_norm_sq]
    have hy2_ne : ‖p.1‖ ^ 2 ≠ 0 := pow_ne_zero 2 hy_pos.ne'
    rw [div_mul_cancel₀ _ hy2_ne, sub_self, mul_zero, mul_zero]

theorem norm_rotTwoDim {p : SpaceThirteen × SpaceThirteen} (hp : p ∈ rotDomain) (x0 x1 : ℝ) :
    ‖rotTwoDim p x0 x1‖ = Real.sqrt (x0 ^ 2 + x1 ^ 2) := by
  rcases rotUnit_orthonormal hp with ⟨hu0, hu1, hperp⟩
  have hsq : ‖rotTwoDim p x0 x1‖ ^ 2 = x0 ^ 2 + x1 ^ 2 := by
    unfold rotTwoDim
    rw [norm_add_sq_real, norm_smul, norm_smul, hu0, hu1, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hperp]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

theorem dist_rotTwoDim {p : SpaceThirteen × SpaceThirteen} (hp : p ∈ rotDomain) (a0 a1 b0 b1 : ℝ) :
    dist (rotTwoDim p a0 a1) (rotTwoDim p b0 b1) = Real.sqrt ((a0 - b0) ^ 2 + (a1 - b1) ^ 2) := by
  rw [dist_eq_norm]
  have hsub : rotTwoDim p a0 a1 - rotTwoDim p b0 b1 = rotTwoDim p (a0 - b0) (a1 - b1) := by
    unfold rotTwoDim
    rw [sub_smul, sub_smul]
    abel
  rw [hsub, norm_rotTwoDim hp]

theorem orthoProjPerp_map (U : SpaceThirteen ≃ₗᵢ[ℝ] SpaceThirteen) (y z : SpaceThirteen) :
    orthoProjPerp (U y) (U z) = U (orthoProjPerp y z) := by
  unfold orthoProjPerp
  rw [U.inner_map_map, U.norm_map, map_sub, map_smul]

theorem rotTwoDim_map (U : SpaceThirteen ≃ₗᵢ[ℝ] SpaceThirteen) (p : SpaceThirteen × SpaceThirteen) (x0 x1 : ℝ) :
    rotTwoDim (U p.1, U p.2) x0 x1 = U (rotTwoDim p x0 x1) := by
  unfold rotTwoDim rotUnitZero rotUnitOne
  simp only [U.norm_map, orthoProjPerp_map, map_add, map_smul]

theorem preimage_prod_rotDomain (U : SpaceThirteen ≃ₗᵢ[ℝ] SpaceThirteen) :
    (Prod.map U U) ⁻¹' rotDomain = rotDomain := by
  ext ⟨y, z⟩
  have h0 : ∀ v : SpaceThirteen, U v = 0 ↔ v = 0 := fun v => by rw [← norm_eq_zero, U.norm_map, norm_eq_zero]
  simp only [mem_preimage, Prod.map_apply, rotDomain, mem_ofPred_eq, U.norm_map,
    orthoProjPerp_map, ne_eq, h0]

/-- **Two-Vector Plane Frame Rotational Average Theorem in `ℝ¹³`**:
For every `ξ ∈ ℝ¹³` and every planar displacement `(x₀, x₁) ∈ ℝ²`,
`∫ p in rotDomain, cos ⟨ξ, rotTwoDim p x₀ x₁⟩ = omegaThirteen (‖ξ‖ * √(x₀² + x₁²)) * (volume rotDomain).toReal`. -/
theorem setIntegral_rotDomain_cos_inner (ξ : SpaceThirteen) (x0 x1 : ℝ) :
    (∫ p in rotDomain, Real.cos (inner ℝ ξ (rotTwoDim p x0 x1))) =
      omegaThirteen (‖ξ‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) * (volume rotDomain).toReal := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [omegaThirteen, Measure.real]
  · have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
    let Φ : SpaceThirteen → ℝ := fun η => ∫ p in rotDomain, Real.cos (inner ℝ η (rotTwoDim p x0 x1))
    have hΦ_inv : ∀ (U : SpaceThirteen ≃ₗᵢ[ℝ] SpaceThirteen) (η : SpaceThirteen), Φ (U.symm η) = Φ η := by
      intro U η
      let ψ : SpaceThirteen × SpaceThirteen → SpaceThirteen × SpaceThirteen := Prod.map U U
      have hmp : MeasurePreserving ψ volume volume := by
        rw [Measure.volume_eq_prod]
        exact U.measurePreserving.prod U.measurePreserving
      have hemb : MeasurableEmbedding ψ :=
        (U.toHomeomorph.prodCongr U.toHomeomorph).measurableEmbedding
      dsimp only [Φ]
      have hset := hmp.setIntegral_preimage_emb hemb
        (fun q : SpaceThirteen × SpaceThirteen => Real.cos (inner ℝ η (rotTwoDim q x0 x1))) rotDomain
      rw [preimage_prod_rotDomain U] at hset
      rw [← hset]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_rotDomain fun p _ => ?_
      change Real.cos (inner ℝ (U.symm η) (rotTwoDim p x0 x1)) =
        Real.cos (inner ℝ η (rotTwoDim (U p.1, U p.2) x0 x1))
      rw [rotTwoDim_map U p x0 x1, ← U.inner_map_map (U.symm η) (rotTwoDim p x0 x1), U.apply_symm_apply]
    have hΦ_ball : ∀ y ∈ bThirteenBall, Φ ξ = Φ (‖ξ‖ • (‖y‖⁻¹ • y)) := by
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
    let G : SpaceThirteen × (SpaceThirteen × SpaceThirteen) → ℝ :=
      fun yp => Real.cos (inner ℝ (‖ξ‖ • (‖yp.1‖⁻¹ • yp.1)) (rotTwoDim yp.2 x0 x1))
    have hG_meas : Measurable G := by
      refine Real.continuous_cos.measurable.comp ?_
      have hm1 : Measurable (fun yp : SpaceThirteen × (SpaceThirteen × SpaceThirteen) => ‖ξ‖ • (‖yp.1‖⁻¹ • yp.1)) :=
        ((continuous_norm.comp continuous_fst).measurable.inv.smul measurable_fst).const_smul ‖ξ‖
      have hm2 : Measurable (fun yp : SpaceThirteen × (SpaceThirteen × SpaceThirteen) => rotTwoDim yp.2 x0 x1) :=
        (measurable_rotTwoDim x0 x1).comp measurable_snd
      exact continuous_inner.measurable.comp (hm1.prodMk hm2)
    have hprod_lt_top : (volume.prod volume) (bThirteenBall ×ˢ rotDomain) < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top volume_bThirteenBall_lt_top volume_rotDomain_lt_top
    have hG_int : IntegrableOn G (bThirteenBall ×ˢ rotDomain) (volume.prod volume) := by
      refine Measure.integrableOn_of_bounded hprod_lt_top.ne hG_meas.aestronglyMeasurable
        (M := 1) (Filter.Eventually.of_forall fun _ => ?_)
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    have hG_swap_int : IntegrableOn (fun py : (SpaceThirteen × SpaceThirteen) × SpaceThirteen => G py.swap)
        (rotDomain ×ˢ bThirteenBall) (volume.prod volume) := by
      have hswap_lt : (volume.prod volume) (rotDomain ×ˢ bThirteenBall) < ⊤ := by
        rw [Measure.prod_prod]
        exact ENNReal.mul_lt_top volume_rotDomain_lt_top volume_bThirteenBall_lt_top
      refine Measure.integrableOn_of_bounded hswap_lt.ne (hG_meas.comp measurable_swap).aestronglyMeasurable
        (M := 1) (Filter.Eventually.of_forall fun _ => ?_)
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    have h_avg1 :
        (∫ yp in bThirteenBall ×ˢ rotDomain, G yp ∂(volume.prod volume)) =
          Φ ξ * (volume bThirteenBall).toReal := by
      rw [MeasureTheory.setIntegral_prod G hG_int]
      have hcongr : EqOn (fun y : SpaceThirteen => ∫ p in rotDomain, G (y, p))
          (fun _ => Φ ξ) bThirteenBall := fun y hy => (hΦ_ball y hy).symm
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_bThirteenBall hcongr,
        MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    have h_avg2 :
        (∫ yp in bThirteenBall ×ˢ rotDomain, G yp ∂(volume.prod volume)) =
          (omegaThirteen (‖ξ‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) * (volume rotDomain).toReal) *
            (volume bThirteenBall).toReal := by
      rw [← MeasureTheory.setIntegral_prod_swap bThirteenBall rotDomain G,
        MeasureTheory.setIntegral_prod _ hG_swap_int]
      have hcongr : EqOn (fun p : SpaceThirteen × SpaceThirteen => ∫ y in bThirteenBall, G (Prod.swap (p, y)))
          (fun _ => omegaThirteen (‖ξ‖ * Real.sqrt (x0 ^ 2 + x1 ^ 2)) * (volume bThirteenBall).toReal)
          rotDomain := by
        intro p hp
        have hin : ∀ y : SpaceThirteen, G (y, p) =
            Real.cos (inner ℝ (‖ξ‖ • rotTwoDim p x0 x1) (‖y‖⁻¹ • y)) := by
          intro y
          dsimp only [G]
          congr 1
          rw [real_inner_smul_left, real_inner_smul_left, real_inner_comm,
            real_inner_smul_left, real_inner_smul_right]
        simp_rw [Prod.swap_prod_mk, hin]
        rw [setIntegral_bThirteen_cos_unit (‖ξ‖ • rotTwoDim p x0 x1), norm_smul, norm_rotTwoDim hp,
          Real.norm_eq_abs, abs_of_pos hξ_pos]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_rotDomain hcongr,
        MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
      ring
    have hVb_ne : (volume bThirteenBall).toReal ≠ 0 := volume_bThirteenBall_toReal_pos.ne'
    exact mul_right_cancel₀ hVb_ne (h_avg1.symm.trans h_avg2)

end

end TruthMines.UnitDistanceDensityThirteenDim
