module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TruthMines.Results.TetrahedronPackingDensity.ConeMeasures


/-!
# 2D Circular-Segment Areas, Convex Cap-Sum Inequality, and the 3D Cap-Volume Limit

This module establishes:
1. Measure-preserving 2D orthogonal rotations `rot2DEquiv` on `ℝ × ℝ` and the exact 2D area formula
   for arbitrary circular segments of a disk `D_R` (`volume_circularSegment2D_lt_eq`, also reused in
   `WedgeVolumeDerivatives.lean`).
2. The convex extreme-point inequality on `[0, π / 2]` for `g(β) = β - sin β * cos β`, showing that
   whenever `β_i ∈ [0, π / 2]` satisfy `∑ β_i ≤ π - θ / 2`,
   `∑ (β_i - sin β_i * cos β_i) ≤ π * capVolumeLimit = π * (1 - α - σ / (2π))`.
3. Fubini integration over slices perpendicular to the central wedge edge, proving that any finite
   family of open half-spaces in `B₁` pairwise disjoint from each other and from a centered
   tetrahedral wedge `openWedge n₁ n₂ 0 0` has combined `ballFraction ≤ capVolumeLimit`, together
   with the base half-space bounds (`≤ 1 / 2`) for `(1, 1)` and `(0, 2)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.TetrahedronPackingDensity

open MeasureTheory Measure Set Real intervalIntegral

/-! ## Measure-Preserving 2D Rotation on `ℝ × ℝ` -/

abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

def vec2 (x y : ℝ) : E2 :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x, y]

lemma norm_sq_vec2 (p : E2) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- 2D linear isometry equivalence on `EuclideanSpace ℝ (Fin 2)` sending `x` to
`(w.1 * x₀ + w.2 * x₁, -w.2 * x₀ + w.1 * x₁)` for `w.1² + w.2² = 1`. -/
noncomputable def rot2DLIE (w : ℝ × ℝ) (hw : w.1 ^ 2 + w.2 ^ 2 = 1) :
    E2 ≃ₗᵢ[ℝ] E2 :=
  have hw0 : w.1 ^ 2 + w.2 ^ 2 - 1 = 0 := by linarith
  { toFun := fun x => vec2 (w.1 * x 0 + w.2 * x 1) (-w.2 * x 0 + w.1 * x 1)
    map_add' := fun x y => by
      ext i; fin_cases i <;> (dsimp [vec2]; ring)
    map_smul' := fun c x => by
      ext i; fin_cases i <;> (dsimp [vec2]; ring)
    invFun := fun y => vec2 (w.1 * y 0 - w.2 * y 1) (w.2 * y 0 + w.1 * y 1)
    left_inv := fun x => by
      ext i
      fin_cases i
      · change w.1 * (w.1 * x 0 + w.2 * x 1) - w.2 * (-w.2 * x 0 + w.1 * x 1) = x 0
        linear_combination x 0 * hw0
      · change w.2 * (w.1 * x 0 + w.2 * x 1) + w.1 * (-w.2 * x 0 + w.1 * x 1) = x 1
        linear_combination x 1 * hw0
    right_inv := fun y => by
      ext i
      fin_cases i
      · change w.1 * (w.1 * y 0 - w.2 * y 1) + w.2 * (w.2 * y 0 + w.1 * y 1) = y 0
        linear_combination y 0 * hw0
      · change -w.2 * (w.1 * y 0 - w.2 * y 1) + w.1 * (w.2 * y 0 + w.1 * y 1) = y 1
        linear_combination y 1 * hw0
    norm_map' := fun x => by
      change ‖vec2 (w.1 * x 0 + w.2 * x 1) (-w.2 * x 0 + w.1 * x 1)‖ = ‖x‖
      have hsq : ‖vec2 (w.1 * x 0 + w.2 * x 1) (-w.2 * x 0 + w.1 * x 1)‖ ^ 2 = ‖x‖ ^ 2 := by
        rw [norm_sq_vec2, norm_sq_vec2]
        dsimp [vec2]
        linear_combination (x 0 ^ 2 + x 1 ^ 2) * hw0
      nlinarith [norm_nonneg (vec2 (w.1 * x 0 + w.2 * x 1) (-w.2 * x 0 + w.1 * x 1)),
        norm_nonneg x] }

/-- Measure-preserving 2D rotation equivalence on `ℝ × ℝ` sending `p` to
`(p.1 * w.1 + p.2 * w.2, -p.1 * w.2 + p.2 * w.1)`. -/
noncomputable def rot2DEquiv (w : ℝ × ℝ) (hw : w.1 ^ 2 + w.2 ^ 2 = 1) :
    (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
  let toE2 : (ℝ × ℝ) ≃ᵐ E2 :=
    (@MeasurableEquiv.finTwoArrow ℝ _).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  toE2.trans ((rot2DLIE w hw).toHomeomorph.toMeasurableEquiv.trans toE2.symm)

lemma measurePreserving_rot2DEquiv (w : ℝ × ℝ) (hw : w.1 ^ 2 + w.2 ^ 2 = 1) :
    MeasurePreserving (rot2DEquiv w hw) volume volume := by
  have htoE2 : MeasurePreserving
      ((@MeasurableEquiv.finTwoArrow ℝ _).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)))
      volume volume :=
    (volume_preserving_finTwoArrow ℝ).symm.trans
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).symm
  unfold rot2DEquiv
  exact htoE2.trans (((rot2DLIE w hw).measurePreserving).trans htoE2.symm)

lemma rot2DEquiv_apply (w : ℝ × ℝ) (hw : w.1 ^ 2 + w.2 ^ 2 = 1) (p : ℝ × ℝ) :
    rot2DEquiv w hw p = (p.1 * w.1 + p.2 * w.2, -p.1 * w.2 + p.2 * w.1) := by
  simp only [rot2DEquiv, rot2DLIE, vec2]
  ext <;> simp <;> ring

lemma rot2DEquiv_norm_sq (w : ℝ × ℝ) (hw : w.1 ^ 2 + w.2 ^ 2 = 1) (p : ℝ × ℝ) :
    (rot2DEquiv w hw p).1 ^ 2 + (rot2DEquiv w hw p).2 ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [rot2DEquiv_apply]
  linear_combination (p.1 ^ 2 + p.2 ^ 2) * hw

/-! ## Exact 2D Circular-Segment Area Formula -/

/-- Normalized circular-segment area of the unit disk `{p | p.1² + p.2² < 1 ∧ p.1 < u}` as a
function of `u : ℝ` (`0` for `u ≤ -1`, `π` for `u ≥ 1`, and `π / 2 + arcsin u + u √(1 - u²)` on
`(-1, 1)`). -/
noncomputable def circularSegmentUnitFn (u : ℝ) : ℝ :=
  if u ≤ -1 then 0
  else if 1 ≤ u then Real.pi
  else Real.pi / 2 + Real.arcsin u + u * √(1 - u ^ 2)

lemma hasDerivAt_circularSegmentAntideriv {x : ℝ} (hx1 : -1 < x) (hx2 : x < 1) :
    HasDerivAt (fun t : ℝ => t * √(1 - t ^ 2) + Real.arcsin t) (2 * √(1 - x ^ 2)) x := by
  have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
  have hsub : HasDerivAt (fun t : ℝ => 1 - t ^ 2) (-2 * x) x := by
    have h0 : HasDerivAt (fun t : ℝ => (1 : ℝ) - t ^ 2) (0 - (2 : ℝ) * x ^ (2 - 1)) x :=
      (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
    convert h0 using 1; ring
  have hsq_d : HasDerivAt (fun t : ℝ => √(1 - t ^ 2)) ((-2 * x) / (2 * √(1 - x ^ 2))) x :=
    hsub.sqrt h1mx2.ne'
  have hd1 : HasDerivAt (fun t : ℝ => t * √(1 - t ^ 2))
      (1 * √(1 - x ^ 2) + x * ((-2 * x) / (2 * √(1 - x ^ 2)))) x :=
    (hasDerivAt_id x).mul hsq_d
  have hd2 : HasDerivAt Real.arcsin (1 / √(1 - x ^ 2)) x :=
    Real.hasDerivAt_arcsin hx1.ne' hx2.ne
  have hsum : HasDerivAt (fun t : ℝ => t * √(1 - t ^ 2) + Real.arcsin t)
      (1 * √(1 - x ^ 2) + x * ((-2 * x) / (2 * √(1 - x ^ 2))) + 1 / √(1 - x ^ 2)) x :=
    hd1.add hd2
  convert hsum using 1
  have hs_ne : √(1 - x ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1mx2).ne'
  have hsq : √(1 - x ^ 2) ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1mx2.le
  field_simp [hs_ne]
  nlinarith [hsq]

lemma circularSegmentUnitFn_nonneg (u : ℝ) : 0 ≤ circularSegmentUnitFn u := by
  unfold circularSegmentUnitFn
  split_ifs with h1 h2
  · exact le_rfl
  · exact Real.pi_pos.le
  · push Not at h1 h2
    have hcont : ContinuousOn (fun x : ℝ => x * √(1 - x ^ 2) + Real.arcsin x) (Icc (-1) u) := by
      refine ContinuousOn.add (continuousOn_id.mul ?_) Real.continuous_arcsin.continuousOn
      exact (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn
    have hderiv : ∀ x ∈ Ioo (-1 : ℝ) u,
        HasDerivAt (fun x : ℝ => x * √(1 - x ^ 2) + Real.arcsin x) (2 * √(1 - x ^ 2)) x :=
      fun x hx => hasDerivAt_circularSegmentAntideriv hx.1 (lt_trans hx.2 h2)
    have hint : IntervalIntegrable (fun x : ℝ => 2 * √(1 - x ^ 2)) volume (-1) u :=
      (continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_pow 2)))).intervalIntegrable (-1) u
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h1.le hcont hderiv hint
    have hnn_int : 0 ≤ ∫ x in (-1 : ℝ)..u, 2 * √(1 - x ^ 2) :=
      intervalIntegral.integral_nonneg h1.le fun _ _ => by positivity
    rw [hftc] at hnn_int
    have hrad0 : √(1 - (-1 : ℝ) ^ 2) = 0 := by norm_num
    rw [hrad0, mul_zero, zero_add, Real.arcsin_neg, Real.arcsin_one] at hnn_int
    linarith

/-- Exact 2D Lebesgue area of any open circular segment
`{p : ℝ × ℝ | p.1² + p.2² < R² ∧ p.1 * w.1 + p.2 * w.2 < c}` for `R > 0` and unit `w`. -/
theorem volume_circularSegment2D_lt_eq {R : ℝ} (hR : 0 < R)
    (w : ℝ × ℝ) (hw : w.1 ^ 2 + w.2 ^ 2 = 1) (c : ℝ) :
    volume {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧ p.1 * w.1 + p.2 * w.2 < c} =
      ENNReal.ofReal (R ^ 2 * circularSegmentUnitFn (c / R)) := by
  let rot := rot2DEquiv w hw
  have hmp := measurePreserving_rot2DEquiv w hw
  set u := c / R
  by_cases hu_le : u ≤ -1
  · have hc_le : c ≤ -R := by
      have := mul_le_mul_of_nonneg_right hu_le hR.le
      rwa [div_mul_cancel₀ _ hR.ne', neg_one_mul] at this
    have hemp : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧ p.1 * w.1 + p.2 * w.2 < c} = ∅ := by
      ext p
      simp only [mem_empty_iff_false, iff_false]
      rintro ⟨hp1, hp2⟩
      change p.1 ^ 2 + p.2 ^ 2 < R ^ 2 at hp1
      change p.1 * w.1 + p.2 * w.2 < c at hp2
      have hrot := rot2DEquiv_norm_sq w hw p
      rw [rot2DEquiv_apply] at hrot
      have hsq : (p.1 * w.1 + p.2 * w.2) ^ 2 < R ^ 2 := by
        nlinarith [sq_nonneg (-p.1 * w.2 + p.2 * w.1)]
      have hgt : -R < p.1 * w.1 + p.2 * w.2 := by nlinarith
      linarith
    rw [hemp, measure_empty]
    unfold circularSegmentUnitFn
    simp [hu_le]
  · by_cases hu_ge : 1 ≤ u
    · have hc_ge : R ≤ c := by
        have := mul_le_mul_of_nonneg_right hu_ge hR.le
        rwa [div_mul_cancel₀ _ hR.ne', one_mul] at this
      have heq_disk : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧ p.1 * w.1 + p.2 * w.2 < c} =
          {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2} := by
        ext p
        refine ⟨fun h => h.1, fun hp1 => ⟨hp1, ?_⟩⟩
        change p.1 ^ 2 + p.2 ^ 2 < R ^ 2 at hp1
        have hrot := rot2DEquiv_norm_sq w hw p
        rw [rot2DEquiv_apply] at hrot
        have hsq : (p.1 * w.1 + p.2 * w.2) ^ 2 < R ^ 2 := by
          nlinarith [sq_nonneg (-p.1 * w.2 + p.2 * w.1)]
        have hlt : p.1 * w.1 + p.2 * w.2 < R := by nlinarith
        linarith
      rw [heq_disk, volume_disk2D_eq hR.le]
      unfold circularSegmentUnitFn
      simp only [hu_le, ↓reduceIte, hu_ge]
      congr 1; ring
    · have hu1 : -1 < u := lt_of_not_ge hu_le
      have hu2 : u < 1 := lt_of_not_ge hu_ge
      have hc1 : -R < c := by
        have := mul_lt_mul_of_pos_right hu1 hR
        rwa [div_mul_cancel₀ _ hR.ne', neg_one_mul] at this
      have hc2 : c < R := by
        have := mul_lt_mul_of_pos_right hu2 hR
        rwa [div_mul_cancel₀ _ hR.ne', one_mul] at this
      let Q : Set (ℝ × ℝ) :=
        {q | q.1 ∈ Ioo (-R) c ∧ q.2 ∈ Ioo (-√(R ^ 2 - q.1 ^ 2)) √(R ^ 2 - q.1 ^ 2)}
      have hQm : MeasurableSet Q := by
        have h1 : MeasurableSet {q : ℝ × ℝ | -R < q.1 ∧ q.1 < c} :=
          ((isOpen_lt continuous_const continuous_fst).inter
            (isOpen_lt continuous_fst continuous_const)).measurableSet
        have hrad_c : Continuous (fun q : ℝ × ℝ => √(R ^ 2 - q.1 ^ 2)) :=
          Real.continuous_sqrt.comp (continuous_const.sub (continuous_fst.pow 2))
        have h2 : MeasurableSet {q : ℝ × ℝ | -√(R ^ 2 - q.1 ^ 2) < q.2 ∧ q.2 < √(R ^ 2 - q.1 ^ 2)} :=
          ((isOpen_lt hrad_c.neg continuous_snd).inter
            (isOpen_lt continuous_snd hrad_c)).measurableSet
        exact h1.inter h2
      have hpre : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧ p.1 * w.1 + p.2 * w.2 < c} =
          rot ⁻¹' Q := by
        ext p
        have hnorm := rot2DEquiv_norm_sq w hw p
        have hf1 : (rot p).1 = p.1 * w.1 + p.2 * w.2 := by dsimp [rot]; rw [rot2DEquiv_apply]
        change (p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧ p.1 * w.1 + p.2 * w.2 < c) ↔
          ((-R < (rot p).1 ∧ (rot p).1 < c) ∧
            (-√(R ^ 2 - (rot p).1 ^ 2) < (rot p).2 ∧ (rot p).2 < √(R ^ 2 - (rot p).1 ^ 2)))
        rw [← hnorm, ← hf1]
        constructor
        · rintro ⟨hsq, hxc⟩
          have hx_sq : (rot p).1 ^ 2 < R ^ 2 := by nlinarith [sq_nonneg (rot p).2]
          have hx_gt : -R < (rot p).1 := by nlinarith
          have hy_sq : (rot p).2 ^ 2 < √(R ^ 2 - (rot p).1 ^ 2) ^ 2 := by
            rw [Real.sq_sqrt (by linarith)]; linarith
          have hy_abs : |(rot p).2| < √(R ^ 2 - (rot p).1 ^ 2) := by
            rw [← Real.sqrt_sq_eq_abs]
            exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rwa [Real.sq_sqrt (by linarith)] at hy_sq)
          rw [abs_lt] at hy_abs
          exact ⟨⟨hx_gt, hxc⟩, hy_abs⟩
        · rintro ⟨⟨hx_gt, hxc⟩, hy1, hy2⟩
          have hR2 : 0 ≤ R ^ 2 - (rot p).1 ^ 2 := by
            have : (rot p).1 < R := lt_trans hxc hc2
            nlinarith
          have hy_abs : |(rot p).2| < √(R ^ 2 - (rot p).1 ^ 2) := abs_lt.mpr ⟨hy1, hy2⟩
          have hy_sq : (rot p).2 ^ 2 < R ^ 2 - (rot p).1 ^ 2 := by
            have := pow_lt_pow_left₀ hy_abs (abs_nonneg _) two_ne_zero
            rwa [sq_abs, Real.sq_sqrt hR2] at this
          exact ⟨by linarith, hxc⟩
      rw [hpre, hmp.measure_preimage hQm.nullMeasurableSet, Measure.volume_eq_prod,
        Measure.prod_apply hQm]
      have hfib : (fun x : ℝ => volume (Prod.mk x ⁻¹' Q)) =
          (Ioo (-R) c).indicator (fun x => ENNReal.ofReal (2 * √(R ^ 2 - x ^ 2))) := by
        ext x
        by_cases hx : x ∈ Ioo (-R) c
        · rw [indicator_of_mem hx]
          have hset : Prod.mk x ⁻¹' Q = Ioo (-√(R ^ 2 - x ^ 2)) √(R ^ 2 - x ^ 2) := by
            ext y; exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
          rw [hset, Real.volume_Ioo]
          congr 1; ring
        · rw [indicator_of_notMem hx]
          have hset : Prod.mk x ⁻¹' Q = ∅ := by
            ext y; exact ⟨fun h => (hx h.1).elim, False.elim⟩
          rw [hset, measure_empty]
      have hcont_g : Continuous (fun x : ℝ => 2 * √(R ^ 2 - x ^ 2)) :=
        continuous_const.mul (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2)))
      rw [hfib, lintegral_indicator measurableSet_Ioo,
        lintegral_Ioo_ofReal_eq_intervalIntegral (f := fun x => 2 * √(R ^ 2 - x ^ 2))
          hc1.le hcont_g.continuousOn (fun _ _ => by positivity)]
      let G : ℝ → ℝ := fun x =>
        R ^ 2 * ((x / R) * √(1 - (x / R) ^ 2) + Real.arcsin (x / R))
      have hG_cont : ContinuousOn G (Icc (-R) c) := by
        refine continuousOn_const.mul (ContinuousOn.add ?_ ?_)
        · exact (continuousOn_id.div_const R).mul
            ((Real.continuous_sqrt.comp
              (continuous_const.sub ((continuous_id.div_const R).pow 2))).continuousOn)
        · exact (Real.continuous_arcsin.comp (continuous_id.div_const R)).continuousOn
      have hG_deriv : ∀ x ∈ Ioo (-R) c, HasDerivAt G (2 * √(R ^ 2 - x ^ 2)) x := by
        intro x hx
        have hxr1 : -1 < x / R := by rw [lt_div_iff₀ hR]; linarith [hx.1]
        have hxr2 : x / R < 1 := by rw [div_lt_iff₀ hR]; linarith [hx.2]
        have hd_inner := (hasDerivAt_circularSegmentAntideriv hxr1 hxr2).comp x
          ((hasDerivAt_id x).div_const R)
        have hd : HasDerivAt G (R ^ 2 * (2 * √(1 - (x / R) ^ 2) * (1 / R))) x :=
          hd_inner.const_mul (R ^ 2)
        have hrad_eq : √(R ^ 2 - x ^ 2) = R * √(1 - (x / R) ^ 2) := by
          have h1 : R ^ 2 - x ^ 2 = R ^ 2 * (1 - (x / R) ^ 2) := by
            field_simp [hR.ne']
          rw [h1, Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
        have hval : R ^ 2 * (2 * √(1 - (x / R) ^ 2) * (1 / R)) = 2 * √(R ^ 2 - x ^ 2) := by
          rw [hrad_eq]; field_simp [hR.ne']
        rwa [hval] at hd
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hc1.le hG_cont hG_deriv
        (hcont_g.intervalIntegrable (-R) c)
      rw [hftc]
      unfold circularSegmentUnitFn
      simp only [hu_le, hu_ge, ↓reduceIte]
      dsimp only [G, u]
      have hmR : -R / R = (-1 : ℝ) := by field_simp [hR.ne']
      rw [hmR]
      have hasin_m1 : Real.arcsin (-1) = -(Real.pi / 2) := by
        rw [Real.arcsin_neg, Real.arcsin_one]
      have hrad_m1 : √(1 - (-1 : ℝ) ^ 2) = 0 := by norm_num
      rw [hasin_m1, hrad_m1]
      congr 1; ring

/-- Circular-segment area in `D_R` (`R > 0`) for `{p | p.1² + p.2² < R² ∧ d < p.1 * w.1 + p.2 * w.2}`
with `0 ≤ d < R`, expressed in terms of `β = arccos (d / R) ∈ (0, π / 2]`. -/
lemma volume_circularSegment2D_gt_arccos {R : ℝ} (hR : 0 < R)
    (w : ℝ × ℝ) (hw : w.1 ^ 2 + w.2 ^ 2 = 1) {d : ℝ} (hd0 : 0 ≤ d) (hdR : d < R) :
    let β := Real.arccos (d / R)
    volume {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧ d < p.1 * w.1 + p.2 * w.2} =
      ENNReal.ofReal (R ^ 2 * (β - Real.sin β * Real.cos β)) := by
  intro β
  have hmw : (-w.1) ^ 2 + (-w.2) ^ 2 = 1 := by linarith
  have hset : {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧ d < p.1 * w.1 + p.2 * w.2} =
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧ p.1 * (-w.1) + p.2 * (-w.2) < -d} := by
    ext p
    exact and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩
  rw [hset, volume_circularSegment2D_lt_eq hR (-w.1, -w.2) hmw (-d)]
  congr 1
  have hu0 : 0 ≤ d / R := div_nonneg hd0 hR.le
  have hu1 : d / R < 1 := (div_lt_one hR).mpr hdR
  have hmu_gt : ¬ (-d / R ≤ -1) := by rw [neg_div]; linarith
  have hmu_lt : ¬ (1 ≤ -d / R) := by rw [neg_div]; linarith
  unfold circularSegmentUnitFn
  simp only [hmu_gt, hmu_lt, ↓reduceIte]
  have hnd : -d / R = -(d / R) := neg_div R d
  rw [hnd, Real.arcsin_neg, neg_sq]
  have hβ_eq : Real.pi / 2 + -Real.arcsin (d / R) = β := by
    dsimp [β]; rw [Real.arccos_eq_pi_div_two_sub_arcsin]; ring
  have hsin_β : Real.sin β = √(1 - (d / R) ^ 2) := Real.sin_arccos (d / R)
  have hcos_β : Real.cos β = d / R := Real.cos_arccos (by linarith) hu1.le
  rw [hsin_β, hcos_β, ← hβ_eq]
  ring

/-! ## Convex Extreme-Point Inequality for `β ↦ β - sin β * cos β` -/

private noncomputable def capAngleFn (t : ℝ) : ℝ :=
  t - Real.sin t * Real.cos t

private lemma hasDerivAt_capAngleFn (t : ℝ) :
    HasDerivAt capAngleFn (2 * Real.sin t ^ 2) t := by
  have hd : HasDerivAt capAngleFn
      (1 - (Real.cos t * Real.cos t + Real.sin t * (-Real.sin t))) t :=
    (hasDerivAt_id t).sub ((Real.hasDerivAt_sin t).mul (Real.hasDerivAt_cos t))
  have hval : 1 - (Real.cos t * Real.cos t + Real.sin t * (-Real.sin t)) =
      2 * Real.sin t ^ 2 := by
    nlinarith [Real.cos_sq_add_sin_sq t]
  rwa [hval] at hd

private lemma monotoneOn_capAngleFn : MonotoneOn capAngleFn (Icc 0 (Real.pi / 2)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.pi / 2)) ?_ ?_ ?_
  · exact fun t _ => (hasDerivAt_capAngleFn t).continuousAt.continuousWithinAt
  · exact fun t _ => (hasDerivAt_capAngleFn t).differentiableAt.differentiableWithinAt
  · intro t _
    rw [(hasDerivAt_capAngleFn t).deriv]
    positivity

private lemma sin_sq_le_sin_sq_of_mem_Icc {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.pi / 2) :
    Real.sin a ^ 2 ≤ Real.sin b ^ 2 := by
  have hsa : 0 ≤ Real.sin a := Real.sin_nonneg_of_nonneg_of_le_pi ha (by linarith [Real.pi_pos])
  have hle : Real.sin a ≤ Real.sin b :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hb hab
  exact pow_le_pow_left₀ hsa hle 2

/-- Sub-`(π / 2)` superadditivity: for `0 ≤ x, y` with `x + y ≤ π / 2`,
`capAngleFn x + capAngleFn y ≤ capAngleFn (x + y)`. -/
private lemma capAngleFn_superadd {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x + y ≤ Real.pi / 2) :
    capAngleFn x + capAngleFn y ≤ capAngleFn (x + y) := by
  let φ : ℝ → ℝ := fun t => capAngleFn (t + y) - capAngleFn t - capAngleFn y
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (2 * Real.sin (t + y) ^ 2 - 2 * Real.sin t ^ 2) t := by
    intro t
    have h1 := (hasDerivAt_capAngleFn (t + y)).comp t ((hasDerivAt_id t).add_const y)
    have h2 : HasDerivAt φ (2 * Real.sin (t + y) ^ 2 * 1 - 2 * Real.sin t ^ 2) t :=
      (h1.sub (hasDerivAt_capAngleFn t)).sub_const (capAngleFn y)
    rwa [mul_one] at h2
  have hmono : MonotoneOn φ (Icc 0 x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x) ?_ ?_ ?_
    · exact fun t _ => (hφ_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hφ_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      have htx : t ∈ Icc 0 x := interior_subset ht
      rw [(hφ_deriv t).deriv]
      have hsq := sin_sq_le_sin_sq_of_mem_Icc (a := t) (b := t + y)
        htx.1 (by linarith) (by linarith [htx.2])
      linarith
  have h0x := hmono (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  have hφ0 : φ 0 = 0 := by
    dsimp [φ, capAngleFn]; simp
  linarith

/-- Boundary push inequality: for `x ≤ π / 2`, `0 ≤ y ≤ π / 2`, and `π / 2 ≤ x + y`,
`capAngleFn x + capAngleFn y ≤ capAngleFn (π / 2) + capAngleFn (x + y - π / 2)`. -/
private lemma capAngleFn_push_pi_div_two {x y : ℝ}
    (hx : x ≤ Real.pi / 2) (_hy0 : 0 ≤ y) (hy : y ≤ Real.pi / 2) (hxy : Real.pi / 2 ≤ x + y) :
    capAngleFn x + capAngleFn y ≤
      capAngleFn (Real.pi / 2) + capAngleFn (x + y - Real.pi / 2) := by
  let ψ : ℝ → ℝ := fun t =>
    capAngleFn (Real.pi / 2) + capAngleFn (t + y - Real.pi / 2) - capAngleFn t - capAngleFn y
  have hψ_deriv : ∀ t : ℝ,
      HasDerivAt ψ (2 * Real.sin (t + y - Real.pi / 2) ^ 2 - 2 * Real.sin t ^ 2) t := by
    intro t
    have hd1 := (hasDerivAt_capAngleFn (t + y - Real.pi / 2)).comp t
      (((hasDerivAt_id t).add_const y).sub_const (Real.pi / 2))
    have hd2 : HasDerivAt ψ
        (0 + 2 * Real.sin (t + y - Real.pi / 2) ^ 2 * 1 - 2 * Real.sin t ^ 2) t :=
      (((hasDerivAt_const t (capAngleFn (Real.pi / 2))).add hd1).sub
        (hasDerivAt_capAngleFn t)).sub_const (capAngleFn y)
    rwa [zero_add, mul_one] at hd2
  have hanti : AntitoneOn ψ (Icc x (Real.pi / 2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x (Real.pi / 2)) ?_ ?_ ?_
    · exact fun t _ => (hψ_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hψ_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      have htx : t ∈ Icc x (Real.pi / 2) := interior_subset ht
      rw [(hψ_deriv t).deriv]
      have hsq := sin_sq_le_sin_sq_of_mem_Icc (a := t + y - Real.pi / 2) (b := t)
        (by linarith [htx.1]) (by linarith) htx.2
      linarith
  have hx_pi := hanti (left_mem_Icc.mpr hx) (right_mem_Icc.mpr hx) hx
  have hψ_end : ψ (Real.pi / 2) = 0 := by
    dsimp [ψ]; ring_nf
  linarith

private lemma sum_capAngleFn_push {ι : Type*} (s : Finset ι) (β : ι → ℝ)
    (hβ : ∀ i ∈ s, 0 ≤ β i ∧ β i ≤ Real.pi / 2)
    (hsum : (∑ i ∈ s, β i) ≤ Real.pi) :
    if (∑ i ∈ s, β i) ≤ Real.pi / 2 then
      (∑ i ∈ s, capAngleFn (β i)) ≤ capAngleFn (∑ i ∈ s, β i)
    else
      (∑ i ∈ s, capAngleFn (β i)) ≤
        capAngleFn (Real.pi / 2) + capAngleFn ((∑ i ∈ s, β i) - Real.pi / 2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
    simp [h0, capAngleFn]
  | @insert a s ha ih =>
    have hβ_a : 0 ≤ β a ∧ β a ≤ Real.pi / 2 := hβ a (Finset.mem_insert_self a s)
    have hβ_s : ∀ i ∈ s, 0 ≤ β i ∧ β i ≤ Real.pi / 2 :=
      fun i hi => hβ i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha] at hsum ⊢
    rw [Finset.sum_insert ha]
    set S := ∑ i ∈ s, β i
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun i hi => (hβ_s i hi).1
    have hS_le : S ≤ Real.pi := by linarith [hβ_a.1]
    have hih := ih hβ_s hS_le
    by_cases hS_half : S ≤ Real.pi / 2
    · simp only [hS_half, ↓reduceIte] at hih
      by_cases htot : β a + S ≤ Real.pi / 2
      · simp only [htot, ↓reduceIte]
        linarith [capAngleFn_superadd hβ_a.1 hS_nn htot]
      · simp only [htot, ↓reduceIte]
        have hgt : Real.pi / 2 ≤ β a + S := le_of_not_ge htot
        linarith [capAngleFn_push_pi_div_two hβ_a.2 hS_nn hS_half hgt]
    · simp only [hS_half, ↓reduceIte] at hih
      have htot : ¬ (β a + S ≤ Real.pi / 2) := by linarith [hβ_a.1]
      simp only [htot, ↓reduceIte]
      have hsub_nn : 0 ≤ S - Real.pi / 2 := by linarith
      have hsub_tot : β a + (S - Real.pi / 2) ≤ Real.pi / 2 := by linarith
      have hsup := capAngleFn_superadd hβ_a.1 hsub_nn hsub_tot
      have heq : β a + (S - Real.pi / 2) = β a + S - Real.pi / 2 := by ring
      rw [heq] at hsup
      linarith

/-- Whenever `0 ≤ β_i ≤ π / 2` and `∑ β_i ≤ π - dihedralTheta / 2`,
`∑ (β_i - sin β_i * cos β_i) ≤ π * capVolumeLimit`. -/
theorem sum_cap_convex_bound {ι : Type*} (s : Finset ι) (β : ι → ℝ)
    (hβ : ∀ i ∈ s, 0 ≤ β i ∧ β i ≤ Real.pi / 2)
    (hsum : (∑ i ∈ s, β i) ≤ Real.pi - dihedralTheta / 2) :
    (∑ i ∈ s, (β i - Real.sin (β i) * Real.cos (β i))) ≤ Real.pi * capVolumeLimit := by
  have hθ_pos : 0 < dihedralTheta := by have := dihedralTheta_ge_rat; linarith
  have hθ_lt_pi : dihedralTheta < Real.pi := by
    have := dihedralTheta_le_rat; have := pi_gt_rat; linarith
  have hS_nn : 0 ≤ ∑ i ∈ s, β i := Finset.sum_nonneg fun i hi => (hβ i hi).1
  have hS_pi : (∑ i ∈ s, β i) ≤ Real.pi := by linarith
  have hpush := sum_capAngleFn_push s β hβ hS_pi
  have h_target_val : capAngleFn (Real.pi / 2) + capAngleFn (Real.pi / 2 - dihedralTheta / 2) =
      Real.pi * capVolumeLimit := by
    unfold capAngleFn capVolumeLimit dihedralAlpha
    rw [Real.cos_pi_div_two, mul_zero, sub_zero,
      Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    have h2sin_cos : 2 * (Real.cos (dihedralTheta / 2) * Real.sin (dihedralTheta / 2)) =
        Real.sin dihedralTheta := by
      have h2 : dihedralTheta = 2 * (dihedralTheta / 2) := by ring
      conv_rhs => rw [h2, Real.sin_two_mul]
      ring
    have hsin_θ : Real.sin dihedralTheta = dihedralSigma := by
      unfold dihedralTheta dihedralSigma
      rw [Real.sin_arccos]
      have : (1 : ℝ) - (1 / 3) ^ 2 = 8 / 9 := by norm_num
      rw [this, Real.sqrt_div (by norm_num), show √(9 : ℝ) = 3 by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]; norm_num]
    have hprod : Real.cos (dihedralTheta / 2) * Real.sin (dihedralTheta / 2) =
        dihedralSigma / 2 := by linarith
    rw [hprod]
    field_simp [Real.pi_pos.ne']
    ring
  change (∑ i ∈ s, capAngleFn (β i)) ≤ Real.pi * capVolumeLimit
  rw [← h_target_val]
  by_cases hhalf : (∑ i ∈ s, β i) ≤ Real.pi / 2
  · simp only [hhalf, ↓reduceIte] at hpush
    have h1 : capAngleFn (∑ i ∈ s, β i) ≤ capAngleFn (Real.pi / 2) :=
      monotoneOn_capAngleFn ⟨hS_nn, hhalf⟩ ⟨by positivity, le_rfl⟩ hhalf
    have h2 : 0 ≤ capAngleFn (Real.pi / 2 - dihedralTheta / 2) := by
      have h0 : capAngleFn 0 = 0 := by simp [capAngleFn]
      rw [← h0]
      exact monotoneOn_capAngleFn ⟨le_rfl, by positivity⟩
        ⟨by linarith, by linarith⟩ (by linarith)
    linarith
  · simp only [hhalf, ↓reduceIte] at hpush
    have hmono : capAngleFn ((∑ i ∈ s, β i) - Real.pi / 2) ≤
        capAngleFn (Real.pi / 2 - dihedralTheta / 2) :=
      monotoneOn_capAngleFn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
    linarith

/-! ## Origin Exclusion and Base Half-Space Bounds -/

/-- Any open set `U` disjoint from a centered tetrahedral wedge `openWedge n₁ n₂ 0 0` inside `B₁`
cannot contain the origin `0`. -/
lemma notMem_origin_of_disjoint_centralWedge {n₁ n₂ : E3} (h : IsTetrahedralPair n₁ n₂)
    {U : Set E3} (hUo : IsOpen U)
    (hdisj : Disjoint (U ∩ Metric.ball (0 : E3) 1) (openWedge n₁ n₂ 0 0 ∩ Metric.ball (0 : E3) 1)) :
    (0 : E3) ∉ U := by
  intro h0
  obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.isOpen_iff.mp hUo 0 h0
  let u₀ := wedgeBisectorU0 n₁ n₂
  have hu0 : ‖u₀‖ = 1 := norm_wedgeBisectorU0 h
  have h01 : @inner ℝ E3 _ u₀ (wedgeBisectorU1 n₁ n₂) = 0 := inner_wedgeBisector h
  let t : ℝ := min (ε / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos hε_pos) (by norm_num)
  have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have ht_ltε : t < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
  have htu_U : t • u₀ ∈ U := by
    apply hball_sub
    rw [Metric.mem_ball, dist_zero_right, norm_smul, hu0, mul_one, Real.norm_of_nonneg ht_pos.le]
    exact ht_ltε
  have htu_B : t • u₀ ∈ Metric.ball (0 : E3) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, hu0, mul_one, Real.norm_of_nonneg ht_pos.le]
    exact ht_lt1
  have htu_W : t • u₀ ∈ openWedge n₁ n₂ 0 0 := by
    have hin0 : @inner ℝ E3 _ u₀ (t • u₀) = t := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hu0, one_pow, mul_one]
    have hin1 : @inner ℝ E3 _ (wedgeBisectorU1 n₁ n₂) (t • u₀) = 0 := by
      rw [inner_smul_right, real_inner_comm, h01, mul_zero]
    constructor
    · rw [inner_wedge_n1 n₁ n₂ (t • u₀), hin0, hin1, mul_zero, sub_zero]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) ht_pos
    · rw [inner_wedge_n2 n₁ n₂ (t • u₀), hin0, hin1, mul_zero, add_zero]
      exact mul_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) ht_pos
  exact Set.disjoint_left.mp hdisj ⟨htu_U, htu_B⟩ ⟨htu_W, htu_B⟩

lemma ballFraction_openHalfSpace_le_half_of_disjoint_centralWedge
    {n₁ n₂ : E3} (h : IsTetrahedralPair n₁ n₂)
    {m : E3} (hm : ‖m‖ = 1) {a : ℝ}
    (hdisj : Disjoint (openHalfSpace m a ∩ Metric.ball (0 : E3) 1)
      (openWedge n₁ n₂ 0 0 ∩ Metric.ball (0 : E3) 1)) :
    ballFraction (openHalfSpace m a) ≤ 1 / 2 := by
  have h0 := notMem_origin_of_disjoint_centralWedge h (isOpen_openHalfSpace m a) hdisj
  have ha_le : a ≤ 0 := by
    by_contra hgt
    have ha_pos : 0 < a := lt_of_not_ge hgt
    exact h0 (by simp [openHalfSpace, ha_pos])
  calc ballFraction (openHalfSpace m a)
      ≤ ballFraction (openHalfSpace m 0) :=
        ballFraction_mono fun _ hx => lt_of_lt_of_le hx ha_le
    _ = 1 / 2 := ballFraction_openHalfSpace_zero m hm

lemma ballFraction_openWedge_le_half_of_disjoint_centralWedge
    {n₁ n₂ : E3} (h : IsTetrahedralPair n₁ n₂)
    {m₁ m₂ : E3} (hm : IsTetrahedralPair m₁ m₂) {a₁ a₂ : ℝ}
    (hdisj : Disjoint (openWedge m₁ m₂ a₁ a₂ ∩ Metric.ball (0 : E3) 1)
      (openWedge n₁ n₂ 0 0 ∩ Metric.ball (0 : E3) 1)) :
    ballFraction (openWedge m₁ m₂ a₁ a₂) ≤ 1 / 2 := by
  have h0 := notMem_origin_of_disjoint_centralWedge h (isOpen_openWedge m₁ m₂ a₁ a₂) hdisj
  have ha_or : a₁ ≤ 0 ∨ a₂ ≤ 0 := by
    by_contra hboth
    push Not at hboth
    exact h0 (by simp [openWedge, hboth.1, hboth.2])
  rcases ha_or with ha1 | ha2
  · calc ballFraction (openWedge m₁ m₂ a₁ a₂)
        ≤ ballFraction (openHalfSpace m₁ 0) :=
          ballFraction_mono fun _ hx => lt_of_lt_of_le hx.1 ha1
      _ = 1 / 2 := ballFraction_openHalfSpace_zero m₁ hm.1
  · calc ballFraction (openWedge m₁ m₂ a₁ a₂)
        ≤ ballFraction (openHalfSpace m₂ 0) :=
          ballFraction_mono fun _ hx => lt_of_lt_of_le hx.2 ha2
      _ = 1 / 2 := ballFraction_openHalfSpace_zero m₂ hm.2.1

/-! ## 2D Disk Cap-Sum Slice Inequality and 3D Cap-Volume Limit -/

private lemma slice2D_caps_volume_le {ι : Type*} (s : Finset ι) {R : ℝ} (hR : 0 < R)
    (γ0 γ1 b : ι → ℝ)
    (hdisjW : ∀ i ∈ s, Disjoint
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧ p.1 * γ0 i + p.2 * γ1 i < b i}
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧ √2 * |p.2| < p.1})
    (hpd : (s : Set ι).PairwiseDisjoint (fun i =>
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧ p.1 * γ0 i + p.2 * γ1 i < b i})) :
    (∑ i ∈ s, volume {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧ p.1 * γ0 i + p.2 * γ1 i < b i}) ≤
      ENNReal.ofReal (Real.pi * capVolumeLimit * R ^ 2) := by
  classical
  let K : ι → Set (ℝ × ℝ) := fun i =>
    {p | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧ p.1 * γ0 i + p.2 * γ1 i < b i}
  let W_R : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧ √2 * |p.2| < p.1}
  have hb_nonpos : ∀ i ∈ s, b i ≤ 0 := by
    intro i hi
    by_contra hgt
    have hb_pos : 0 < b i := lt_of_not_ge hgt
    have hK_open : IsOpen {p : ℝ × ℝ | p.1 * γ0 i + p.2 * γ1 i < b i} :=
      isOpen_lt ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const))
        continuous_const
    obtain ⟨ε, hε_pos, hsub⟩ := Metric.isOpen_iff.mp hK_open (0, 0) (by simp [hb_pos])
    let t : ℝ := min (ε / 2) (R / 2)
    have ht_pos : 0 < t := lt_min (half_pos hε_pos) (half_pos hR)
    have ht_ltR : t < R := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hR)
    have ht_ltε : t < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε_pos)
    have hp_disk : (t, (0 : ℝ)) ∈ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2} := by
      change t ^ 2 + (0 : ℝ) ^ 2 < R ^ 2
      nlinarith
    have hp_half : (t, (0 : ℝ)) ∈ {p : ℝ × ℝ | p.1 * γ0 i + p.2 * γ1 i < b i} := by
      apply hsub
      rw [Metric.mem_ball, Prod.dist_eq]
      simp [abs_of_pos ht_pos, ht_ltε, hε_pos]
    have hp_W : (t, (0 : ℝ)) ∈ W_R := by
      refine ⟨hp_disk, ?_⟩
      change √2 * |(0 : ℝ)| < t
      simp [ht_pos]
    exact Set.disjoint_left.mp (hdisjW i hi) ⟨hp_disk, hp_half⟩ hp_W
  let ρ : ι → ℝ := fun i => √(γ0 i ^ 2 + γ1 i ^ 2)
  let d : ι → ℝ := fun i => -b i / ρ i
  let active : Finset ι := s.filter (fun i => 0 < ρ i ∧ d i < R)
  have h_inactive_zero : ∀ i ∈ s, i ∉ active → volume (K i) = 0 := by
    intro i hi hna
    rw [Finset.mem_filter] at hna
    have hbi := hb_nonpos i hi
    by_cases hρ : 0 < ρ i
    · have hd_ge : R ≤ d i := le_of_not_gt fun hlt => hna ⟨hi, hρ, hlt⟩
      have hmb_ge : R * ρ i ≤ -b i := by
        have := mul_le_mul_of_nonneg_right hd_ge hρ.le
        rwa [div_mul_cancel₀ _ hρ.ne'] at this
      have hemp : K i = ∅ := by
        ext p
        simp only [K, mem_empty_iff_false, iff_false]
        rintro ⟨hp1, hp2⟩
        have hcs : (-p.1 * γ0 i - p.2 * γ1 i) ^ 2 ≤ (p.1 ^ 2 + p.2 ^ 2) * ρ i ^ 2 := by
          dsimp [ρ]; rw [Real.sq_sqrt (by positivity)]
          nlinarith [sq_nonneg (p.1 * γ1 i - p.2 * γ0 i)]
        have hlt_sq : (-p.1 * γ0 i - p.2 * γ1 i) ^ 2 < (R * ρ i) ^ 2 := by
          have : (p.1 ^ 2 + p.2 ^ 2) * ρ i ^ 2 < R ^ 2 * ρ i ^ 2 :=
            mul_lt_mul_of_pos_right hp1 (sq_pos_of_pos hρ)
          linarith
        have hlt : -p.1 * γ0 i - p.2 * γ1 i < R * ρ i := by
          nlinarith [mul_pos hR hρ]
        linarith
      rw [hemp, measure_empty]
    · have hρ0 : γ0 i ^ 2 + γ1 i ^ 2 = 0 := by
        by_contra hne
        exact hρ (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hne)))
      have hg0 : γ0 i = 0 := by nlinarith [sq_nonneg (γ0 i), sq_nonneg (γ1 i)]
      have hg1 : γ1 i = 0 := by nlinarith [sq_nonneg (γ0 i), sq_nonneg (γ1 i)]
      have hemp : K i = ∅ := by
        ext p
        simp only [K, hg0, hg1, mul_zero, add_zero, mem_empty_iff_false, iff_false]
        rintro ⟨_, hp2⟩
        linarith
      rw [hemp, measure_empty]
  have hsum_reduce : (∑ i ∈ s, volume (K i)) = ∑ i ∈ active, volume (K i) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ s) fun i hi hna => h_inactive_zero i hi hna
  rw [hsum_reduce]
  let w : ι → ℝ × ℝ := fun i => (-γ0 i / ρ i, -γ1 i / ρ i)
  let β : ι → ℝ := fun i => Real.arccos (d i / R)
  have hw_unit : ∀ i ∈ active, (w i).1 ^ 2 + (w i).2 ^ 2 = 1 := by
    intro i hi
    have hρ : 0 < ρ i := (Finset.mem_filter.mp hi).2.1
    dsimp [w]
    have hρ2 : ρ i ^ 2 = γ0 i ^ 2 + γ1 i ^ 2 := Real.sq_sqrt (by positivity)
    field_simp [hρ.ne']
    linarith
  have hd_bounds : ∀ i ∈ active, 0 ≤ d i ∧ d i < R := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨his, hρ, hdR⟩
    exact ⟨div_nonneg (neg_nonneg.mpr (hb_nonpos i his)) hρ.le, hdR⟩
  have hβ_bounds : ∀ i ∈ active, 0 ≤ β i ∧ β i ≤ Real.pi / 2 := by
    intro i hi
    rcases hd_bounds i hi with ⟨hd0, _⟩
    dsimp [β]
    refine ⟨Real.arccos_nonneg _, ?_⟩
    rw [← Real.arccos_zero]
    exact Real.arccos_le_arccos (div_nonneg hd0 hR.le)
  have hK_eq : ∀ i ∈ active,
      K i = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧ d i < p.1 * (w i).1 + p.2 * (w i).2} := by
    intro i hi
    have hρ : 0 < ρ i := (Finset.mem_filter.mp hi).2.1
    ext p
    refine and_congr_right fun _ => ?_
    dsimp [d, w]
    have hrhs : p.1 * (-γ0 i / ρ i) + p.2 * (-γ1 i / ρ i) = (-p.1 * γ0 i - p.2 * γ1 i) / ρ i := by
      ring
    rw [hrhs, div_lt_div_iff_of_pos_right hρ]
    exact ⟨fun h => by linarith, fun h => by linarith⟩
  have hvol_K : ∀ i ∈ active,
      volume (K i) = ENNReal.ofReal (R ^ 2 * (β i - Real.sin (β i) * Real.cos (β i))) := by
    intro i hi
    rcases hd_bounds i hi with ⟨hd0, hdR⟩
    rw [hK_eq i hi]
    exact volume_circularSegment2D_gt_arccos hR (w i) (hw_unit i hi) hd0 hdR
  let S : ι → Set (ℝ × ℝ) := fun i =>
    {p | 0 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧
      (d i / R) * √(p.1 ^ 2 + p.2 ^ 2) < p.1 * (w i).1 + p.2 * (w i).2}
  have hSm : ∀ i ∈ active, MeasurableSet (S i) := by
    intro i _
    have hc_r2 : Continuous (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) :=
      (continuous_fst.pow 2).add (continuous_snd.pow 2)
    exact ((isOpen_lt continuous_const hc_r2).inter
      ((isOpen_lt hc_r2 continuous_const).inter
        (isOpen_lt (continuous_const.mul (Real.continuous_sqrt.comp hc_r2))
          ((continuous_fst.mul continuous_const).add
            (continuous_snd.mul continuous_const))))).measurableSet
  have hS_sub_disk : ∀ i ∈ active, S i ⊆ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2} :=
    fun _ _ _ hp => hp.2.1
  have hS_disj_W : ∀ i ∈ active, Disjoint (S i) W_R := by
    intro i hi
    rcases Finset.mem_filter.mp hi with ⟨his, _, _⟩
    rw [Set.disjoint_left]
    intro p hpS hpW
    let rp := √(p.1 ^ 2 + p.2 ^ 2)
    have hrp_pos : 0 < rp := Real.sqrt_pos.mpr hpS.1
    let c_ang := (p.1 * (w i).1 + p.2 * (w i).2) / rp
    have hc_gt : d i / R < c_ang := (lt_div_iff₀ hrp_pos).mpr hpS.2.2
    have hc_pos : 0 < c_ang := lt_of_le_of_lt (div_nonneg (hd_bounds i hi).1 hR.le) hc_gt
    have hrat_lt : d i / c_ang < R := by
      rw [div_lt_iff₀ hc_pos]
      have := (div_lt_iff₀' hR).mp hc_gt
      linarith
    let t := (max (d i / c_ang) (R / 2) + R) / 2
    have ht_pos : 0 < t := by
      have : R / 2 ≤ max (d i / c_ang) (R / 2) := le_max_right _ _
      dsimp [t]; linarith
    have ht_ltR : t < R := by
      have : max (d i / c_ang) (R / 2) < R := max_lt hrat_lt (half_lt_self hR)
      dsimp [t]; linarith
    have ht_gt_d : d i < t * c_ang := by
      have : d i / c_ang < t := by
        have h1 : d i / c_ang ≤ max (d i / c_ang) (R / 2) := le_max_left _ _
        have h2 : max (d i / c_ang) (R / 2) < R := max_lt hrat_lt (half_lt_self hR)
        dsimp [t]; linarith
      exact (div_lt_iff₀ hc_pos).mp this
    let q : ℝ × ℝ := ((t / rp) * p.1, (t / rp) * p.2)
    have hq_norm : q.1 ^ 2 + q.2 ^ 2 = t ^ 2 := by
      dsimp [q]
      have hrp2 : rp ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt hpS.1.le
      field_simp [hrp_pos.ne']
      linarith
    have hq_K : q ∈ K i := by
      rw [hK_eq i hi]
      refine ⟨by rw [hq_norm]; nlinarith, ?_⟩
      have hdot : q.1 * (w i).1 + q.2 * (w i).2 = t * c_ang := by
        dsimp [q, c_ang]; field_simp [hrp_pos.ne']
      rw [hdot]; exact ht_gt_d
    have hq_W : q ∈ W_R := by
      refine ⟨by rw [hq_norm]; nlinarith, ?_⟩
      dsimp [q]
      rw [abs_mul, abs_of_pos (div_pos ht_pos hrp_pos)]
      have hW_ang : √2 * |p.2| < p.1 := hpW.2
      nlinarith [div_pos ht_pos hrp_pos]
    exact Set.disjoint_left.mp (hdisjW i his) hq_K hq_W
  have hS_pd : (active : Set ι).PairwiseDisjoint S := by
    intro i hi j hj hij
    rcases Finset.mem_filter.mp hi with ⟨his, _, _⟩
    rcases Finset.mem_filter.mp hj with ⟨hjs, _, _⟩
    change Disjoint (S i) (S j)
    rw [Set.disjoint_left]
    intro p hpSi hpSj
    let rp := √(p.1 ^ 2 + p.2 ^ 2)
    have hrp_pos : 0 < rp := Real.sqrt_pos.mpr hpSi.1
    let ci := (p.1 * (w i).1 + p.2 * (w i).2) / rp
    let cj := (p.1 * (w j).1 + p.2 * (w j).2) / rp
    have hci_gt : d i / R < ci := (lt_div_iff₀ hrp_pos).mpr hpSi.2.2
    have hcj_gt : d j / R < cj := (lt_div_iff₀ hrp_pos).mpr hpSj.2.2
    have hci_pos : 0 < ci := lt_of_le_of_lt (div_nonneg (hd_bounds i hi).1 hR.le) hci_gt
    have hcj_pos : 0 < cj := lt_of_le_of_lt (div_nonneg (hd_bounds j hj).1 hR.le) hcj_gt
    have hri_lt : d i / ci < R := by
      rw [div_lt_iff₀ hci_pos]
      have := (div_lt_iff₀' hR).mp hci_gt; linarith
    have hrj_lt : d j / cj < R := by
      rw [div_lt_iff₀ hcj_pos]
      have := (div_lt_iff₀' hR).mp hcj_gt; linarith
    let m0 := max (max (d i / ci) (d j / cj)) (R / 2)
    have hm0_lt : m0 < R := max_lt (max_lt hri_lt hrj_lt) (half_lt_self hR)
    let t := (m0 + R) / 2
    have ht_pos : 0 < t := by
      have : R / 2 ≤ m0 := le_max_right _ _
      dsimp [t]; linarith
    have ht_ltR : t < R := by dsimp [t]; linarith
    have hti : d i < t * ci := by
      have hle : d i / ci ≤ m0 := (le_max_left _ _).trans (le_max_left _ _)
      exact (div_lt_iff₀ hci_pos).mp (by dsimp [t]; linarith)
    have htj : d j < t * cj := by
      have hle : d j / cj ≤ m0 := (le_max_right _ _).trans (le_max_left _ _)
      exact (div_lt_iff₀ hcj_pos).mp (by dsimp [t]; linarith)
    let q : ℝ × ℝ := ((t / rp) * p.1, (t / rp) * p.2)
    have hq_norm : q.1 ^ 2 + q.2 ^ 2 = t ^ 2 := by
      dsimp [q]
      have hrp2 : rp ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt hpSi.1.le
      field_simp [hrp_pos.ne']
      linarith
    have hq_Ki : q ∈ K i := by
      rw [hK_eq i hi]
      refine ⟨by rw [hq_norm]; nlinarith, ?_⟩
      have hdot : q.1 * (w i).1 + q.2 * (w i).2 = t * ci := by
        dsimp [q, ci]; field_simp [hrp_pos.ne']
      rw [hdot]; exact hti
    have hq_Kj : q ∈ K j := by
      rw [hK_eq j hj]
      refine ⟨by rw [hq_norm]; nlinarith, ?_⟩
      have hdot : q.1 * (w j).1 + q.2 * (w j).2 = t * cj := by
        dsimp [q, cj]; field_simp [hrp_pos.ne']
      rw [hdot]; exact htj
    exact Set.disjoint_left.mp (hpd his hjs hij) hq_Ki hq_Kj
  have hvol_S : ∀ i ∈ active, volume (S i) = ENNReal.ofReal (β i * R ^ 2) := by
    intro i hi
    rcases hd_bounds i hi with ⟨hd0, hdR⟩
    rcases hβ_bounds i hi with ⟨hβ0, hβ_half⟩
    let rot := rot2DEquiv (w i) (hw_unit i hi)
    have hmp := measurePreserving_rot2DEquiv (w i) (hw_unit i hi)
    let S0 : Set (ℝ × ℝ) :=
      {q | 0 < q.1 ^ 2 + q.2 ^ 2 ∧ q.1 ^ 2 + q.2 ^ 2 < R ^ 2 ∧
        Real.cos (β i) * √(q.1 ^ 2 + q.2 ^ 2) < q.1}
    have hS0m : MeasurableSet S0 := by
      have hc_r2 : Continuous (fun q : ℝ × ℝ => q.1 ^ 2 + q.2 ^ 2) :=
        (continuous_fst.pow 2).add (continuous_snd.pow 2)
      exact ((isOpen_lt continuous_const hc_r2).inter
        ((isOpen_lt hc_r2 continuous_const).inter
          (isOpen_lt (continuous_const.mul (Real.continuous_sqrt.comp hc_r2))
            continuous_fst))).measurableSet
    have hcos_β : Real.cos (β i) = d i / R :=
      Real.cos_arccos (by linarith [div_nonneg hd0 hR.le]) ((div_lt_one hR).mpr hdR).le
    have hpre : S i = rot ⁻¹' S0 := by
      ext p
      have hnorm := rot2DEquiv_norm_sq (w i) (hw_unit i hi) p
      have hf1 : (rot p).1 = p.1 * (w i).1 + p.2 * (w i).2 := by dsimp [rot]; rw [rot2DEquiv_apply]
      change (0 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧
          (d i / R) * √(p.1 ^ 2 + p.2 ^ 2) < p.1 * (w i).1 + p.2 * (w i).2) ↔
        (0 < (rot p).1 ^ 2 + (rot p).2 ^ 2 ∧ (rot p).1 ^ 2 + (rot p).2 ^ 2 < R ^ 2 ∧
          Real.cos (β i) * √((rot p).1 ^ 2 + (rot p).2 ^ 2) < (rot p).1)
      rw [hnorm, hf1, hcos_β]
    rw [hpre, hmp.measure_preimage hS0m.nullMeasurableSet,
      volume_polarSector_eq (R := R) (φ₁ := -β i) (φ₂ := β i)
        hR.le (by linarith [Real.pi_pos]) (by linarith) (by linarith [Real.pi_pos]) S0 hS0m]
    · congr 1; ring
    · intro r φ hr hφ1 hφ2
      have htrig : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
        calc (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2
            = r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
          _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      change (0 < (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 ∧
          (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 < R ^ 2 ∧
          Real.cos (β i) * √((r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2) < r * Real.cos φ) ↔ _
      rw [htrig, Real.sqrt_sq hr.le]
      have hrad : (0 < r ^ 2 ∧ r ^ 2 < R ^ 2) ↔ r < R :=
        ⟨fun h => by nlinarith, fun h => ⟨sq_pos_of_pos hr, by nlinarith⟩⟩
      have hang : Real.cos (β i) * r < r * Real.cos φ ↔ -β i < φ ∧ φ < β i := by
        have hmul : Real.cos (β i) * r < r * Real.cos φ ↔ Real.cos (β i) < Real.cos φ :=
          ⟨fun h => lt_of_mul_lt_mul_left (by linarith) hr.le, fun h => by nlinarith⟩
        rw [hmul, ← abs_lt]
        constructor
        · intro hcos
          have hφ_abs_le : |φ| ≤ Real.pi := by
            rw [abs_le]; exact ⟨hφ1.le, hφ2.le⟩
          by_contra hnot
          have hge : β i ≤ |φ| := le_of_not_gt hnot
          rcases eq_or_lt_of_le hge with heq | hlt
          · rw [← Real.cos_abs φ, ← heq] at hcos
            exact lt_irrefl _ hcos
          · have hlt_cos := Real.cos_lt_cos_of_nonneg_of_le_pi hβ0 hφ_abs_le hlt
            rw [Real.cos_abs] at hlt_cos
            linarith
        · intro habs
          rw [← Real.cos_abs φ]
          exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg φ)
            (by linarith [Real.pi_pos]) habs
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨hrad.mp ⟨h1, h2⟩, hang.mp h3⟩,
        fun ⟨h1, h2⟩ => ⟨(hrad.mpr h1).1, (hrad.mpr h1).2, hang.mpr h2⟩⟩
  have hθ_pos : 0 < dihedralTheta := by have := dihedralTheta_ge_rat; linarith
  have hθ_lt_pi : dihedralTheta < 2 * Real.pi := by
    have := dihedralTheta_le_rat; have := pi_gt_rat; linarith
  have hW_m : MeasurableSet W_R :=
    ((isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).inter
      (isOpen_lt (continuous_const.mul (continuous_abs.comp continuous_snd))
        continuous_fst)).measurableSet
  have hvol_W : volume W_R = ENNReal.ofReal (dihedralTheta / 2 * R ^ 2) := by
    rw [volume_polarSector_eq (R := R) (φ₁ := -dihedralTheta / 2) (φ₂ := dihedralTheta / 2)
      hR.le (by linarith) (by linarith) (by linarith) W_R hW_m]
    · congr 1; ring
    · intro r φ hr hφ1 hφ2
      have htrig : (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 = r ^ 2 := by
        calc (r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2
            = r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) := by ring
          _ = r ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      have hrad : r ^ 2 < R ^ 2 ↔ r < R :=
        ⟨fun h => by nlinarith, fun h => by nlinarith⟩
      have hang : √2 * |r * Real.sin φ| < r * Real.cos φ ↔
          -dihedralTheta / 2 < φ ∧ φ < dihedralTheta / 2 := by
        rw [abs_mul, abs_of_pos hr, ← centralWedge_polar_iff hφ1 hφ2]
        exact ⟨fun h => lt_of_mul_lt_mul_left (by linarith) hr.le, fun h => by nlinarith⟩
      change ((r * Real.cos φ) ^ 2 + (r * Real.sin φ) ^ 2 < R ^ 2 ∧
        √2 * |r * Real.sin φ| < r * Real.cos φ) ↔ _
      rw [htrig, hrad, hang]
  have hunion_disj : Disjoint W_R (⋃ i ∈ active, S i) :=
    Set.disjoint_iUnion₂_right.mpr fun i hi => (hS_disj_W i hi).symm
  have hunion_m : MeasurableSet (⋃ i ∈ active, S i) :=
    Finset.measurableSet_biUnion active hSm
  have hunion_sub : W_R ∪ (⋃ i ∈ active, S i) ⊆ {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2} := by
    refine union_subset (fun _ hp => hp.1) ?_
    exact iUnion₂_subset hS_sub_disk
  have hvol_sum_le : volume W_R + ∑ i ∈ active, volume (S i) ≤
      ENNReal.ofReal (Real.pi * R ^ 2) := by
    rw [← measure_biUnion_finset hS_pd hSm, ← measure_union hunion_disj hunion_m,
      ← volume_disk2D_eq hR.le]
    exact measure_mono hunion_sub
  have hsum_S_eq : (∑ i ∈ active, volume (S i)) =
      ENNReal.ofReal ((∑ i ∈ active, β i) * R ^ 2) := by
    rw [Finset.sum_congr rfl hvol_S,
      ← ENNReal.ofReal_sum_of_nonneg (fun i hi => mul_nonneg (hβ_bounds i hi).1 (sq_nonneg R)),
      Finset.sum_mul]
  rw [hvol_W, hsum_S_eq,
    ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg (Finset.sum_nonneg fun i hi => (hβ_bounds i hi).1) (sq_nonneg R))] at hvol_sum_le
  have hreal_le : dihedralTheta / 2 * R ^ 2 + (∑ i ∈ active, β i) * R ^ 2 ≤ Real.pi * R ^ 2 :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hvol_sum_le
  have hβ_sum_le : (∑ i ∈ active, β i) ≤ Real.pi - dihedralTheta / 2 := by
    have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR
    have : (dihedralTheta / 2 + ∑ i ∈ active, β i) * R ^ 2 ≤ Real.pi * R ^ 2 := by linarith
    have h1 := le_of_mul_le_mul_right this hR2_pos
    linarith
  have hconv := sum_cap_convex_bound active β hβ_bounds hβ_sum_le
  have hK_nn : ∀ i ∈ active, 0 ≤ R ^ 2 * (β i - Real.sin (β i) * Real.cos (β i)) := by
    intro i hi
    have h0 : capAngleFn 0 = 0 := by simp [capAngleFn]
    have hge : 0 ≤ β i - Real.sin (β i) * Real.cos (β i) := by
      change 0 ≤ capAngleFn (β i)
      rw [← h0]
      exact monotoneOn_capAngleFn ⟨le_rfl, by positivity⟩
        ⟨(hβ_bounds i hi).1, (hβ_bounds i hi).2⟩ (hβ_bounds i hi).1
    exact mul_nonneg (sq_nonneg R) hge
  rw [Finset.sum_congr rfl hvol_K, ← ENNReal.ofReal_sum_of_nonneg hK_nn, ← Finset.mul_sum]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left hconv (sq_nonneg R)
  linarith

/-- **3D Cap-Volume Limit Theorem**: Any finite family of open half-spaces `openHalfSpace (m i) (a i)`
(`‖m i‖ = 1`) whose intersections with `B₁` are pairwise disjoint and disjoint from a centered
tetrahedral wedge `openWedge n₁ n₂ 0 0` (`IsTetrahedralPair n₁ n₂`) satisfies
`∑ i ∈ s, ballFraction (openHalfSpace (m i) (a i)) ≤ capVolumeLimit`. -/
theorem sum_caps_ballFraction_le_capVolumeLimit {ι : Type*} (s : Finset ι)
    {n₁ n₂ : E3} (hwedge : IsTetrahedralPair n₁ n₂)
    (m : ι → E3) (a : ι → ℝ)
    (_hm : ∀ i ∈ s, ‖m i‖ = 1)
    (hdisjW : ∀ i ∈ s, Disjoint
      (openHalfSpace (m i) (a i) ∩ Metric.ball (0 : E3) 1)
      (openWedge n₁ n₂ 0 0 ∩ Metric.ball (0 : E3) 1))
    (hpd : (s : Set ι).PairwiseDisjoint (fun i =>
      openHalfSpace (m i) (a i) ∩ Metric.ball (0 : E3) 1)) :
    (∑ i ∈ s, ballFraction (openHalfSpace (m i) (a i))) ≤ capVolumeLimit := by
  let u₀ := wedgeBisectorU0 n₁ n₂
  let u₁ := wedgeBisectorU1 n₁ n₂
  have hu0 := norm_wedgeBisectorU0 hwedge
  have hu1 := norm_wedgeBisectorU1 hwedge
  have h01 := inner_wedgeBisector hwedge
  let e := orthoCoordEquiv u₀ u₁ hu0 hu1 h01
  have hmp := measurePreserving_orthoCoordEquiv u₀ u₁ hu0 hu1 h01
  let γ0 : ι → ℝ := fun i => @inner ℝ E3 _ u₀ (m i)
  let γ1 : ι → ℝ := fun i => @inner ℝ E3 _ u₁ (m i)
  let γ2 : ι → ℝ := fun i => @inner ℝ E3 _ (crossVec3 u₀ u₁) (m i)
  have hinner_m : ∀ (i : ι) (x : E3),
      @inner ℝ E3 _ x (m i) =
        (e x).2.1 * γ0 i + (e x).2.2 * γ1 i + (e x).1 * γ2 i := by
    intro i x
    have hx_eq : x = e.symm (e x) := (MeasurableEquiv.symm_apply_apply e x).symm
    conv_lhs => rw [hx_eq, orthoCoordEquiv_symm_apply]
    rw [inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, inner_smul_left]
    simp only [conj_trivial]
    dsimp [γ0, γ1, γ2]
  let Q : ι → Set (ℝ × (ℝ × ℝ)) := fun i =>
    {q | q.1 ∈ Ioo (-1 : ℝ) 1 ∧ q.2.1 ^ 2 + q.2.2 ^ 2 < 1 - q.1 ^ 2 ∧
      q.2.1 * γ0 i + q.2.2 * γ1 i < a i - q.1 * γ2 i}
  have hQm : ∀ i ∈ s, MeasurableSet (Q i) := by
    intro i _
    have h1 : MeasurableSet {q : ℝ × (ℝ × ℝ) | -1 < q.1 ∧ q.1 < 1} :=
      ((isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt continuous_fst continuous_const)).measurableSet
    have h2 : MeasurableSet {q : ℝ × (ℝ × ℝ) | q.2.1 ^ 2 + q.2.2 ^ 2 < 1 - q.1 ^ 2} :=
      (isOpen_lt (((continuous_fst.comp continuous_snd).pow 2).add
        ((continuous_snd.comp continuous_snd).pow 2))
        (continuous_const.sub (continuous_fst.pow 2))).measurableSet
    have h3 : MeasurableSet {q : ℝ × (ℝ × ℝ) |
        q.2.1 * γ0 i + q.2.2 * γ1 i < a i - q.1 * γ2 i} :=
      (isOpen_lt
        (((continuous_fst.comp continuous_snd).mul continuous_const).add
          ((continuous_snd.comp continuous_snd).mul continuous_const))
        (continuous_const.sub (continuous_fst.mul continuous_const))).measurableSet
    exact h1.inter (h2.inter h3)
  have hpre : ∀ i ∈ s,
      openHalfSpace (m i) (a i) ∩ Metric.ball (0 : E3) 1 = e ⁻¹' Q i := by
    intro i _
    ext x
    have hnorm := norm_sq_eq_orthoCoordEquiv u₀ u₁ hu0 hu1 h01 x
    have hin := hinner_m i x
    change (@inner ℝ E3 _ x (m i) < a i ∧ dist x 0 < 1) ↔
      ((-1 < (e x).1 ∧ (e x).1 < 1) ∧ (e x).2.1 ^ 2 + (e x).2.2 ^ 2 < 1 - (e x).1 ^ 2 ∧
        (e x).2.1 * γ0 i + (e x).2.2 * γ1 i < a i - (e x).1 * γ2 i)
    rw [hin, dist_zero_right]
    constructor
    · rintro ⟨hxa, hxb⟩
      have hsq1 : ‖x‖ ^ 2 < 1 := by nlinarith [norm_nonneg x]
      rw [hnorm] at hsq1
      refine ⟨⟨?_, ?_⟩, by linarith, by linarith⟩
      · nlinarith [sq_nonneg (e x).2.1, sq_nonneg (e x).2.2]
      · nlinarith [sq_nonneg (e x).2.1, sq_nonneg (e x).2.2]
    · rintro ⟨_, hp, hxa⟩
      have hsq1 : ‖x‖ ^ 2 < 1 := by rw [hnorm]; linarith
      exact ⟨by linarith, by nlinarith [norm_nonneg x]⟩
  have hslice_le : ∀ z : ℝ,
      (∑ i ∈ s, volume (Prod.mk z ⁻¹' Q i)) ≤
        (Ioo (-1 : ℝ) 1).indicator
          (fun z => ENNReal.ofReal (Real.pi * capVolumeLimit * (1 - z ^ 2))) z := by
    intro z
    by_cases hz : z ∈ Ioo (-1 : ℝ) 1
    · rw [indicator_of_mem hz]
      have h1z : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
      let R := √(1 - z ^ 2)
      have hR_pos : 0 < R := Real.sqrt_pos.mpr h1z
      have hR2 : R ^ 2 = 1 - z ^ 2 := Real.sq_sqrt h1z.le
      have hfib_eq : ∀ i ∈ s, Prod.mk z ⁻¹' Q i =
          {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧
            p.1 * γ0 i + p.2 * γ1 i < a i - z * γ2 i} := by
        intro i _
        ext p
        change (z ∈ Ioo (-1 : ℝ) 1 ∧ p.1 ^ 2 + p.2 ^ 2 < 1 - z ^ 2 ∧ _) ↔ _
        rw [hR2]
        exact ⟨fun h => h.2, fun h => ⟨hz, h⟩⟩
      have hs3 : (0 : ℝ) < √3 := Real.sqrt_pos.mpr (by norm_num)
      have h23 : √(2 / 3 : ℝ) = √2 / √3 := Real.sqrt_div (by norm_num) 3
      have hW_mem : ∀ p : ℝ × ℝ,
          p.1 ^ 2 + p.2 ^ 2 < R ^ 2 → √2 * |p.2| < p.1 →
          e.symm (z, p) ∈ openWedge n₁ n₂ 0 0 ∩ Metric.ball (0 : E3) 1 := by
        intro p hp1 hp2
        let x := e.symm (z, p)
        have hex : e x = (z, p) := MeasurableEquiv.apply_symm_apply e (z, p)
        have hnorm := norm_sq_eq_orthoCoordEquiv u₀ u₁ hu0 hu1 h01 x
        rw [hex] at hnorm
        have hx_ball : x ∈ Metric.ball (0 : E3) 1 := by
          rw [Metric.mem_ball, dist_zero_right]
          have : ‖x‖ ^ 2 < 1 := by
            dsimp only [] at hnorm
            linarith
          nlinarith [norm_nonneg x]
        have hx0 : @inner ℝ E3 _ u₀ x = p.1 := by
          have := orthoCoordEquiv_apply u₀ u₁ hu0 hu1 h01 x
          change e x = _ at this; rw [hex] at this
          exact (Prod.mk.inj (Prod.mk.inj this).2).1.symm
        have hx1 : @inner ℝ E3 _ u₁ x = p.2 := by
          have := orthoCoordEquiv_apply u₀ u₁ hu0 hu1 h01 x
          change e x = _ at this; rw [hex] at this
          exact (Prod.mk.inj (Prod.mk.inj this).2).2.symm
        have habs : -(p.1) < √2 * p.2 ∧ √2 * p.2 < p.1 := by
          rcases le_or_gt 0 p.2 with hnn | hneg
          · rw [abs_of_nonneg hnn] at hp2
            exact ⟨by nlinarith [Real.sqrt_nonneg 2], hp2⟩
          · rw [abs_of_neg hneg] at hp2
            exact ⟨by linarith, by nlinarith [Real.sqrt_nonneg 2]⟩
        refine ⟨⟨?_, ?_⟩, hx_ball⟩
        · rw [inner_wedge_n1 n₁ n₂ x, hx0, hx1, h23]
          have hn : (-p.1 - √2 * p.2) / √3 < 0 := div_neg_of_neg_of_pos (by linarith) hs3
          convert hn using 1; field_simp [hs3.ne']
        · rw [inner_wedge_n2 n₁ n₂ x, hx0, hx1, h23]
          have hn : (-p.1 + √2 * p.2) / √3 < 0 := div_neg_of_neg_of_pos (by linarith) hs3
          convert hn using 1; field_simp [hs3.ne']
      have hdisjW_z : ∀ i ∈ s, Disjoint
          {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧
            p.1 * γ0 i + p.2 * γ1 i < a i - z * γ2 i}
          {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧ √2 * |p.2| < p.1} := by
        intro i hi
        rw [Set.disjoint_left]
        intro p hpK hpW
        have hxK : e.symm (z, p) ∈ openHalfSpace (m i) (a i) ∩ Metric.ball (0 : E3) 1 := by
          rw [hpre i hi, mem_preimage, MeasurableEquiv.apply_symm_apply]
          change z ∈ Ioo (-1 : ℝ) 1 ∧ p.1 ^ 2 + p.2 ^ 2 < 1 - z ^ 2 ∧ _
          rw [← hR2]
          exact ⟨hz, hpK.1, hpK.2⟩
        exact Set.disjoint_left.mp (hdisjW i hi) hxK (hW_mem p hpW.1 hpW.2)
      have hpd_z : (s : Set ι).PairwiseDisjoint (fun i =>
          {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < R ^ 2 ∧
            p.1 * γ0 i + p.2 * γ1 i < a i - z * γ2 i}) := by
        intro i hi j hj hij
        change Disjoint _ _
        rw [Set.disjoint_left]
        intro p hpKi hpKj
        have hxKi : e.symm (z, p) ∈ openHalfSpace (m i) (a i) ∩ Metric.ball (0 : E3) 1 := by
          rw [hpre i hi, mem_preimage, MeasurableEquiv.apply_symm_apply]
          change z ∈ Ioo (-1 : ℝ) 1 ∧ p.1 ^ 2 + p.2 ^ 2 < 1 - z ^ 2 ∧ _
          rw [← hR2]; exact ⟨hz, hpKi.1, hpKi.2⟩
        have hxKj : e.symm (z, p) ∈ openHalfSpace (m j) (a j) ∩ Metric.ball (0 : E3) 1 := by
          rw [hpre j hj, mem_preimage, MeasurableEquiv.apply_symm_apply]
          change z ∈ Ioo (-1 : ℝ) 1 ∧ p.1 ^ 2 + p.2 ^ 2 < 1 - z ^ 2 ∧ _
          rw [← hR2]; exact ⟨hz, hpKj.1, hpKj.2⟩
        exact Set.disjoint_left.mp (hpd hi hj hij) hxKi hxKj
      rw [Finset.sum_congr rfl fun i hi => by rw [hfib_eq i hi], ← hR2]
      exact slice2D_caps_volume_le s hR_pos γ0 γ1 (fun i => a i - z * γ2 i) hdisjW_z hpd_z
    · rw [indicator_of_notMem hz]
      have hzero : ∀ i ∈ s, volume (Prod.mk z ⁻¹' Q i) = 0 := by
        intro i _
        have hemp : Prod.mk z ⁻¹' Q i = ∅ := by
          ext p; exact ⟨fun h => (hz h.1).elim, False.elim⟩
        rw [hemp, measure_empty]
      rw [Finset.sum_eq_zero hzero]
  have hF_nn : 0 ≤ capVolumeLimit := by
    have hθ_pos : 0 < dihedralTheta := by have := dihedralTheta_ge_rat; linarith
    have hθ_lt : dihedralTheta < Real.pi := by
      have := dihedralTheta_le_rat; have := pi_gt_rat; linarith
    have h0 : (∑ _i ∈ (∅ : Finset (Fin 0)), (0 : ℝ)) ≤ Real.pi - dihedralTheta / 2 := by
      simp; linarith
    have hc := sum_cap_convex_bound (∅ : Finset (Fin 0)) (fun _ => 0) (by simp) h0
    simp only [Finset.sum_empty] at hc
    exact nonneg_of_mul_nonneg_right hc Real.pi_pos
  have hsum_vol_Q : (∑ i ∈ s, volume (Q i)) ≤
      ENNReal.ofReal ((4 * Real.pi / 3) * capVolumeLimit) := by
    have hQ_eq : ∀ i ∈ s, volume (Q i) = ∫⁻ z : ℝ, volume (Prod.mk z ⁻¹' Q i) := by
      intro i hi
      rw [Measure.volume_eq_prod, Measure.prod_apply (hQm i hi)]
    have hmeas_fib : ∀ i ∈ s, Measurable (fun z : ℝ => volume (Prod.mk z ⁻¹' Q i)) :=
      fun i hi => measurable_measure_prodMk_left (hQm i hi)
    rw [Finset.sum_congr rfl hQ_eq, ← lintegral_finsetSum s hmeas_fib]
    calc (∫⁻ z : ℝ, ∑ i ∈ s, volume (Prod.mk z ⁻¹' Q i))
        ≤ ∫⁻ z : ℝ, (Ioo (-1 : ℝ) 1).indicator
            (fun z => ENNReal.ofReal (Real.pi * capVolumeLimit * (1 - z ^ 2))) z :=
          lintegral_mono hslice_le
      _ = ENNReal.ofReal ((4 * Real.pi / 3) * capVolumeLimit) := by
          rw [lintegral_indicator measurableSet_Ioo,
            lintegral_Ioo_ofReal_eq_intervalIntegral
              (f := fun z => Real.pi * capVolumeLimit * (1 - z ^ 2))
              (by norm_num)
              ((continuous_const.mul (continuous_const.sub (continuous_pow 2)))).continuousOn
              (fun z hz => mul_nonneg (mul_nonneg Real.pi_pos.le hF_nn)
                (by nlinarith [hz.1, hz.2]))]
          congr 1
          rw [intervalIntegral.integral_const_mul,
            integral_sub intervalIntegrable_const (intervalIntegrable_pow 2),
            intervalIntegral.integral_const, smul_eq_mul, mul_one, integral_pow]
          ring
  have hvol_eq : ∀ i ∈ s,
      volume (openHalfSpace (m i) (a i) ∩ Metric.ball (0 : E3) 1) = volume (Q i) := by
    intro i hi
    rw [hpre i hi, hmp.measure_preimage (hQm i hi).nullMeasurableSet]
  have hfin : ∀ i ∈ s, volume (Q i) ≠ ⊤ := by
    intro i hi
    rw [← hvol_eq i hi]
    exact ((measure_mono inter_subset_right).trans_lt measure_ball_lt_top).ne
  unfold ballFraction
  rw [← Finset.sum_div, Finset.sum_congr rfl (fun i hi => by rw [hvol_eq i hi]),
    ← ENNReal.toReal_sum hfin, div_le_iff₀ (by positivity)]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsum_vol_Q
  rw [ENNReal.toReal_ofReal (by positivity)] at hto
  linarith

end TruthMines.Results.TetrahedronPackingDensity
