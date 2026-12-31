module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.Core.Geometry.QuaternionRotation
public import TruthMines.Results.UnitDistanceDensity3D.Statement

/-!
# Exact Quaternion `B⁴` Rotational Averaging of Spatial Fourier Phases

Using the exact spherical-cap volume theorem `TruthMines.Core.Geometry.QuaternionRotation.volume_b4_cap_eq` on the
punctured 4D closed unit ball `quatBall = B⁴ \ {0}`, this module proves that for all `ξ, v ∈ ℝ³`:

  `∫ q in quatBall, cos ⟨ξ, quatRotMap q v⟩ = Real.sinc (‖ξ‖ * ‖v‖) * (volume quatBall).toReal`.

It also proves the radial scale-derivative identity

  `d/dρ Real.sinc (ρ * t) = (cos (ρ * t) - Real.sinc (ρ * t)) / ρ`

and the uniform difference-quotient bound `|(Real.sinc ((1 + ε) * t) - Real.sinc t) / ε| ≤ 2`
(`ε > 0`), which yields Davies's radial-derivative Fourier constraint `δ² + ∑_{n ≠ 0} ‖f̂(n)‖² cos ‖ξ(n)‖ = 0`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity3D

noncomputable section

open MeasureTheory Set Filter Topology
open TruthMines.Core.Geometry.QuaternionRotation

/-- The punctured closed unit ball `B⁴ \ {0}` parameterizing `SO(3)` via `quatRotMap`. -/
def quatBall : Set (EuclideanSpace ℝ (Fin 4)) :=
  Metric.closedBall 0 1 \ {0}

theorem measurableSet_quatBall : MeasurableSet quatBall :=
  measurableSet_closedBall.diff (measurableSet_singleton 0)

theorem volume_quatBall_eq :
    volume quatBall = volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  measure_sdiff_null (measure_singleton 0)

theorem volume_quatBall_lt_top : volume quatBall < ⊤ := by
  rw [volume_quatBall_eq]
  exact measure_closedBall_lt_top

theorem volume_quatBall_toReal_pos : 0 < (volume quatBall).toReal := by
  rw [volume_quatBall_eq, TruthMines.Core.Geometry.QuaternionRotation.volume_closedBall_four_one 0]
  have hpi2 : 0 < Real.pi ^ 2 / 2 := by positivity
  rw [ENNReal.toReal_ofReal hpi2.le]
  exact hpi2

theorem abs_sinc_le_inv_abs {x : ℝ} (hx : x ≠ 0) : |Real.sinc x| ≤ |x|⁻¹ := by
  rw [Real.sinc_of_ne_zero hx, abs_div, inv_eq_one_div]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one x) (abs_nonneg x)

/-- Radial scale derivative of `Real.sinc (ρ * t)`:
`d/dρ Real.sinc (ρ * t) = (cos (ρ * t) - Real.sinc (ρ * t)) / ρ` for `ρ ≠ 0`. -/
theorem hasDerivAt_sinc_scale (t : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s : ℝ => Real.sinc (s * t))
      ((Real.cos (ρ * t) - Real.sinc (ρ * t)) / ρ) ρ := by
  by_cases ht : t = 0
  · subst ht
    have h0 : (Real.cos (ρ * 0) - Real.sinc (ρ * 0)) / ρ = 0 := by simp
    rw [h0]
    simpa using hasDerivAt_const ρ (1 : ℝ)
  · have hnhds : {s : ℝ | s ≠ 0} ∈ nhds ρ := isOpen_ne.mem_nhds hρ
    have hev : (fun s : ℝ => Real.sinc (s * t)) =ᶠ[nhds ρ]
        (fun s : ℝ => Real.sin (s * t) / (s * t)) := by
      filter_upwards [hnhds] with s hs
      exact Real.sinc_of_ne_zero (mul_ne_zero hs ht)
    have hlin : HasDerivAt (fun s : ℝ => s * t) t ρ := by
      simpa using (hasDerivAt_id ρ).mul_const t
    have hsin : HasDerivAt (fun s : ℝ => Real.sin (s * t)) (Real.cos (ρ * t) * t) ρ :=
      hlin.sin
    have hquot : HasDerivAt (fun s : ℝ => Real.sin (s * t) / (s * t))
        ((Real.cos (ρ * t) * t * (ρ * t) - Real.sin (ρ * t) * t) / (ρ * t) ^ 2) ρ :=
      hsin.div hlin (mul_ne_zero hρ ht)
    have hval :
        (Real.cos (ρ * t) * t * (ρ * t) - Real.sin (ρ * t) * t) / (ρ * t) ^ 2 =
          (Real.cos (ρ * t) - Real.sinc (ρ * t)) / ρ := by
      rw [Real.sinc_of_ne_zero (mul_ne_zero hρ ht)]
      field_simp [hρ, ht]
    rw [hval] at hquot
    exact hquot.congr_of_eventuallyEq hev

/-- Uniform bound on the radial difference quotient of `Real.sinc` at `ρ = 1` for all `t ∈ ℝ` and
`ε > 0`. -/
theorem abs_sinc_diff_quotient_le (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    |(Real.sinc ((1 + ε) * t) - Real.sinc t) / ε| ≤ 2 := by
  have h1le : (1 : ℝ) ≤ 1 + ε := by linarith
  let g : ℝ → ℝ := fun s => (Real.cos (s * t) - Real.sinc (s * t)) / s
  have hg_cont : ContinuousOn g (Set.uIcc 1 (1 + ε)) := by
    rw [Set.uIcc_of_le h1le]
    intro s hs
    have hs_ne : s ≠ 0 := by linarith [hs.1]
    have hc1 : ContinuousAt (fun u : ℝ => Real.cos (u * t) - Real.sinc (u * t)) s := by fun_prop
    exact (hc1.div continuousAt_id hs_ne).continuousWithinAt
  have hderiv : ∀ s ∈ Set.uIcc 1 (1 + ε),
      HasDerivAt (fun u : ℝ => Real.sinc (u * t)) (g s) s := by
    rw [Set.uIcc_of_le h1le]
    intro s hs
    exact hasDerivAt_sinc_scale t (by linarith [hs.1])
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hg_cont.intervalIntegrable)
  have h1mul : (1 : ℝ) * t = t := one_mul t
  rw [h1mul] at hftc
  have hnorm_int :
      |Real.sinc ((1 + ε) * t) - Real.sinc t| ≤ 2 * |(1 + ε) - 1| := by
    rw [← hftc, ← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => ?_
    rw [Set.uIoc_of_le h1le] at hs
    have hs1 : 1 ≤ s := hs.1.le
    have hs_pos : 0 < s := by linarith
    rw [Real.norm_eq_abs]
    dsimp only [g]
    rw [abs_div, abs_of_pos hs_pos]
    have hnum : |Real.cos (s * t) - Real.sinc (s * t)| ≤ 2 := by
      calc |Real.cos (s * t) - Real.sinc (s * t)|
        _ ≤ |Real.cos (s * t)| + |Real.sinc (s * t)| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_sinc_le_one _)
        _ = 2 := by norm_num
    calc |Real.cos (s * t) - Real.sinc (s * t)| / s
      _ ≤ 2 / s := div_le_div_of_nonneg_right hnum hs_pos.le
      _ ≤ 2 / 1 := div_le_div_of_nonneg_left (by norm_num) zero_lt_one hs1
      _ = 2 := by norm_num
  have habs_eps : |(1 + ε) - 1| = ε := by
    rw [show (1 + ε) - 1 = ε by ring, abs_of_pos hε]
  rw [habs_eps] at hnorm_int
  rw [abs_div, abs_of_pos hε]
  exact (div_le_iff₀ hε).mpr hnorm_int

/-- **Exact Quaternion `B⁴` Rotational Average of Spatial Fourier Phases**:
For all `ξ, v ∈ ℝ³`, integrating `cos ⟨ξ, quatRotMap q v⟩` over `q ∈ B⁴ \ {0}` yields
`Real.sinc (‖ξ‖ * ‖v‖) * (volume quatBall).toReal`. -/
theorem setIntegral_cos_inner_quatRotMap (ξ v : Space3) :
    (∫ q in quatBall, Real.cos (inner ℝ ξ (quatRotMap q v))) =
      Real.sinc (‖ξ‖ * ‖v‖) * (volume quatBall).toReal := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp [Measure.real]
  by_cases hv : v = 0
  · subst hv
    have hrot0 : ∀ q : EuclideanSpace ℝ (Fin 4), quatRotMap q 0 = 0 := by
      intro q
      ext i
      fin_cases i <;> simp [quatRotMap]
    simp [hrot0, Measure.real]
  -- Nonzero case: normalize `a = ‖ξ‖⁻¹ • ξ` and `w = ‖v‖⁻¹ • v`, and set `x = ‖ξ‖ * ‖v‖ > 0`.
  have hξ_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let x : ℝ := ‖ξ‖ * ‖v‖
  have hx_pos : 0 < x := mul_pos hξ_pos hv_pos
  let a : Space3 := ‖ξ‖⁻¹ • ξ
  let w : Space3 := ‖v‖⁻¹ • v
  have ha_norm : ‖a‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hξ_pos), inv_mul_cancel₀ hξ_pos.ne']
  have hw_norm : ‖w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos), inv_mul_cancel₀ hv_pos.ne']
  let Y : EuclideanSpace ℝ (Fin 4) → ℝ := fun q => inner ℝ a (quatRotMap q w)
  have hY_meas : Measurable Y :=
    (continuous_const.inner continuous_id).measurable.comp (measurable_quatRotMap_const w)
  have hinner_eq : ∀ q ∈ quatBall, inner ℝ ξ (quatRotMap q v) = x * Y q := by
    intro q hq
    have hq_ne : q ≠ 0 := hq.2
    have hξ_eq : ξ = ‖ξ‖ • a := by
      dsimp only [a]; rw [smul_smul, mul_inv_cancel₀ hξ_pos.ne', one_smul]
    have hv_eq : v = ‖v‖ • w := by
      dsimp only [w]; rw [smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
    have hmap_smul : quatRotMap q v = ‖v‖ • quatRotMap q w := by
      conv_lhs => rw [hv_eq]
      exact (quatRotLinearIsometry q hq_ne).map_smul ‖v‖ w
    rw [hmap_smul]
    conv_lhs => rw [hξ_eq]
    rw [real_inner_smul_left, real_inner_smul_right]
    dsimp only [x, Y]
    ring
  have hY_bounds : ∀ q ∈ quatBall, -1 ≤ Y q ∧ Y q ≤ 1 := by
    intro q hq
    have hq_ne : q ≠ 0 := hq.2
    have habs : |Y q| ≤ 1 := by
      calc |inner ℝ a (quatRotMap q w)|
        _ ≤ ‖a‖ * ‖quatRotMap q w‖ := abs_real_inner_le_norm a (quatRotMap q w)
        _ = 1 * 1 := by rw [ha_norm, quatRotMap_norm hq_ne, hw_norm]
        _ = 1 := one_mul 1
    exact abs_le.mp habs
  -- Fubini integrand `F (q, c) = 1_{c ≤ Y q} * (-x * sin (x * c))` on `quatBall ×ˢ Ioc (-1) 1`.
  let I : Set ℝ := Set.Ioc (-1 : ℝ) 1
  let S_le : Set (EuclideanSpace ℝ (Fin 4) × ℝ) := {p | p.2 ≤ Y p.1}
  have hS_le_meas : MeasurableSet S_le :=
    measurableSet_le measurable_snd (hY_meas.comp measurable_fst)
  let F : EuclideanSpace ℝ (Fin 4) × ℝ → ℝ :=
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
        simpa using (hasDerivAt_id c).const_mul x
      have h2 := h1.cos
      convert h2 using 1
      ring
    have hcont : Continuous (fun c : ℝ => -x * Real.sin (x * c)) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
    have hcos_neg : Real.cos (x * (-1)) = Real.cos x := by
      rw [mul_neg_one, Real.cos_neg]
    rw [hcos_neg]
  have hLHS :
      (∫ p in quatBall ×ˢ I, F p ∂(volume.prod volume)) =
        (∫ q in quatBall, Real.cos (inner ℝ ξ (quatRotMap q v))) -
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
    have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 4) => Real.cos x) quatBall volume :=
      integrableOn_const volume_quatBall_lt_top.ne
    rw [MeasureTheory.integral_sub hcos_int hconst_int, MeasureTheory.setIntegral_const,
      smul_eq_mul, mul_comm (volume.real quatBall), Measure.real]
    congr 1
    refine MeasureTheory.setIntegral_congr_fun measurableSet_quatBall fun q hq => ?_
    rw [hinner_eq q hq]
  -- 2. Evaluate `∫ c in I, ∫ q in quatBall, F (q, c)` via `volume_b4_cap_eq`.
  have hF_swap_int :
      IntegrableOn (fun pc : ℝ × EuclideanSpace ℝ (Fin 4) => F pc.swap) (I ×ˢ quatBall)
        (volume.prod volume) := by
    have hswap_lt_top : (volume.prod volume) (I ×ˢ quatBall) < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Ioc_lt_top volume_quatBall_lt_top
    have hswap_meas : Measurable (fun pc : ℝ × EuclideanSpace ℝ (Fin 4) => F pc.swap) :=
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
      (∫ q in quatBall, F (q, c)) =
        ((1 - c) / 2 * (-x * Real.sin (x * c))) * (volume quatBall).toReal := by
    intro c hc
    let C_cap : Set (EuclideanSpace ℝ (Fin 4)) := {q | c ≤ Y q}
    have hC_meas : MeasurableSet C_cap := measurableSet_le measurable_const hY_meas
    have hF_c : (fun q : EuclideanSpace ℝ (Fin 4) => F (q, c)) =
        C_cap.indicator (fun _ => -x * Real.sin (x * c)) := by
      ext q
      simp [F, S_le, C_cap, Set.indicator_apply]
    rw [hF_c, MeasureTheory.setIntegral_indicator hC_meas, MeasureTheory.setIntegral_const,
      smul_eq_mul, Measure.real]
    have hcap_eq : quatBall ∩ C_cap =
        {q : EuclideanSpace ℝ (Fin 4) |
          q ∈ Metric.closedBall 0 1 ∧ q ≠ 0 ∧ c ≤ inner ℝ a (quatRotMap q w)} := by
      ext q
      simp only [quatBall, C_cap, Y, mem_inter_iff, Set.mem_sdiff, mem_singleton_iff, mem_ofPred_eq]
      tauto
    have hvol_cap : volume (quatBall ∩ C_cap) =
        ENNReal.ofReal ((1 - c) / 2) * volume quatBall := by
      rw [hcap_eq, volume_b4_cap_eq a w ha_norm hw_norm hc.1 hc.2, volume_quatBall_eq]
    have h1c_nn : 0 ≤ (1 - c) / 2 := by linarith [hc.2]
    rw [hvol_cap, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1c_nn]
    ring
  have hRHS :
      (∫ p in quatBall ×ˢ I, F p ∂(volume.prod volume)) =
        (Real.sinc x - Real.cos x) * (volume quatBall).toReal := by
    rw [← MeasureTheory.setIntegral_prod_swap quatBall I F,
      MeasureTheory.setIntegral_prod _ hF_swap_int]
    have hswap_apply : ∀ c ∈ I,
        (∫ q in quatBall, F (Prod.swap (c, q))) =
          ((1 - c) / 2 * (-x * Real.sin (x * c))) * (volume quatBall).toReal :=
      fun c hc => hfiber_c c hc
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hswap_apply]
    rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
    let V : ℝ := (volume quatBall).toReal
    let G : ℝ → ℝ := fun c =>
      ((1 - c) / 2 * Real.cos (x * c) + Real.sin (x * c) / (2 * x)) * V
    have hG_deriv : ∀ c ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt G (((1 - c) / 2 * (-x * Real.sin (x * c))) * V) c := by
      intro c _
      have hlin : HasDerivAt (fun u : ℝ => x * u) x c := by
        simpa using (hasDerivAt_id c).const_mul x
      have h1 : HasDerivAt (fun u : ℝ => (1 - u) / 2) (-1 / 2) c := by
        have := ((hasDerivAt_const c (1 : ℝ)).sub (hasDerivAt_id c)).div_const 2
        simpa using this
      have hcos : HasDerivAt (fun u : ℝ => Real.cos (x * u)) (-Real.sin (x * c) * x) c :=
        (Real.hasDerivAt_cos (x * c)).comp c hlin
      have hsin : HasDerivAt (fun u : ℝ => Real.sin (x * u) / (2 * x))
          (Real.cos (x * c) * x / (2 * x)) c :=
        ((Real.hasDerivAt_sin (x * c)).comp c hlin).div_const (2 * x)
      have hsum := ((h1.mul hcos).add hsin).mul_const V
      convert hsum using 1
      field_simp [hx_pos.ne']
      ring
    have hg_cont : Continuous (fun c : ℝ => ((1 - c) / 2 * (-x * Real.sin (x * c))) * V) := by
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hg_cont.intervalIntegrable _ _)]
    dsimp only [G, V]
    rw [Real.sinc_of_ne_zero hx_pos.ne']
    have hcos_neg : Real.cos (x * (-1)) = Real.cos x := by rw [mul_neg_one, Real.cos_neg]
    have hsin_neg : Real.sin (x * (-1)) = -Real.sin x := by rw [mul_neg_one, Real.sin_neg]
    have hx1 : x * 1 = x := mul_one x
    rw [hcos_neg, hsin_neg, hx1]
    field_simp [hx_pos.ne']
    ring
  -- 3. Combine both evaluations of the product integral.
  dsimp only [x] at hLHS hRHS
  linarith

end

end TruthMines.Results.UnitDistanceDensity3D
