/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.VonMisesFisher.Circle
public import TruthMines.Core.Probability.VonMisesFisher.SphereDisintegration

/-!
# The actual unit circle and its sharp Poincare inequality

The two-point transversal sphere gives the uniform angular law on
the circle. Fourier Wirtinger then controls the actual tangential
gradient, not an independent periodic-test surrogate.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Probability.VonMisesFisher

open Real Set Filter _root_.MeasureTheory
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.MeasureTheory.OrthogonalHaar
open TruthMines.Core.Geometry.SphericalRotationalAverage
open scoped Topology ENNReal RealInnerProductSpace

noncomputable section

local notation "E" => EuclideanSpace ℝ
local notation "S[" n "]" => Metric.sphere (0 : E (Fin n)) 1

theorem integral_uniformLatitude (n : ℕ) {g : ℝ → ℝ} :
    (∫ θ, g θ ∂uniformLatitude n) =
      (∫ θ in 0..Real.pi, Real.sin θ ^ n * g θ) / wallisIntegral n := by
  have hm : Measurable (fun θ => ENNReal.ofReal (Real.sin θ ^ n / wallisIntegral n)) := by fun_prop
  rw [uniformLatitude, integral_withDensity_eq_integral_toReal_smul hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have he : ∀ θ ∈ Icc (0 : ℝ) Real.pi,
      (ENNReal.ofReal (Real.sin θ ^ n / wallisIntegral n)).toReal • g θ =
        (Real.sin θ ^ n * g θ) / wallisIntegral n := by
    intro θ hθ
    rw [ENNReal.toReal_ofReal (div_nonneg
      (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2) _)
      (wallisIntegral_pos n).le),smul_eq_mul]
    ring
  rw [setIntegral_congr_fun measurableSet_Icc he,
    _root_.MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le Real.pi_pos.le,
    intervalIntegral.integral_div]

private def s0North : S[1] := ⟨e0 1, by
  rw [Metric.mem_sphere,dist_zero_right,norm_e0]⟩

private def s0South : S[1] := ⟨-e0 1, by
  rw [Metric.mem_sphere,dist_zero_right,norm_neg,norm_e0]⟩

private theorem s0_cases (x : S[1]) : x = s0North ∨ x = s0South := by
  have hx : ‖x.1‖ = 1 := by simpa only [Metric.mem_sphere,dist_zero_right] using x.2
  have hx' : x.1 0 ^ 2 = 1 := by
    have h := congrArg (fun t : ℝ => t ^ 2) hx
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs, one_pow] at h
    exact h
  rcases sq_eq_one_iff.mp hx' with h | h
  · left
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i
    simpa [s0North,e0] using h
  · right
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    funext i
    fin_cases i
    simpa [s0South,e0] using h

private theorem s0North_ne_s0South : s0North ≠ s0South := by
  intro h
  have h' := congrArg (fun x : S[1] => x.1 0) h
  norm_num [s0North,s0South,e0] at h'

private theorem integral_sphere_zero {g : S[1] → ℝ} (hg : Continuous g) :
    (∫ x, g x ∂uniformSphere (E (Fin 1))) = (g s0North + g s0South) / 2 := by
  let μ := uniformSphere (E (Fin 1))
  let R : E (Fin 1) ≃ₗᵢ[ℝ] E (Fin 1) := LinearIsometryEquiv.neg ℝ
  have hm := (continuous_sphereMap R).measurable
  have hNS : sphereMap R s0North = s0South := by
    apply Subtype.ext
    rfl
  have hSN : sphereMap R s0South = s0North := by
    apply Subtype.ext
    change -(-e0 1) = e0 1
    exact neg_neg _
  have hpre : sphereMap R ⁻¹' {s0North} = {s0South} := by
    ext x
    rcases s0_cases x with rfl | rfl
    · change sphereMap R s0North = s0North ↔ s0North = s0South
      rw [hNS]
      simp [s0North_ne_s0South,s0North_ne_s0South.symm]
    · change sphereMap R s0South = s0North ↔ s0South = s0South
      rw [hSN]
      exact iff_of_true rfl rfl
  have hmass : μ {s0North} = μ {s0South} := by
    have h := congrArg (fun ν : Measure (S[1]) => ν {s0North}) (map_uniformSphere R)
    rw [Measure.map_apply hm (measurableSet_singleton _),hpre] at h
    exact h.symm
  have huniv : ({s0North} : Set (S[1])) ∪ {s0South} = univ := by
    ext x
    simp only [mem_union,mem_singleton_iff,mem_univ,iff_true]
    exact s0_cases x
  have hdisj : Disjoint ({s0North} : Set (S[1])) {s0South} :=
    disjoint_singleton.mpr s0North_ne_s0South
  have hsum : μ {s0North} + μ {s0South} = 1 := by
    rw [← measure_union hdisj (measurableSet_singleton _),huniv,measure_univ]
  have hsumR := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),ENNReal.toReal_one,
    ← hmass] at hsumR
  have hhalf : (μ {s0North}).toReal = 1/2 := by linarith
  have hi : Integrable g μ := hg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  calc
    _ = ∫ x in ({s0North} : Set (S[1])) ∪ {s0South}, g x ∂μ := by rw [huniv,setIntegral_univ]
    _ = _ := by
      rw [setIntegral_union hdisj (measurableSet_singleton _) hi.integrableOn hi.integrableOn,
        integral_singleton,integral_singleton]
      simp only [Measure.real, ←hmass,hhalf,smul_eq_mul]
      ring

/-- The genuine circle in the first two Euclidean coordinates. -/
def unitCirclePoint (θ : ℝ) : S[2] := polarSphere 1 θ
  ⟨e0 1, by rw [Metric.mem_sphere,dist_zero_right,norm_e0]⟩

theorem continuous_unitCirclePoint : Continuous unitCirclePoint :=
  (continuous_polarSphere 1).comp (continuous_id.prodMk continuous_const)

private theorem unitCirclePoint_reflect (θ : ℝ) :
    polarSphere 1 θ s0South = unitCirclePoint (2 * Real.pi - θ) := by
  apply Subtype.ext
  change joinCoord 1 (Real.cos θ) (Real.sin θ • (-e0 1)) =
    joinCoord 1 (Real.cos (2 * Real.pi - θ)) (Real.sin (2 * Real.pi - θ) • e0 1)
  rw [Real.cos_sub,Real.sin_sub,Real.cos_two_pi,Real.sin_two_pi]
  simp

private theorem unitCirclePoint_period : unitCirclePoint (2 * Real.pi) = unitCirclePoint 0 := by
  apply Subtype.ext
  unfold unitCirclePoint polarSphere polarPoint
  simp

/-- Exact surface integral as normalized ordinary angular integration. -/
theorem integral_uniformCircle {g : S[2] → ℝ} (hg : Continuous g) :
    (∫ x, g x ∂uniformSphere (E (Fin 2))) =
      (∫ θ in 0..2 * Real.pi, g (unitCirclePoint θ)) / (2 * Real.pi) := by
  rw [integral_uniformSphere_polar 0 hg]
  have he : ∀ θ, (∫ y, g (polarSphere 1 θ y) ∂uniformSphere (E (Fin 1))) =
      (g (unitCirclePoint θ) + g (unitCirclePoint (2 * Real.pi - θ))) / 2 := by
    intro θ
    have hθ : Continuous (fun y : S[1] => g (polarSphere 1 θ y)) :=
      hg.comp ((continuous_polarSphere 1).comp (continuous_const.prodMk continuous_id))
    rw [integral_sphere_zero hθ, unitCirclePoint_reflect]
    rfl
  simp_rw [he]
  rw [integral_uniformLatitude 0, wallisIntegral_zero]
  simp only [pow_zero,one_mul]
  have hI : IntervalIntegrable (fun θ => g (unitCirclePoint θ)) volume 0 Real.pi :=
    (hg.comp continuous_unitCirclePoint).intervalIntegrable _ _
  have hJ : IntervalIntegrable (fun θ => g (unitCirclePoint (2 * Real.pi - θ))) volume 0 Real.pi :=
    (hg.comp (continuous_unitCirclePoint.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
  have hswap := intervalIntegral.integral_comp_sub_left
    (f := fun θ => g (unitCirclePoint θ)) (a := 0) (b := Real.pi) (2*Real.pi)
  rw [intervalIntegral.integral_div,intervalIntegral.integral_add hI hJ, hswap]
  have hπ : 2 * Real.pi - Real.pi = Real.pi := by ring
  have hI' : IntervalIntegrable (fun θ => g (unitCirclePoint θ)) volume Real.pi (2*Real.pi) :=
    (hg.comp continuous_unitCirclePoint).intervalIntegrable _ _
  rw [hπ,sub_zero,intervalIntegral.integral_add_adjacent_intervals hI hI']
  ring

/-- Sharp Poincare estimate for smooth restrictions to the actual
unit circle. This is the angular base of the polar induction. -/
theorem uniformCircle_poincare {f : E (Fin 2) → ℝ} (hf : ContDiff ℝ 1 f) :
    (∫ x, (f x.1 - ∫ z : S[2], f z.1 ∂uniformSphere (E (Fin 2))) ^ 2
      ∂uniformSphere (E (Fin 2))) ≤
      ∫ x : S[2], roundGradientSq f x.1 ∂uniformSphere (E (Fin 2)) := by
  let a := ∫ z : S[2], f z.1 ∂uniformSphere (E (Fin 2))
  let g : ℝ → ℝ := fun θ => f (unitCirclePoint θ).1 - a
  have hp : ContDiff ℝ 1 (fun θ => (unitCirclePoint θ).1) := by
    change ContDiff ℝ 1 (fun θ => polarPoint 1 θ (e0 1))
    unfold polarPoint joinCoord
    exact (joinCoordCLM 1).contDiff.comp
      (Real.contDiff_cos.prodMk (Real.contDiff_sin.smul contDiff_const))
  have hg : ContDiff ℝ 1 g := (hf.comp hp).sub contDiff_const
  have hmean : ∫ θ in 0..2 * Real.pi, g θ = 0 := by
    have ha := integral_uniformCircle (g := fun x => f x.1) (hf.continuous.comp continuous_subtype_val)
    have ha' := (eq_div_iff (by positivity : (2 * Real.pi) ≠ 0)).mp ha
    unfold g a
    have hI : IntervalIntegrable (fun θ => f (unitCirclePoint θ).1) volume 0 (2*Real.pi) :=
      (hf.continuous.comp hp.continuous).intervalIntegrable _ _
    have hJ : IntervalIntegrable (fun _ : ℝ => a) volume 0 (2*Real.pi) :=
      continuous_const.intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hI hJ,intervalIntegral.integral_const]
    simp only [sub_zero,smul_eq_mul]
    linarith
  have hperiod : g (2 * Real.pi) = g 0 := by simp [g,unitCirclePoint_period]
  have hW := circle_wirtinger hg hperiod hmean
  have hE : ∀ θ, roundGradientSq f (unitCirclePoint θ).1 = deriv g θ ^ 2 := by
    intro θ
    have he := roundGradientSq_polarPoint 1 hf θ (e0 1) (norm_e0 1)
    have hgd : deriv g θ = deriv (fun t => f (polarPoint 1 t (e0 1))) θ := by
      have hD := ((hf.differentiable (by norm_num) (polarPoint 1 θ (e0 1))).hasFDerivAt).comp_hasDerivAt θ
        (hasDerivAt_polarPoint 1 θ (e0 1))
      exact (hD.sub_const a).deriv.trans hD.deriv.symm
    rw [hgd]
    change roundGradientSq f (polarPoint 1 θ (e0 1)) = _
    rw [he]
    have hz : polarTransverseSq 1 f θ (e0 1) = 0 := by
      rw [polarTransverseSq_eq_quadratic 1 f θ (e0 1) (norm_e0 1)]
      simp [EuclideanSpace.norm_sq_eq,PiLp.inner_apply,e0,Real.norm_eq_abs,sq_abs]
    rw [hz,add_zero]
  have hcontV : Continuous (fun x : S[2] => (f x.1-a)^2) :=
    ((hf.continuous.comp continuous_subtype_val).sub continuous_const).pow 2
  have hcontE : Continuous (fun x : S[2] => roundGradientSq f x.1) :=
    (continuous_roundGradientSq hf).comp continuous_subtype_val
  change (∫ x : S[2], (f x.1-a)^2 ∂uniformSphere (E (Fin 2))) ≤ _
  rw [integral_uniformCircle hcontV, integral_uniformCircle hcontE]
  change (∫ θ in 0..2*Real.pi, g θ ^ 2) / (2*Real.pi) ≤ _
  simp only [hE]
  exact div_le_div_of_nonneg_right hW (by positivity)

end
end TruthMines.Core.Probability.VonMisesFisher
