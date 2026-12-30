/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.SphereMeasure
public import TruthMines.Core.Geometry.SphericalRotationalAverage
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Distribution of the polar latitude on the unit sphere

The polar-angle law is obtained from the existing spherical-cap cone
volume theorem and the canonical normalized Euclidean sphere measure.
This is an identity of measures, not a chosen substitute for the sphere law.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Probability.VonMisesFisher

open Real Set Filter _root_.MeasureTheory
open TruthMines.Core.MeasureTheory.SphereMeasure
open TruthMines.Core.Geometry.SphericalRotationalAverage
open scoped ENNReal Topology Pointwise

noncomputable section

local notation "E" => EuclideanSpace ℝ

/-- The polar angle measured from the first coordinate axis. -/
def sphereLatitude (n : ℕ) (x : Metric.sphere
    (0 : E (Fin (n + 2))) 1) : ℝ := Real.arccos (x.1 0)

theorem continuous_sphereLatitude (n : ℕ) : Continuous (sphereLatitude n) :=
  Real.continuous_arccos.comp ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val)

/-- The normalized latitude measure on [0,π]. -/
def uniformLatitude (n : ℕ) : Measure ℝ :=
  (volume.restrict (Icc (0 : ℝ) Real.pi)).withDensity
    (fun θ => ENNReal.ofReal (Real.sin θ ^ n / wallisIntegral n))

private theorem sphereCone_cap (n : ℕ) (c : ℝ) :
    Ioo (0 : ℝ) 1 •
      ((↑) '' {x : Metric.sphere (0 : E (Fin (n + 2))) 1 | c ≤ x.1 0} :
        Set (E (Fin (n + 2)))) =
      {y : E (Fin (n + 2)) |
        y ∈ Metric.ball 0 1 \ {0} ∧ c ≤ y 0 / ‖y‖} := by
  ext y
  constructor
  · rintro ⟨r,hr,_,⟨x,hx,rfl⟩,rfl⟩
    have hn : ‖x.1‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using x.2
    have hnr : ‖r • x.1‖ = r := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr.1,hn,mul_one]
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [Metric.mem_ball, dist_zero_right, hnr]; exact hr.2
    · simp only [Set.mem_singleton_iff]
      intro h
      rw [h,norm_zero] at hnr
      linarith [hr.1]
    · change c ≤ (r * x.1 0) / ‖r • x.1‖
      rw [hnr, mul_div_cancel_left₀ _ hr.1.ne']
      exact hx
  · rintro ⟨⟨hy,hyn⟩,hyc⟩
    have hy0 : y ≠ 0 := by simpa using hyn
    have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    have hn1 : ‖y‖ < 1 := by simpa only [Metric.mem_ball,dist_zero_right] using hy
    let x : Metric.sphere (0 : E (Fin (n + 2))) 1 :=
      ⟨‖y‖⁻¹ • y, by
        rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']⟩
    have hx : c ≤ x.1 0 := by
      change c ≤ ‖y‖⁻¹ * y 0
      simpa only [div_eq_inv_mul] using hyc
    exact ⟨‖y‖,⟨hn,hn1⟩,x.1,⟨x,hx,rfl⟩,by
      change ‖y‖ • (‖y‖⁻¹ • y) = y
      rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]⟩

private theorem open_puncturedBall_ae (n : ℕ) :
    (Metric.ball (0 : E (Fin (n + 2))) 1 \ {(0 : E (Fin (n + 2)))}) =ᵐ[volume] puncturedUnitBall (n + 2) := by
  have hnull : volume (Metric.sphere (0 : E (Fin (n + 2))) 1) = 0 :=
    Measure.addHaar_sphere_of_ne_zero volume _ one_ne_zero
  have h : ∀ᵐ y : E (Fin (n + 2)) ∂volume,
      y ∉ Metric.sphere (0 : E (Fin (n + 2))) 1 := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using hnull
  filter_upwards [h] with y hy
  simp only [puncturedUnitBall,Set.mem_sdiff,Metric.mem_ball,Metric.mem_closedBall] at *
  rw [Metric.mem_sphere] at hy
  exact propext (and_congr_left fun _ => lt_iff_le_and_ne.trans (and_iff_left hy))

theorem uniformSphere_cap (n : ℕ) {c : ℝ} (hc₀ : -1 < c) (hc₁ : c ≤ 1) :
    (uniformSphere (E (Fin (n + 2))))
      {x : Metric.sphere (0 : E (Fin (n + 2))) 1 | c ≤ x.1 0} =
      ENNReal.ofReal (sphericalCapFrac (n + 2) c) := by
  let μ := (volume : Measure (E (Fin (n + 2)))).toSphere
  let A := {x : Metric.sphere (0 : E (Fin (n + 2))) 1 | c ≤ x.1 0}
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).measurable
  have hcone : volume (Ioo (0 : ℝ) 1 • ((↑) '' A : Set (E (Fin (n + 2))))) =
      ENNReal.ofReal (sphericalCapFrac (n + 2) c) * volume (puncturedUnitBall (n + 2)) := by
    rw [sphereCone_cap]
    have heq : {y : E (Fin (n + 2)) |
        y ∈ Metric.ball 0 1 \ {0} ∧ c ≤ y 0 / ‖y‖} =ᵐ[volume] {y : E (Fin (n + 2)) |
          y ∈ puncturedUnitBall (n + 2) ∧ c ≤ y 0 / ‖y‖} := by
      filter_upwards [open_puncturedBall_ae n] with y hy
      exact propext (and_congr (Iff.of_eq hy) Iff.rfl)
    rw [measure_congr heq]
    exact volume_puncturedUnitBall_north_cap_eq n hc₀ hc₁
  have hμ : μ A = ENNReal.ofReal (sphericalCapFrac (n + 2) c) * μ univ := by
    dsimp [μ]
    rw [Measure.toSphere_apply' _ hA, Measure.toSphere_apply_univ', hcone,
      measure_congr (open_puncturedBall_ae n)]
    ac_rfl
  have hμ₀ : μ univ ≠ 0 := fun h =>
    ((volume : Measure (E (Fin (n + 2)))).toSphere_ne_zero)
      (Measure.measure_univ_eq_zero.mp h)
  change ((μ univ)⁻¹ • μ) A = _
  rw [Measure.smul_apply, smul_eq_mul, hμ, mul_comm (ENNReal.ofReal (sphericalCapFrac (n + 2) c)), ← mul_assoc,
    ENNReal.inv_mul_cancel hμ₀ (measure_ne_top μ _), one_mul]

private theorem uniformLatitude_Iic (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (hb : a ≤ Real.pi) :
    uniformLatitude n (Iic a) = ENNReal.ofReal (sphericalCapTheta n a) := by
  rw [uniformLatitude, withDensity_apply _ measurableSet_Iic,
    Measure.restrict_restrict measurableSet_Iic]
  rw [show Iic a ∩ Icc (0 : ℝ) Real.pi = Icc 0 a by
    ext θ; constructor
    · rintro ⟨h₁,h₂⟩; exact ⟨h₂.1,h₁⟩
    · intro h; exact ⟨h.2,⟨h.1,h.2.trans hb⟩⟩]
  have hcont : Continuous (fun θ => Real.sin θ ^ n / wallisIntegral n) := by fun_prop
  have hint : IntegrableOn (fun θ => Real.sin θ ^ n / wallisIntegral n) (Icc 0 a) :=
    hcont.continuousOn.integrableOn_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [_root_.MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
      sphericalCapTheta, intervalIntegral.integral_div]
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
    exact div_nonneg (pow_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
      hθ.1 (hθ.2.trans hb)) _) (wallisIntegral_pos n).le

/-- Exact polar-angle marginal of the canonical uniform sphere law. -/
theorem map_sphereLatitude_uniformSphere (n : ℕ) :
    (uniformSphere (E (Fin (n + 2)))).map (sphereLatitude n) = uniformLatitude n := by
  apply Measure.ext_of_Iic
  intro a
  rw [Measure.map_apply (continuous_sphereLatitude n).measurable measurableSet_Iic]
  by_cases ha : 0 ≤ a
  · by_cases hb : a < Real.pi
    · have hc₀ : -1 < Real.cos a := by
        have h := Real.cos_lt_cos_of_nonneg_of_le_pi ha le_rfl hb
        simpa using h
      have hc₁ := Real.cos_le_one a
      have hpre : sphereLatitude n ⁻¹' Iic a =
          {x : Metric.sphere (0 : E (Fin (n + 2))) 1 | Real.cos a ≤ x.1 0} := by
        ext x
        have hn : ‖x.1‖ = 1 := by
          simpa only [Metric.mem_sphere, dist_zero_right] using x.2
        have hx := abs_le.mp ((abs_coord_le_norm x.1 0).trans_eq hn)
        change Real.arccos (x.1 0) ≤ a ↔ Real.cos a ≤ x.1 0
        constructor
        · intro h
          rw [← Real.cos_arccos hx.1 hx.2]
          exact Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) hb.le h
        · intro h
          have hh := Real.arccos_le_arccos h
          rwa [Real.arccos_cos ha hb.le] at hh
      rw [hpre,uniformSphere_cap n hc₀ hc₁,uniformLatitude_Iic n ha hb.le,
        sphericalCapTheta_eq_capFrac_cos n ha hb.le]
    · have hπ : Real.pi ≤ a := le_of_not_gt hb
      have hpre : sphereLatitude n ⁻¹' Iic a = univ := by
        ext x
        simp only [Set.mem_preimage,mem_Iic,mem_univ,iff_true,sphereLatitude]
        exact (Real.arccos_le_pi _).trans hπ
      rw [hpre, measure_univ]
      have heq : uniformLatitude n (Iic a) = uniformLatitude n (Iic Real.pi) := by
        unfold uniformLatitude
        rw [withDensity_apply _ measurableSet_Iic,
          withDensity_apply _ measurableSet_Iic,
          Measure.restrict_restrict measurableSet_Iic,
          Measure.restrict_restrict measurableSet_Iic]
        have h₁ : Iic a ∩ Icc (0 : ℝ) Real.pi = Icc 0 Real.pi :=
          inter_eq_right.mpr (fun _ h => h.2.trans hπ)
        have h₂ : Iic Real.pi ∩ Icc (0 : ℝ) Real.pi = Icc 0 Real.pi :=
          inter_eq_right.mpr (fun _ h => h.2)
        rw [h₁,h₂]
      rw [heq,uniformLatitude_Iic n Real.pi_pos.le le_rfl,sphericalCapTheta_pi,ENNReal.ofReal_one]
  · have hpre : sphereLatitude n ⁻¹' Iic a = ∅ := by
      ext x
      simp only [Set.mem_preimage,mem_Iic,mem_empty_iff_false,iff_false,sphereLatitude]
      linarith [Real.arccos_nonneg (x.1 0), not_le.mp ha]
    rw [hpre,measure_empty,uniformLatitude, withDensity_apply _ measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic]
    have heq : Iic a ∩ Icc (0 : ℝ) Real.pi = ∅ := by
      ext t; simp only [mem_inter_iff,mem_Iic,mem_Icc,mem_empty_iff_false,iff_false]
      intro h; linarith [h.1,h.2.1,not_le.mp ha]
    rw [heq,Measure.restrict_empty,lintegral_zero_measure]

end
end TruthMines.Core.Probability.VonMisesFisher
