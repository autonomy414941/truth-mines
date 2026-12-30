module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonHeatBath.RadialLaw
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TruthMines.Core.MeasureTheory.SphereMeasure

/-!
# The independent, uniform angular sample in Creutz's heat bath

Bazavov–Berg, hep-lat/0503006, Eq. (6). We use the established quaternion
unit-ball parametrization of actual SU(2) Haar and Mathlib's Euclidean polar
measure. The full rotated law is the pushforward of independent angular
and axial samples, not merely its trace marginal.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory Set Filter SU2WilsonBessel ProbabilityTheory
open scoped ENNReal Matrix MeasureTheory ProbabilityTheory

local notation "E₃" => EuclideanSpace ℝ (Fin 3)
local notation "S₂" => Metric.sphere (0 : E₃) 1
local notation "R₊" => Ioi (0 : ℝ)

/-- Normalized Euclidean surface measure on the unit two-sphere, the
independent angular draw of the Creutz construction. -/
noncomputable def creutzAngularMeasure : Measure S₂ :=
  TruthMines.Core.MeasureTheory.SphereMeasure.uniformSphere E₃

private theorem area_ne_zero : (volume : Measure E₃).toSphere univ ≠ 0 := by
  exact fun h => (volume : Measure E₃).toSphere_ne_zero (Measure.measure_univ_eq_zero.mp h)

instance instIsProbabilityMeasureCreutzAngular : IsProbabilityMeasure creutzAngularMeasure :=
  inferInstanceAs (IsProbabilityMeasure
    (TruthMines.Core.MeasureTheory.SphereMeasure.uniformSphere E₃))

private noncomputable def radiusWeight (K r : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((4 / Real.pi ^ 2) * Real.sqrt (1 - r ^ 2) *
    Real.exp (K * (1 - 2 * r ^ 2)) / stapleNormalizer K (1 : Matrix (Fin 2) (Fin 2) ℂ))

private theorem radiusWeight_measurable (K : ℝ) : Measurable (radiusWeight K) := by
  unfold radiusWeight
  fun_prop

private theorem radiusWeight_eq_zero {K r : ℝ} (hr : 1 ≤ r) : radiusWeight K r = 0 := by
  have h : 1 - r ^ 2 ≤ 0 := by nlinarith
  simp [radiusWeight, Real.sqrt_eq_zero_of_nonpos h]

private noncomputable def radiusLaw (K : ℝ) : Measure R₊ :=
  ((volume : Measure E₃).toSphere univ) •
    (Measure.volumeIoiPow 2).withDensity (fun r : R₊ => radiusWeight K r.1)

private instance (K : ℝ) : SFinite (radiusLaw K) := by
  unfold radiusLaw
  infer_instance

private theorem radiusLaw_lt_one (K : ℝ) : ∀ᵐ r ∂radiusLaw K, r.1 < 1 := by
  rw [ae_iff]
  change radiusLaw K ({r : R₊ | r.1 < 1}ᶜ) = 0
  have hs : MeasurableSet ({r : R₊ | r.1 < 1}ᶜ) :=
    (measurableSet_lt measurable_subtype_coe measurable_const).compl
  unfold radiusLaw
  rw [Measure.smul_apply, withDensity_apply _ hs]
  rw [setLIntegral_congr_fun hs
      (g := fun _ => 0) (fun r hr => radiusWeight_eq_zero (le_of_not_gt hr)), lintegral_zero]
  simp

private theorem radiusNorm (s : S₂) (r : R₊) : ‖r.1 • (s : E₃)‖ = r.1 := by
  have hs : ‖(s : E₃)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using s.2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos r.2, hs, mul_one]

/-- The polar factorization on the actual Euclidean unit-ball model.
The radius is positive and smaller than one almost surely. -/
private theorem polarBallLaw (K : ℝ) :
    Measure.map (fun z : S₂ × R₊ => z.2.1 • (z.1 : E₃))
      (creutzAngularMeasure.prod (radiusLaw K)) =
    (volume : Measure E₃).withDensity (fun x => radiusWeight K ‖x‖) := by
  let A := (volume : Measure E₃).toSphere univ
  let m := (volume : Measure E₃).toSphere.prod (Measure.volumeIoiPow 2)
  let θ : S₂ × R₊ → E₃ := fun z => z.2.1 • (z.1 : E₃)
  have hθ : Measurable θ := by dsimp [θ]; fun_prop
  have hrad : Measurable (fun r : R₊ => radiusWeight K r.1) :=
    (radiusWeight_measurable K).comp measurable_subtype_coe
  have hnorm : Measurable (fun x : E₃ => radiusWeight K ‖x‖) :=
    (radiusWeight_measurable K).comp continuous_norm.measurable
  have hp : Measure.map (homeomorphUnitSphereProd E₃)
      ((volume : Measure E₃).comap (Subtype.val : ({0}ᶜ : Set E₃) → E₃)) = m := by
    simpa [m] using (volume : Measure E₃).measurePreserving_homeomorphUnitSphereProd.map_eq
  have hm : Measure.map θ m = (volume : Measure E₃) := by
    rw [← hp, Measure.map_map hθ (homeomorphUnitSphereProd E₃).measurable]
    have he : θ ∘ homeomorphUnitSphereProd E₃ =
        (Subtype.val : ({0}ᶜ : Set E₃) → E₃) := by
      funext x
      change ((homeomorphUnitSphereProd E₃).symm (homeomorphUnitSphereProd E₃ x)).1 = x.1
      rw [Homeomorph.symm_apply_apply]
    rw [he, map_comap_subtype_coe (measurableSet_singleton _).compl, restrict_compl_singleton]
  have hprod : creutzAngularMeasure.prod (radiusLaw K) =
      m.withDensity ((fun x : E₃ => radiusWeight K ‖x‖) ∘ θ) := by
    change (A⁻¹ • (volume : Measure E₃).toSphere).prod
      (A • (Measure.volumeIoiPow 2).withDensity (fun r : R₊ => radiusWeight K r.1)) = _
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ENNReal.inv_mul_cancel area_ne_zero (measure_ne_top _ _), one_smul,
      prod_withDensity_right hrad]
    congr 1
    funext z
    simp only [Function.comp_apply, θ, radiusNorm]
  rw [hprod, (measurePreserving_withDensity_pullback
    (show MeasurePreserving θ m volume from ⟨hθ, hm⟩) hnorm).map_eq]

private theorem centeredPolarMeasure (K : ℝ) :
    Measure.map (fun z : S₂ × R₊ => (su2OfUnitBall (z.2.1 • (z.1 : E₃))) ^ 2)
      (creutzAngularMeasure.prod (radiusLaw K)) =
    (sunHaar 2).withDensity (fun g => ENNReal.ofReal
      (Real.exp (K * halfTrace g) / stapleNormalizer K (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  let q : E₃ → SUN 2 := fun x => (su2OfUnitBall x) ^ 2
  let w : SUN 2 → ℝ≥0∞ := fun g => ENNReal.ofReal
    (Real.exp (K * halfTrace g) / stapleNormalizer K (1 : Matrix (Fin 2) (Fin 2) ℂ))
  let d : E₃ → ℝ≥0∞ := fun x => ENNReal.ofReal ((4 / Real.pi ^ 2) * Real.sqrt (1 - ‖x‖ ^ 2))
  let θ : S₂ × R₊ → E₃ := fun z => z.2.1 • (z.1 : E₃)
  have hq : Measurable q := measurable_su2OfUnitBall.pow_const _
  have hw : Measurable w := by
    dsimp only [w]
    exact ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp
      (continuous_const.mul continuous_halfTrace)).div_const _).measurable
  have hd : Measurable d := by dsimp [d]; fun_prop
  have hθ : Measurable θ := by dsimp [θ]; fun_prop
  rw [show (fun z : S₂ × R₊ => (su2OfUnitBall (z.2.1 • (z.1 : E₃))) ^ 2) = q ∘ θ from rfl,
    ← Measure.map_map hq hθ, polarBallLaw]
  have he : (volume : Measure E₃).withDensity (fun x => radiusWeight K ‖x‖) =
      su2UnitBallMeasure.withDensity (w ∘ q) := by
    unfold su2UnitBallMeasure
    change _ = (((volume : Measure E₃).restrict (Metric.ball 0 1)).withDensity d).withDensity (w ∘ q)
    rw [← withDensity_mul _ hd (hw.comp hq), ← withDensity_indicator measurableSet_ball]
    congr 1
    funext x
    by_cases hx : x ∈ Metric.ball (0 : E₃) 1
    · rw [Set.indicator_of_mem hx]
      have ht : halfTrace (q x) = 1 - 2 * ‖x‖ ^ 2 := by
        have h := (su2GeodesicMidpoint_sq_su2OfUnitBall hx).2
        unfold q halfTrace
        linarith
      simp only [Pi.mul_apply, Function.comp_apply, d, w, ht, radiusWeight]
      rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ (4 / Real.pi ^ 2) * Real.sqrt (1 - ‖x‖ ^ 2))]
      congr 1
      ring
    · rw [Set.indicator_of_notMem hx, radiusWeight_eq_zero]
      simpa [Metric.mem_ball, dist_zero_right, not_lt] using hx
  rw [he, (measurePreserving_withDensity_pullback
    (show MeasurePreserving q su2UnitBallMeasure (sunHaar 2) from
      ⟨hq, sunHaar_two_eq_map_sq_su2OfUnitBall.symm⟩) hw).map_eq]

/-- Creutz's full independent polar sampling law. The sphere sample is
uniform, while the positive radius is the square-root half-angle coordinate.
Right translation returns the link's prescribed polar centre. -/
private theorem su2_vmf_angular_radial_measure (K : ℝ) (V : SUN 2) :
    Measure.map (fun z : S₂ × R₊ => (su2OfUnitBall (z.2.1 • (z.1 : E₃))) ^ 2 * V)
      (creutzAngularMeasure.prod (radiusLaw K)) =
    (sunHaar 2).withDensity (fun g => ENNReal.ofReal
      (Real.exp (K * halfTrace (g * V⁻¹)) / stapleNormalizer K (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  let q : S₂ × R₊ → SUN 2 := fun z => (su2OfUnitBall (z.2.1 • (z.1 : E₃))) ^ 2
  let f : SUN 2 → SUN 2 := fun g => g * V
  let w : SUN 2 → ℝ≥0∞ := fun g => ENNReal.ofReal
    (Real.exp (K * halfTrace (g * V⁻¹)) / stapleNormalizer K (1 : Matrix (Fin 2) (Fin 2) ℂ))
  have hq : Measurable q := (measurable_su2OfUnitBall.pow_const _).comp (by fun_prop)
  have hf : Measurable f := (continuous_mul_const _).measurable
  have hw : Measurable w :=
    ENNReal.measurable_ofReal.comp ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_halfTrace.comp (continuous_mul_const _)))).div_const _).measurable
  change Measure.map (f ∘ q) _ = (sunHaar 2).withDensity w
  rw [← Measure.map_map hf hq, centeredPolarMeasure]
  have he : (fun g : SUN 2 => ENNReal.ofReal
      (Real.exp (K * halfTrace g) / stapleNormalizer K (1 : Matrix (Fin 2) (Fin 2) ℂ))) =
      w ∘ f := by
    funext g
    simp [w, f, mul_assoc]
  rw [he, (measurePreserving_withDensity_pullback
    (measurePreserving_mul_right (sunHaar 2) V) hw).map_eq]

private theorem radiusLaw_push_axial (K : ℝ) :
    Measure.map (fun r : R₊ => 1 - 2 * r.1 ^ 2) (radiusLaw K) =
      creutzAxialMeasure K := by
  let q : S₂ × R₊ → SUN 2 := fun z => (su2OfUnitBall (z.2.1 • (z.1 : E₃))) ^ 2
  let a : R₊ → ℝ := fun r => 1 - 2 * r.1 ^ 2
  let μ := creutzAngularMeasure.prod (radiusLaw K)
  have hq : Measurable q := (measurable_su2OfUnitBall.pow_const _).comp (by fun_prop)
  have ha : Measurable a := by dsimp [a]; fun_prop
  have he : Measure.map q μ =
      (sunHaar 2).withDensity (fun g => ENNReal.ofReal
        (Real.exp (K * halfTrace g) / stapleNormalizer K (1 : Matrix (Fin 2) (Fin 2) ℂ))) :=
    centeredPolarMeasure K
  have hν := congrArg (Measure.map halfTrace) he
  rw [Measure.map_map continuous_halfTrace.measurable hq] at hν
  have hax := su2_vmf_axial_measure K (1 : SUN 2)
  simp only [inv_one, mul_one] at hax
  have hr : ∀ᵐ z ∂μ, z.2.1 < 1 := by
    have hs : MeasurableSet {z : S₂ × R₊ | z.2.1 < 1} :=
      measurableSet_lt (measurable_subtype_coe.comp measurable_snd) measurable_const
    exact (Measure.ae_prod_iff_ae_ae hs).2 (Eventually.of_forall fun _ => radiusLaw_lt_one K)
  have hAE : halfTrace ∘ q =ᵐ[μ] a ∘ Prod.snd := by
    filter_upwards [hr] with z hz
    have hball : z.2.1 • (z.1 : E₃) ∈ Metric.ball (0 : E₃) 1 := by
      rw [Metric.mem_ball, dist_zero_right, radiusNorm]
      exact hz
    have h := (su2GeodesicMidpoint_sq_su2OfUnitBall hball).2
    unfold halfTrace at *
    change ((q z).1.trace.re) / 2 = a z.2
    dsimp only [q, a]
    rw [radiusNorm] at h
    linarith
  rw [Measure.map_congr hAE, ← Measure.map_map ha measurable_snd] at hν
  have hS : Measure.map Prod.snd μ = radiusLaw K := by
    simp [μ]
  rw [hS, hax] at hν
  exact hν

/-- The independent samples in Eq. (6) of Bazavov–Berg: a uniform point
on the actual Euclidean unit sphere and the exactly normalized axial
density on [-1,1]. Their product probability, mapped by the native
quaternion parametrization, is precisely the centred and rotated
SU(2) heat-bath law. -/
theorem su2_vmf_independent_angular_axial_measure (K : ℝ) (V : SUN 2) :
    Measure.map (fun z : S₂ × ℝ =>
      (su2OfUnitBall (Real.sqrt ((1 - z.2) / 2) • (z.1 : E₃))) ^ 2 * V)
      (creutzAngularMeasure.prod (creutzAxialMeasure K)) =
      (sunHaar 2).withDensity (fun g => ENNReal.ofReal
        (Real.exp (K * halfTrace (g * V⁻¹)) / stapleNormalizer K (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  let F : S₂ × ℝ → SUN 2 := fun z =>
    (su2OfUnitBall (Real.sqrt ((1 - z.2) / 2) • (z.1 : E₃))) ^ 2 * V
  let a : R₊ → ℝ := fun r => 1 - 2 * r.1 ^ 2
  have ha : Measurable a := by dsimp [a]; fun_prop
  have hF : Measurable F :=
    ((measurable_su2OfUnitBall.pow_const _).comp (by fun_prop)).mul_const V
  have hprod := Measure.map_prod_map creutzAngularMeasure (radiusLaw K)
    (measurable_id : Measurable (id : S₂ → S₂)) ha
  rw [Measure.map_id] at hprod
  rw [← radiusLaw_push_axial K, hprod, Measure.map_map hF (measurable_id.prodMap ha)]
  have hcomp : F ∘ Prod.map id a = fun z : S₂ × R₊ =>
      (su2OfUnitBall (z.2.1 • (z.1 : E₃))) ^ 2 * V := by
    funext z
    have hroot : Real.sqrt ((1 - a z.2) / 2) = z.2.1 := by
      dsimp [a]
      rw [show (1 - (1 - 2 * z.2.1 ^ 2)) / 2 = z.2.1 ^ 2 by ring,
        Real.sqrt_sq z.2.2.le]
    change (su2OfUnitBall (Real.sqrt ((1 - a z.2) / 2) • (z.1 : E₃))) ^ 2 * V = _
    rw [hroot]
  change Measure.map (F ∘ Prod.map id a) _ = _
  rw [hcomp]
  exact su2_vmf_angular_radial_measure K V

/-- The actual Wilson singleton block heat-bath link marginal is implemented by two
independent random samples, the uniform angular and explicitly Bessel-
normalized axial laws, with exterior-measurable scale and centre. -/
theorem su2_singleton_blockHeatBathMeasure_independent_samples {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hge2 : ∀ μ, 2 ≤ L μ)
    (β : ℝ) (e : Link4D L) (U : GaugeConfig 2 L) :
    let K := β * su2StapleScale U e
    Measure.map (fun X : GaugeConfig 2 L => X e) (blockHeatBathMeasure 2 β {e} U) =
    Measure.map (fun z : S₂ × ℝ =>
      (su2OfUnitBall (Real.sqrt ((1 - z.2) / 2) • (z.1 : E₃))) ^ 2 * (su2StapleDirection U e)⁻¹)
      (creutzAngularMeasure.prod (creutzAxialMeasure K)) := by
  intro K
  rw [su2_singleton_blockHeatBathMeasure_eq_vmf hge2]
  have hZ := su2_vmf_normalizer K (su2StapleDirection U e)⁻¹
  simp only [inv_inv] at hZ
  rw [hZ]
  symm
  simpa only [inv_inv] using su2_vmf_independent_angular_axial_measure K (su2StapleDirection U e)⁻¹

/-- The native quaternion reconstruction of a centred independent Creutz
sample, using the existing open unit-ball Haar parametrization and its
exact endpoint value -I at u = -1. The axial law has no atom there. -/
noncomputable def creutzSample (n : S₂) (u : ℝ) : SUN 2 :=
  if u = -1 then su2NegOne else
    (su2OfUnitBall (Real.sqrt ((1 - u) / 2) • (n : E₃))) ^ 2

theorem measurable_creutzSample : Measurable (fun z : S₂ × ℝ => creutzSample z.1 z.2) := by
  have hs : MeasurableSet {z : S₂ × ℝ | z.2 = -1} := measurable_snd (measurableSet_singleton _)
  exact Measurable.ite hs measurable_const
    ((measurable_su2OfUnitBall.pow_const _).comp (by fun_prop))


/-- On the whole interval [-1,1], this is exactly the conventional
quaternion formula (Gattringer–Lang Eq. (4.24)): scalar part u and
imaginary vector part sqrt(1-u²) n. The endpoint u = -1 is -I. -/
theorem creutzSample_entries (n : S₂) {u : ℝ} (hu₀ : -1 ≤ u) (hu₁ : u ≤ 1) :
    (creutzSample n u).1 =
      !![((u : ℂ) + Complex.I * (↑(Real.sqrt (1 - u ^ 2) * (n : E₃).ofLp 2) : ℂ)),
          (↑(Real.sqrt (1 - u ^ 2) * (n : E₃).ofLp 1) : ℂ) +
            Complex.I * (↑(Real.sqrt (1 - u ^ 2) * (n : E₃).ofLp 0) : ℂ);
         -(↑(Real.sqrt (1 - u ^ 2) * (n : E₃).ofLp 1) : ℂ) +
            Complex.I * (↑(Real.sqrt (1 - u ^ 2) * (n : E₃).ofLp 0) : ℂ),
          (u : ℂ) - Complex.I * (↑(Real.sqrt (1 - u ^ 2) * (n : E₃).ofLp 2) : ℂ)] := by
  by_cases hneg : u = -1
  · subst u
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [creutzSample, su2NegOne, Matrix.one_apply]
  have hu₀' : -1 < u := lt_of_le_of_ne hu₀ (Ne.symm hneg)
  let r := Real.sqrt ((1 - u) / 2)
  let x : E₃ := r • (n : E₃)
  let a := Real.sqrt (1 - ‖x‖ ^ 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = (1 - u) / 2 := Real.sq_sqrt (by linarith)
  have hs : ‖(n : E₃)‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using n.2
  have hxnorm : ‖x‖ = r := by
    dsimp [x]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hs, mul_one]
  have hx : ‖x‖ < 1 := by rw [hxnorm]; nlinarith
  have ha2 : a ^ 2 = 1 - ‖x‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg x])
  have hxsum : (x.ofLp 0) ^ 2 + (x.ofLp 1) ^ 2 + (x.ofLp 2) ^ 2 = ‖x‖ ^ 2 := by
    rw [TruthMines.Core.MeasureTheory.OrthogonalHaar.norm_sq_eq_sum, Fin.sum_univ_three]
  have hval : (su2OfUnitBall x).1 =
      !![(a : ℂ) + Complex.I * (x.ofLp 2 : ℂ), (x.ofLp 1 : ℂ) + Complex.I * (x.ofLp 0 : ℂ);
        -(x.ofLp 1 : ℂ) + Complex.I * (x.ofLp 0 : ℂ), (a : ℂ) - Complex.I * (x.ofLp 2 : ℂ)] := by
    unfold su2OfUnitBall
    rw [dite_eq_left hx]
  have hsq : ((su2OfUnitBall x)^2).1 =
      !![((2 * a ^ 2 - 1 : ℝ) : ℂ) + Complex.I * ((2 * a * x.ofLp 2 : ℝ) : ℂ),
        ((2 * a * x.ofLp 1 : ℝ) : ℂ) + Complex.I * ((2 * a * x.ofLp 0 : ℝ) : ℂ);
        -((2 * a * x.ofLp 1 : ℝ) : ℂ) + Complex.I * ((2 * a * x.ofLp 0 : ℝ) : ℂ),
        ((2 * a ^ 2 - 1 : ℝ) : ℂ) - Complex.I * ((2 * a * x.ofLp 2 : ℝ) : ℂ)] := by
    rw [sq]
    change (su2OfUnitBall x).1 * (su2OfUnitBall x).1 = _
    rw [hval]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
      apply Complex.ext <;> simp [sq] <;> nlinarith [hxsum, ha2]
  have hscalar : 2 * a ^ 2 - 1 = u := by rw [ha2, hxnorm, hr2]; ring
  have hrad : 2 * a * r = Real.sqrt (1 - u ^ 2) := by
    have hnonneg : 0 ≤ 2 * a * r := mul_nonneg (by dsimp [a]; positivity) hr
    rw [← Real.sqrt_sq hnonneg]
    congr 1
    calc
      (2 * a * r)^2 = 4 * a^2 * r^2 := by ring
      _ = 1 - u^2 := by rw [ha2, hxnorm, hr2]; ring
  have hvector (i : Fin 3) : 2 * a * x.ofLp i = Real.sqrt (1 - u^2) * (n : E₃).ofLp i := by
    change 2 * a * (r * (n : E₃).ofLp i) = _
    rw [← mul_assoc, hrad]
  rw [creutzSample, ite_eq_right hneg]
  change ((su2OfUnitBall x)^2).1 = _
  rw [hsq, hscalar, hvector, hvector, hvector]

/-- Complete configuration-valued equality for the actual Wilson singleton
transition. Draw the direction and axial coordinate independently; rotate
by the exterior-dependent centre and replace only the selected link. -/
theorem su2_singleton_blockHeatBathMeasure_full_samples {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hge2 : ∀ μ, 2 ≤ L μ)
    (β : ℝ) (e : Link4D L) (U : GaugeConfig 2 L) :
    let K := β * su2StapleScale U e
    blockHeatBathMeasure 2 β {e} U =
      Measure.map (fun z : S₂ × ℝ => Function.update U e
        (creutzSample z.1 z.2 * (su2StapleDirection U e)⁻¹))
        (creutzAngularMeasure.prod (creutzAxialMeasure K)) := by
  intro K
  have h := su2_singleton_blockHeatBathMeasure_independent_samples hge2 β e U
  rw [← map_update_singleton_blockHeatBathMeasure β e U, h]
  let μ := creutzAngularMeasure.prod (creutzAxialMeasure K)
  let V := (su2StapleDirection U e)⁻¹
  have hn : ∀ᵐ u ∂creutzAxialMeasure K, u ≠ -1 := by
    rw [ae_iff]
    simp [creutzAxialMeasure]
  have hp : ∀ᵐ z ∂μ, z.2 ≠ -1 :=
    (Measure.ae_prod_iff_ae_ae
      ((measurable_snd (measurableSet_singleton (-1 : ℝ))).compl)).2
      (Eventually.of_forall fun _ => hn)
  have hc : (fun z : S₂ × ℝ => (su2OfUnitBall (Real.sqrt ((1 - z.2) / 2) • (z.1 : E₃))) ^ 2 * V) =ᵐ[μ]
      fun z => creutzSample z.1 z.2 * V := by
    filter_upwards [hp] with z hz
    simp only [creutzSample, ite_eq_right hz]
  change Measure.map (Function.update U e)
    (Measure.map (fun z : S₂ × ℝ => (su2OfUnitBall (Real.sqrt ((1 - z.2) / 2) • (z.1 : E₃))) ^ 2 * V) μ) = _
  rw [Measure.map_congr hc]
  change Measure.map (Function.update U e)
    (Measure.map (fun z : S₂ × ℝ => creutzSample z.1 z.2 * (su2StapleDirection U e)⁻¹)
      (creutzAngularMeasure.prod (creutzAxialMeasure K))) = _
  rw [Measure.map_map (measurable_update U (a := e)) (measurable_creutzSample.mul_const _)]
  rfl

/-- The explicit two-sample transition law is measurable in exactly the
exterior sigma-algebra, as is the native block heat bath. -/
theorem measurable_exterior_creutz_full_samples {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hge2 : ∀ μ, 2 ≤ L μ) (β : ℝ) (e : Link4D L) :
    Measurable[cylinderEvents (({e} : Finset (Link4D L)) : Set (Link4D L))ᶜ]
      (fun U : GaugeConfig 2 L => Measure.map (fun z : S₂ × ℝ => Function.update U e
        (creutzSample z.1 z.2 * (su2StapleDirection U e)⁻¹))
        (creutzAngularMeasure.prod (creutzAxialMeasure (β * su2StapleScale U e)))) := by
  have h : (fun U : GaugeConfig 2 L => Measure.map (fun z : S₂ × ℝ => Function.update U e
        (creutzSample z.1 z.2 * (su2StapleDirection U e)⁻¹))
        (creutzAngularMeasure.prod (creutzAxialMeasure (β * su2StapleScale U e)))) =
      blockHeatBathMeasure 2 β {e} :=
    funext fun U => (su2_singleton_blockHeatBathMeasure_full_samples hge2 β e U).symm
  rw [h]
  exact measurable_exterior_blockHeatBathMeasure 2 β {e}

/-- The actual conditional Wilson probability of any configuration event
is the independent Creutz two-sample probability given the exterior. -/
theorem wilsonMeasure_condExp_singleton_full_samples {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hge2 : ∀ μ, 2 ≤ L μ)
    (β : ℝ) (e : Link4D L) {A : Set (GaugeConfig 2 L)} (hA : MeasurableSet A) :
    (wilsonMeasure 2 L β)[A.indicator (fun _ => (1 : ℝ)) |
      cylinderEvents (({e} : Finset (Link4D L)) : Set (Link4D L))ᶜ] =ᵐ[wilsonMeasure 2 L β]
    fun U => (Measure.map (fun z : S₂ × ℝ => Function.update U e
      (creutzSample z.1 z.2 * (su2StapleDirection U e)⁻¹))
      (creutzAngularMeasure.prod (creutzAxialMeasure (β * su2StapleScale U e)))).real A := by
  filter_upwards [wilsonMeasure_condExp_block 2 β {e} hA] with U hU
  change _ = _ at hU
  rw [hU]
  change (blockHeatBathMeasure 2 β {e} U).real A = _
  rw [su2_singleton_blockHeatBathMeasure_full_samples hge2]

end TruthMines.Core.MeasureTheory.GaugeTheory
