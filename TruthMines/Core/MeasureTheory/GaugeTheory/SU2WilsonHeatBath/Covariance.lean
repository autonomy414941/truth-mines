module

public import TruthMines.Core.Probability.VonMisesFisherBessel
public import Mathlib.Probability.Moments.Tilted
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonHeatBath.RadialLaw
public import TruthMines.Core.MeasureTheory.GaugeTheory.SU2WilsonBessel.CharacterExpansion

/-!
# Exact von Mises–Fisher covariance for SU(2) staples

The genuine normalized Wilson single-link law is an exponential tilt of compact
Haar measure. Its covariance is the Hessian of the logarithmic normalizer, with
the axial and transverse coefficients of the von Mises–Fisher model.
See Hornik and Grün, J. Stat. Planning and Inference 143 (2013), §2.2–2.3, p. 996.
The scalar logarithmic moment generating function and its derivatives are the
native probability-theory definitions.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory

open _root_.MeasureTheory ProbabilityTheory Filter Set Finset Matrix SU2WilsonBessel
open scoped BigOperators Matrix Topology ProbabilityTheory

/-- The true vMF probability measure on SU(2) with tilt direction V and real
parameter t, using the existing exponential tilting construction. V is its
mode for t>0, the antipodal mode holds for t<0, and t=0 is uniform. -/
noncomputable def su2VmfMeasure (t : ℝ) (V : SUN 2) : Measure (SUN 2) :=
  (sunHaar 2).tilted (fun g => t * halfTrace (g * V⁻¹))

private theorem continuous_vmfExponent (t : ℝ) (V : SUN 2) :
    Continuous (fun g : SUN 2 => t * halfTrace (g * V⁻¹)) :=
  continuous_const.mul (continuous_halfTrace.comp (continuous_id.mul continuous_const))

instance su2VmfMeasure.isProbabilityMeasure (t : ℝ) (V : SUN 2) :
    IsProbabilityMeasure (su2VmfMeasure t V) :=
  isProbabilityMeasure_tilted
    ((Real.continuous_exp.comp (continuous_vmfExponent t V)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))

/-- The actual one-link conditional distribution, in canonical vMF notation.
The tilt direction is the inverse of the normalized staple; it is the
mode at positive concentration. -/
theorem su2_singleton_blockHeatBathMeasure_eq_tilted {L : Fin 4 → ℕ}
    [∀ μ, NeZero (L μ)] (hge2 : ∀ μ, 2 ≤ L μ) (β : ℝ)
    (e : Link4D L) (U : GaugeConfig 2 L) :
    Measure.map (fun X : GaugeConfig 2 L => X e) (blockHeatBathMeasure 2 β {e} U) =
      su2VmfMeasure (β * su2StapleScale U e) (su2StapleDirection U e)⁻¹ := by
  rw [su2_singleton_blockHeatBathMeasure_eq_vmf hge2]
  simp only [su2VmfMeasure, Measure.tilted, inv_inv]

/-- A genuine linear observable of a link, with an arbitrary complex matrix
staple. It is the exponent per unit coupling in `stapleWeight`. -/
noncomputable def su2StapleObservable (A : Matrix (Fin 2) (Fin 2) ℂ) (g : SUN 2) : ℝ :=
  (g.1 * A).trace.re / 2

theorem continuous_su2StapleObservable (A : Matrix (Fin 2) (Fin 2) ℂ) :
    Continuous (su2StapleObservable A) := by
  unfold su2StapleObservable
  exact (Complex.continuous_re.comp
    ((continuous_subtype_val.mul continuous_const : Continuous fun g : SUN 2 =>
      g.1 * A).matrix_trace)).div_const _

@[simp] theorem su2StapleObservable_one : su2StapleObservable 1 = halfTrace := by
  funext g
  simp [su2StapleObservable, halfTrace]

private theorem mem_exp_interior_of_continuous (μ : Measure (SUN 2))
    [IsFiniteMeasure μ] {f : SUN 2 → ℝ} (hf : Continuous f) (t : ℝ) :
    t ∈ interior (integrableExpSet f μ) := by
  have he : integrableExpSet f μ = Set.univ := by
    ext b
    simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact (Real.continuous_exp.comp (continuous_const.mul hf)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [he, interior_univ]
  exact Set.mem_univ _

/-- The axial mean is exactly the spin-1/2 (fundamental) normalized Wilson coefficient,
including zero and negative concentration. -/
theorem deriv_cgf_halfTrace_eq_wilsonNormalizedCoeff (t : ℝ) :
    deriv (cgf halfTrace (sunHaar 2)) t = wilsonNormalizedCoeff 1 t := by
  have ht := mem_exp_interior_of_continuous (sunHaar 2) continuous_halfTrace t
  let Z := mgf halfTrace (sunHaar 2) t
  let M := ∫ g : SUN 2, halfTrace g * Real.exp (t * halfTrace g) ∂(sunHaar 2)
  have hZ : 0 < Z := by
    change 0 < ∫ g : SUN 2, Real.exp (t * halfTrace g) ∂(sunHaar 2)
    rw [← stapleNormalizer_su2_one]
    exact stapleNormalizer_pos _ _
  have h0 : wilsonCharacterCoeff 0 t = Real.exp (-t) * Z := by
    unfold wilsonCharacterCoeff Z mgf
    rw [← integral_const_mul]
    congr 1
    funext g
    simp only [spinCharacter_zero, mul_one, wilsonPlaquetteKernel]
    rw [show -t * (1 - halfTrace g) = -t + t * halfTrace g by ring, Real.exp_add]
  have h1 : wilsonCharacterCoeff 1 t = (2 * Real.exp (-t)) * M := by
    unfold wilsonCharacterCoeff M
    rw [← integral_const_mul]
    congr 1
    funext g
    rw [spinCharacter_one, wilsonPlaquetteKernel,
      show -t * (1 - halfTrace g) = -t + t * halfTrace g by ring, Real.exp_add]
    unfold halfTrace
    ring
  rw [deriv_cgf ht, wilsonNormalizedCoeff, h0, h1]
  change M / Z = (2 * Real.exp (-t) * M) / (2 * (Real.exp (-t) * Z))
  field_simp [hZ.ne', (Real.exp_pos (-t)).ne']

private theorem stapleObservable_add_smul (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (a b : ℝ) (g : SUN 2) :
    su2StapleObservable ((a : ℂ) • A + (b : ℂ) • B) g =
      a * su2StapleObservable A g + b * su2StapleObservable B g := by
  unfold su2StapleObservable
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul]
  simp only [Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- The determinant of a quaternionic matrix is its squared Euclidean
quaternion norm. In particular the bilinear polarization in the covariance
identity below is the ordinary real inner product on the four coordinates. -/
theorem su2_quaternionic_det_re (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h11 : A 1 1 = star (A 0 0)) (h10 : A 1 0 = -star (A 0 1)) :
    A.det.re = ‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2 := by
  rw [Matrix.det_fin_two, h11, h10, mul_neg, sub_neg_eq_add]
  simp only [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.add_re, Complex.ofReal_re]


open TruthMines.Core.Probability.VonMisesFisher
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "S₃" => Metric.sphere (0 : E₄) 1

/-- The real vector of the linear trace functional on the actual quaternionic
coordinates. In the fixed convention, its spatial coordinates are negated
relative to the matrix quaternion itself. -/
noncomputable def su2StapleVector (A : Matrix (Fin 2) (Fin 2) ℂ) : E₄ :=
  WithLp.toLp 2 ![(A 0 0).re, -(A 0 1).im, -(A 0 1).re, -(A 0 0).im]

theorem su2StapleObservable_eq_projection (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h11 : A 1 1 = star (A 0 0)) (h10 : A 1 0 = -star (A 0 1)) (g : SUN 2) :
    su2StapleObservable A g = projection 4 (su2StapleVector A) (su2SphereCoordinate g) := by
  obtain ⟨g11, g10⟩ := su2_entries_conj g
  unfold su2StapleObservable projection
  rw [PiLp.inner_apply, Fin.sum_univ_four]
  simp [su2StapleVector, su2SphereCoordinate_apply, Matrix.trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, h11, h10, g11, g10, Complex.mul_re]
  ring

theorem su2StapleVector_norm_sq (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h11 : A 1 1 = star (A 0 0)) (h10 : A 1 0 = -star (A 0 1)) :
    ‖su2StapleVector A‖ ^ 2 = A.det.re := by
  rw [TruthMines.Core.OrthogonalHaar.norm_sq_eq_sum, Fin.sum_univ_four,
    su2_quaternionic_det_re A h11 h10, ← Complex.normSq_eq_norm_sq,
    ← Complex.normSq_eq_norm_sq]
  simp [su2StapleVector, Complex.normSq_apply]
  ring

private theorem stapleVector_inv (V : SUN 2) :
    su2StapleVector (V⁻¹).1 = (su2SphereCoordinate V).1 := by
  obtain ⟨h11, h10⟩ := su2_entries_conj V
  have hstar : (V⁻¹).1 = V.1ᴴ := rfl
  apply WithLp.ofLp_injective 2
  funext i
  rw [hstar]
  fin_cases i <;> simp [su2StapleVector, su2SphereCoordinate_apply,
    Matrix.conjTranspose_apply, h10]

theorem projection_mode_eq_halfTrace (V g : SUN 2) :
    projection 4 (su2SphereCoordinate V).1 (su2SphereCoordinate g) =
      halfTrace (g * V⁻¹) := by
  obtain ⟨h11, h10⟩ := su2_entries_conj (V⁻¹)
  rw [← stapleVector_inv V, ← su2StapleObservable_eq_projection _ h11 h10]
  rfl

/-- The canonical general vMF measure specializes to the concrete Wilson
single-link SU(2) law, after the actual quaternion-coordinate pushforward. -/
theorem su2_vmf_map_sphereCoordinate (t : ℝ) (V : SUN 2) :
    (su2VmfMeasure t V).map su2SphereCoordinate =
      vmf 4 (t • (su2SphereCoordinate V).1) := by
  let f := projection 4 (t • (su2SphereCoordinate V).1)
  let ν := sunHaar 2
  have hf : Continuous f := continuous_projection 4 _
  have he : (fun g : SUN 2 => t * halfTrace (g * V⁻¹)) = f ∘ su2SphereCoordinate := by
    funext g
    simp only [f, Function.comp_apply, projection]
    rw [real_inner_smul_left]
    change _ = t * projection 4 (su2SphereCoordinate V).1 (su2SphereCoordinate g)
    rw [projection_mode_eq_halfTrace]
  have hm := continuous_su2SphereCoordinate.measurable
  have hmap := sunHaar_two_map_sphereCoordinate
  ext s hs
  rw [su2VmfMeasure, he, Measure.map_apply hm hs,
    tilted_apply_eq_ofReal_integral' _ (hm hs), vmf,
    tilted_apply_eq_ofReal_integral' _ hs, ← hmap]
  have hnorm : (∫ x : S₃, Real.exp (f x) ∂ν.map su2SphereCoordinate) =
      ∫ g : SUN 2, Real.exp ((f ∘ su2SphereCoordinate) g) ∂ν :=
    integral_map hm.aemeasurable (Real.continuous_exp.comp hf).aestronglyMeasurable
  rw [show projection 4 (t • (su2SphereCoordinate V).1) = f from rfl, hnorm,
    setIntegral_map hs (show AEStronglyMeasurable (fun x : S₃ => Real.exp (f x) /
      ∫ g : SUN 2, Real.exp ((f ∘ su2SphereCoordinate) g) ∂ν) _ from
      ((Real.continuous_exp.comp hf).div_const _).aestronglyMeasurable) hm.aemeasurable]
  rfl

private theorem sphere_projection_axis (g : SUN 2) :
    projection 4 (axis 4) (su2SphereCoordinate g) = halfTrace g := by
  obtain ⟨h11, _⟩ := su2_entries_conj g
  unfold projection axis halfTrace
  simp [EuclideanSpace.inner_single_left, su2SphereCoordinate_apply, Matrix.trace_fin_two, h11]

theorem partition_four_eq_stapleNormalizer (t : ℝ) :
    partition 4 t = stapleNormalizer t (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [partition, ← sunHaar_two_map_sphereCoordinate,
    mgf_map continuous_su2SphereCoordinate.measurable.aemeasurable
      (show AEStronglyMeasurable (fun x : S₃ => Real.exp (t * projection 4 (axis 4) x)) _ from
        (Real.continuous_exp.comp (continuous_const.mul (continuous_projection 4 _))).aestronglyMeasurable),
    show projection 4 (axis 4) ∘ su2SphereCoordinate = halfTrace from
      funext sphere_projection_axis, mgf, stapleNormalizer_su2_one]

theorem resultant_four_eq_fundamental :
    resultant 4 = wilsonNormalizedCoeff 1 := by
  have hmgf : mgf (projection 4 (axis 4)) (uniformSphere 4) = mgf halfTrace (sunHaar 2) := by
    funext t
    exact (partition_four_eq_stapleNormalizer t).trans (stapleNormalizer_su2_one t)
  unfold resultant cgf
  simp_rw [hmgf]
  exact funext deriv_cgf_halfTrace_eq_wilsonNormalizedCoeff

theorem modifiedBesselIReal_one_eq_existing {t : ℝ} (ht : 0 < t) :
    modifiedBesselIReal 1 t = modifiedBesselI 1 t := by
  have h := partition_eq_modifiedBesselI 4 (by decide) ht
  norm_num [Real.Gamma_nat_eq_factorial] at h
  rw [partition_four_eq_stapleNormalizer, stapleNormalizer_su2_bessel t ht.ne'] at h
  convert h using 1
  field_simp [ht.ne']

theorem modifiedBesselIReal_two_eq_existing {t : ℝ} (ht : 0 < t) :
    modifiedBesselIReal 2 t = modifiedBesselI 2 t := by
  have h := resultant_eq_modifiedBesselI_ratio 4 (by decide) ht
  norm_num at h
  rw [resultant_four_eq_fundamental, wilsonNormalizedCoeff_eq_besselRatio 1 ht,
    modifiedBesselIReal_one_eq_existing ht] at h
  norm_num at h
  exact (div_left_inj' (modifiedBesselI_pos 1 ht).ne').mp h.symm

/-- The exact quadratic covariance form specializes to arbitrary quaternionic
trace observables under the physical SU(2) Wilson update. -/
theorem su2_vmf_mean_variance (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h11 : A 1 1 = star (A 0 0)) (h10 : A 1 0 = -star (A 0 1))
    {t : ℝ} (ht : 0 < t) (V : SUN 2) :
    let a := su2StapleObservable A V
    let R := wilsonNormalizedCoeff 1
    (∫ g : SUN 2, su2StapleObservable A g ∂(su2VmfMeasure t V)) = R t * a ∧
    Var[su2StapleObservable A; su2VmfMeasure t V] =
      deriv R t * a ^ 2 + R t / t * (A.det.re - a ^ 2) := by
  intro a R
  let W := (su2SphereCoordinate V).1
  let B := su2StapleVector A
  let μ := su2VmfMeasure t V
  have h := mean_variance 4 W B (sphere_norm 4 (su2SphereCoordinate V)) ht
  have ha : inner ℝ W B = a := by
    rw [real_inner_comm]
    exact (su2StapleObservable_eq_projection A h11 h10 V).symm
  have hobs : projection 4 B ∘ su2SphereCoordinate = su2StapleObservable A :=
    funext fun g => (su2StapleObservable_eq_projection A h11 h10 g).symm
  have hm := continuous_su2SphereCoordinate.measurable
  have heq := su2_vmf_map_sphereCoordinate t V
  rw [ha, su2StapleVector_norm_sq A h11 h10, resultant_four_eq_fundamental, ← heq] at h
  rw [integral_map hm.aemeasurable (show AEStronglyMeasurable (projection 4 B) _ from
    (continuous_projection 4 B).aestronglyMeasurable),
    variance_map (continuous_projection 4 B).measurable.aemeasurable hm.aemeasurable,
    hobs, show (fun g : SUN 2 => projection 4 B (su2SphereCoordinate g)) = su2StapleObservable A from hobs] at h
  exact h

@[simp] theorem su2VmfMeasure_zero (V : SUN 2) :
    su2VmfMeasure 0 V = sunHaar 2 := by simp [su2VmfMeasure]

theorem su2_vmf_mean_variance_zero (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h11 : A 1 1 = star (A 0 0)) (h10 : A 1 0 = -star (A 0 1)) (V : SUN 2) :
    (∫ g : SUN 2, su2StapleObservable A g ∂(su2VmfMeasure 0 V)) = 0 ∧
    Var[su2StapleObservable A; su2VmfMeasure 0 V] = A.det.re / 4 := by
  let B := su2StapleVector A
  have h := mean_variance_zero 4 (by decide) B
  have hobs : projection 4 B ∘ su2SphereCoordinate = su2StapleObservable A :=
    funext fun g => (su2StapleObservable_eq_projection A h11 h10 g).symm
  have hm := continuous_su2SphereCoordinate.measurable
  have heq := su2_vmf_map_sphereCoordinate 0 V
  rw [zero_smul] at heq
  rw [su2StapleVector_norm_sq A h11 h10, ← heq,
    integral_map hm.aemeasurable (show AEStronglyMeasurable (projection 4 B) _ from
      (continuous_projection 4 B).aestronglyMeasurable),
    variance_map (continuous_projection 4 B).measurable.aemeasurable hm.aemeasurable,
    hobs, show (fun g : SUN 2 => projection 4 B (su2SphereCoordinate g)) = su2StapleObservable A from hobs] at h
  exact h

/-- The axial eigenvalue's closed Riccati form follows from the actual
four-dimensional sphere trace identity. -/
theorem deriv_wilsonNormalizedCoeff_fundamental_riccati {t : ℝ} (ht : 0 < t) :
    deriv (wilsonNormalizedCoeff 1) t =
      1 - 3 * wilsonNormalizedCoeff 1 t / t - wilsonNormalizedCoeff 1 t ^ 2 := by
  have h := resultant_riccati 4 (axis 4) (norm_axis 4) ht
  rw [resultant_four_eq_fundamental] at h
  norm_num at h
  linarith

/-- The full bilinear covariance of arbitrary quaternionic observables at
positive concentration. The determinant polarization is the Euclidean inner
product in the natural parameter space. -/
theorem su2_vmf_covariance (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (ha11 : A 1 1 = star (A 0 0)) (ha10 : A 1 0 = -star (A 0 1))
    (hb11 : B 1 1 = star (B 0 0)) (hb10 : B 1 0 = -star (B 0 1))
    {t : ℝ} (ht : 0 < t) (V : SUN 2) :
    let a := su2StapleObservable A V
    let b := su2StapleObservable B V
    let R := wilsonNormalizedCoeff 1
    cov[su2StapleObservable A, su2StapleObservable B; su2VmfMeasure t V] =
      deriv R t * a * b + (R t / t) *
        (((A + B).det.re - A.det.re - B.det.re) / 2 - a * b) := by
  intro a b R
  have h11 : (A + B) 1 1 = star ((A + B) 0 0) := by
    simp [Matrix.add_apply, ha11, hb11]
  have h10 : (A + B) 1 0 = -star ((A + B) 0 1) := by
    simp [Matrix.add_apply, ha10, hb10, add_comm]
  let μ := su2VmfMeasure t V
  have hA : MemLp (su2StapleObservable A) 2 μ :=
    (continuous_su2StapleObservable A).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hB : MemLp (su2StapleObservable B) 2 μ :=
    (continuous_su2StapleObservable B).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum : su2StapleObservable (A + B) =
      su2StapleObservable A + su2StapleObservable B := by
    funext g
    simpa using stapleObservable_add_smul A B 1 1 g
  have ha := (su2_vmf_mean_variance A ha11 ha10 ht V).2
  have hb := (su2_vmf_mean_variance B hb11 hb10 ht V).2
  have hab := (su2_vmf_mean_variance (A + B) h11 h10 ht V).2
  have hvar := variance_add hA hB
  rw [← hsum] at hvar
  change Var[su2StapleObservable (A+B); su2VmfMeasure t V] =
    Var[su2StapleObservable A; su2VmfMeasure t V] +
      2 * cov[su2StapleObservable A, su2StapleObservable B; su2VmfMeasure t V] +
      Var[su2StapleObservable B; su2VmfMeasure t V] at hvar
  rw [hab, ha, hb, hsum] at hvar
  change deriv R t * (a + b) ^ 2 + R t / t * ((A+B).det.re - (a+b)^2) =
    (deriv R t * a^2 + R t / t * (A.det.re-a^2)) +
      2 * cov[su2StapleObservable A, su2StapleObservable B; su2VmfMeasure t V] +
      (deriv R t * b^2 + R t / t * (B.det.re-b^2)) at hvar
  linear_combination (-1/2 : ℝ) * hvar


/-- At zero concentration the covariance is the quaternion Euclidean inner
product divided by four. -/
theorem su2_vmf_covariance_zero (A B : Matrix (Fin 2) (Fin 2) ℂ)
    (ha11 : A 1 1 = star (A 0 0)) (ha10 : A 1 0 = -star (A 0 1))
    (hb11 : B 1 1 = star (B 0 0)) (hb10 : B 1 0 = -star (B 0 1))
    (V : SUN 2) :
    cov[su2StapleObservable A, su2StapleObservable B; su2VmfMeasure 0 V] =
      ((A+B).det.re - A.det.re - B.det.re) / 8 := by
  have h11 : (A+B) 1 1 = star ((A+B) 0 0) := by simp [Matrix.add_apply, ha11, hb11]
  have h10 : (A+B) 1 0 = -star ((A+B) 0 1) := by simp [Matrix.add_apply, ha10, hb10, add_comm]
  let μ := su2VmfMeasure 0 V
  have hA : MemLp (su2StapleObservable A) 2 μ :=
    (continuous_su2StapleObservable A).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hB : MemLp (su2StapleObservable B) 2 μ :=
    (continuous_su2StapleObservable B).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : su2StapleObservable (A+B) = su2StapleObservable A + su2StapleObservable B := by
    funext g
    simpa using stapleObservable_add_smul A B 1 1 g
  have h := variance_add hA hB
  rw [← hsum] at h
  change Var[su2StapleObservable (A+B); su2VmfMeasure 0 V] =
    Var[su2StapleObservable A; su2VmfMeasure 0 V] +
      2 * cov[su2StapleObservable A, su2StapleObservable B; su2VmfMeasure 0 V] +
      Var[su2StapleObservable B; su2VmfMeasure 0 V] at h
  rw [(su2_vmf_mean_variance_zero (A+B) h11 h10 V).2,
    (su2_vmf_mean_variance_zero A ha11 ha10 V).2,
    (su2_vmf_mean_variance_zero B hb11 hb10 V).2] at h
  linear_combination (-1/2 : ℝ) * h

end TruthMines.Core.MeasureTheory.GaugeTheory
