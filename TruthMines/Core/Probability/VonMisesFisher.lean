module

public import Mathlib.Probability.Moments.Tilted
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The von Mises–Fisher distribution on Euclidean spheres

The measure is the exponential tilt of normalized Euclidean surface measure,
in every positive dimension. Orthogonal invariance reduces its log-partition
function to one scalar argument. Its first and second derivatives give the
mean and the full quadratic covariance form.
-/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.Probability.VonMisesFisher

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Pointwise RealInnerProductSpace BigOperators Topology ProbabilityTheory

noncomputable section

variable (n : ℕ) [NeZero n]
local notation "E" => EuclideanSpace ℝ (Fin n)
local notation "S" => Metric.sphere (0 : E) 1

/-- Uniform probability on the actual Euclidean unit sphere. -/
def uniformSphere : Measure S :=
  ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere

instance : IsProbabilityMeasure (uniformSphere n) := by
  constructor
  have hn : (volume : Measure E).toSphere univ ≠ 0 :=
    fun h => (volume : Measure E).toSphere_ne_zero (Measure.measure_univ_eq_zero.mp h)
  rw [uniformSphere, Measure.smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel hn (measure_ne_top _ _)]

theorem sphere_norm (x : S) : ‖(x : E)‖ = 1 := by
  simpa only [Metric.mem_sphere, dist_zero_right] using x.2

/-- The action on the sphere induced by a Euclidean linear isometry. -/
def sphereMap (U : E ≃ₗᵢ[ℝ] E) (x : S) : S :=
  ⟨U x.1, by simpa only [Metric.mem_sphere, dist_zero_right, U.norm_map] using sphere_norm n x⟩

theorem continuous_sphereMap (U : E ≃ₗᵢ[ℝ] E) : Continuous (sphereMap n U) :=
  (U.continuous.comp continuous_subtype_val).subtype_mk _

@[simp] theorem map_uniformSphere (U : E ≃ₗᵢ[ℝ] E) :
    (uniformSphere n).map (sphereMap n U) = uniformSphere n := by
  have hm : Measurable (sphereMap n U) := (continuous_sphereMap n U).measurable
  have ha : ((volume : Measure E).toSphere).map (sphereMap n U) =
      (volume : Measure E).toSphere := by
    ext s hs
    rw [Measure.map_apply hm hs, Measure.toSphere_apply' _ (hm hs),
      Measure.toSphere_apply' _ hs]
    have heq : Ioo (0 : ℝ) 1 • ((↑) '' (sphereMap n U ⁻¹' s)) =
        U ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' s)) := by
      ext q
      constructor
      · rintro ⟨r, hr, y, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨r, hr, U x.1, ⟨sphereMap n U x, hx, rfl⟩, (U.map_smul r x.1).symm⟩
      · rintro ⟨r, hr, y, ⟨x, hx, rfl⟩, hq⟩
        let z := sphereMap n U.symm x
        have hz : sphereMap n U z = x := by
          apply Subtype.ext
          exact U.apply_symm_apply x.1
        refine ⟨r, hr, z.1, ⟨z, ?_, rfl⟩, ?_⟩
        · simpa [hz] using hx
        · apply U.injective
          rw [U.map_smul]
          change r • U (U.symm x.1) = U q
          rw [U.apply_symm_apply]
          exact hq
    rw [heq]
    congr 1
    change (volume : Measure E) (U.toHomeomorph ⁻¹' _) = _
    rw [← U.toHomeomorph.measurableEmbedding.map_apply]
    change (volume : Measure E).map U _ = _
    rw [U.measurePreserving.map_eq]
  rw [uniformSphere, Measure.map_smul _ hm.aemeasurable, ha]

/-- A unit reference axis in the Euclidean space. -/
def axis : E := EuclideanSpace.single 0 1

@[simp] theorem norm_axis : ‖axis n‖ = 1 := by
  simp [axis]

/-- Linear statistic in an arbitrary Euclidean direction. -/
def projection (a : E) (x : S) : ℝ := inner ℝ a x.1

theorem continuous_projection (a : E) : Continuous (projection n a) :=
  continuous_const.inner continuous_subtype_val

theorem abs_projection_le_norm (a : E) (x : S) : |projection n a x| ≤ ‖a‖ := by
  simpa [projection, sphere_norm n x] using abs_real_inner_le_norm a x.1

private theorem exp_integrable (μ : Measure S) [IsFiniteMeasure μ]
    {f : S → ℝ} (hf : Continuous f) (t : ℝ) :
    Integrable (fun x => Real.exp (t * f x)) μ :=
  (Real.continuous_exp.comp (continuous_const.mul hf)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem exp_interior (μ : Measure S) [IsFiniteMeasure μ]
    {f : S → ℝ} (hf : Continuous f) (t : ℝ) :
    t ∈ interior (integrableExpSet f μ) := by
  have he : integrableExpSet f μ = univ := by
    ext b
    simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact exp_integrable n μ hf b
  rw [he, interior_univ]
  trivial

/-- Scalar partition function relative to uniform sphere probability. -/
def partition : ℝ → ℝ := mgf (projection n (axis n)) (uniformSphere n)

/-- Logarithmic derivative of the partition function. -/
def resultant : ℝ → ℝ := deriv (cgf (projection n (axis n)) (uniformSphere n))

/-- The genuine vMF law: exponential tilt in parameter vector `θ`. -/
def vmf (θ : E) : Measure S := (uniformSphere n).tilted (projection n θ)

instance (θ : E) : IsProbabilityMeasure (vmf n θ) := by
  apply isProbabilityMeasure_tilted
  simpa only [one_mul] using exp_integrable n (uniformSphere n) (continuous_projection n θ) 1

theorem partition_pos (t : ℝ) : 0 < partition n t :=
  mgf_pos (exp_integrable n (uniformSphere n) (continuous_projection n (axis n)) t)

theorem partition_analytic (t : ℝ) : AnalyticAt ℝ (partition n) t :=
  analyticAt_mgf (exp_interior n (uniformSphere n) (continuous_projection n _) t)

/-- Orthogonal invariance: the partition function depends only on the norm
of its vector parameter, including the zero vector. -/
theorem radial_partition (a : E) :
    (∫ x : S, Real.exp (projection n a x) ∂uniformSphere n) = partition n ‖a‖ := by
  have hn : ‖a‖ = ‖‖a‖ • axis n‖ := by
    simp [norm_smul]
  let U := (ℝ ∙ (a - ‖a‖ • axis n))ᗮ.reflection
  have hU : U a = ‖a‖ • axis n := Submodule.reflection_sub hn
  have hmap := map_uniformSphere n U
  -- Apply the same isometry to the parameter and to the sample.
  have heq : (∫ x : S, Real.exp (projection n (U a) x) ∂uniformSphere n) =
      ∫ x : S, Real.exp (projection n a x) ∂uniformSphere n := by
    calc
      _ = ∫ x : S, Real.exp (projection n (U a) x) ∂(uniformSphere n).map (sphereMap n U) := by rw [hmap]
      _ = ∫ x : S, Real.exp (projection n (U a) (sphereMap n U x)) ∂uniformSphere n :=
        integral_map (continuous_sphereMap n U).measurable.aemeasurable
          (show AEStronglyMeasurable (fun x : S => Real.exp (projection n (U a) x)) _ from
            (Real.continuous_exp.comp (continuous_projection n (U a))).aestronglyMeasurable)
      _ = _ := by simp only [projection, sphereMap, U.inner_map_map]
  rw [hU] at heq
  simp only [projection, real_inner_smul_left] at heq
  exact heq.symm

/-- The normalized tilt is zero concentration exactly when the parameter is zero. -/
@[simp] theorem vmf_zero : vmf n 0 = uniformSphere n := by
  rw [vmf, show projection n (0 : E) = (fun _ => 0) by funext x; simp [projection], tilted_const]

private theorem norm_parameter_sq (V A : E) (hV : ‖V‖ = 1) (t e : ℝ) :
    ‖t • V + e • A‖ = Real.sqrt (t ^ 2 + 2 * t * e * inner ℝ V A + e ^ 2 * ‖A‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (t • V + e • A)), norm_add_sq_real,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hV,
    real_inner_smul_left, real_inner_smul_right]
  congr 1
  rw [mul_one, sq_abs, mul_pow, sq_abs]
  ring

private theorem core_cgf (V A : E) (hV : ‖V‖ = 1) {t : ℝ} (ht : 0 ≤ t) (e : ℝ) :
    cgf (projection n A) (vmf n (t • V)) e =
      cgf (projection n (axis n)) (uniformSphere n)
        (Real.sqrt (t ^ 2 + 2 * t * e * inner ℝ V A + e ^ 2 * ‖A‖ ^ 2)) -
      cgf (projection n (axis n)) (uniformSphere n) t := by
  rw [cgf, cgf, cgf, mgf, mgf, mgf, vmf, integral_exp_tilted]
  have hnum : (∫ x : S, Real.exp (projection n (t • V) x +
      e * projection n A x) ∂uniformSphere n) =
      ∫ x : S, Real.exp (projection n (t • V + e • A) x) ∂uniformSphere n := by
    congr 1
    funext x
    simp [projection, inner_add_left, real_inner_smul_left]
  simp only [Pi.add_apply]
  rw [hnum, radial_partition, norm_parameter_sq n V A hV,
    radial_partition, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht, hV, mul_one]
  change Real.log (partition n _ / partition n t) = Real.log (partition n _) -
    Real.log (partition n t)
  rw [Real.log_div (partition_pos n _).ne' (partition_pos n _).ne']

private theorem hasDerivAt_radial {t a b e : ℝ}
    (h : 0 < t ^ 2 + 2 * t * e * a + e ^ 2 * b) :
    HasDerivAt (fun x : ℝ => Real.sqrt (t ^ 2 + 2 * t * x * a + x ^ 2 * b))
      ((t * a + e * b) / Real.sqrt (t ^ 2 + 2 * t * e * a + e ^ 2 * b)) e := by
  have hp : HasDerivAt (fun x : ℝ => t ^ 2 + 2 * t * x * a + x ^ 2 * b)
      (2 * t * a + 2 * e * b) e := by
    convert ((hasDerivAt_const e (t ^ 2)).add
      (((hasDerivAt_id e).const_mul (2 * t)).mul_const a)).add
      (((hasDerivAt_id e).pow 2).mul_const b) using 1 <;> (try funext x) <;> simp
  convert hp.sqrt h.ne' using 1
  field_simp [(Real.sqrt_pos.2 h).ne']

/-- The exact mean and quadratic covariance form for every positive concentration
and every direction in the ambient Euclidean space. -/
theorem mean_variance (V A : E) (hV : ‖V‖ = 1) {t : ℝ} (ht : 0 < t) :
    let a := inner ℝ V A
    (∫ x : S, projection n A x ∂vmf n (t • V)) = resultant n t * a ∧
    Var[projection n A; vmf n (t • V)] =
      deriv (resultant n) t * a ^ 2 + resultant n t / t * (‖A‖ ^ 2 - a ^ 2) := by
  intro a
  let b : ℝ := ‖A‖ ^ 2
  let μ := vmf n (t • V)
  let f := projection n A
  let C := cgf (projection n (axis n)) (uniformSphere n)
  let R := resultant n
  let r : ℝ → ℝ := fun x => Real.sqrt (t ^ 2 + 2 * t * x * a + x ^ 2 * b)
  let d : ℝ → ℝ := fun x => (t * a + x * b) / r x
  have hCGF : cgf f μ = fun x => C (r x) - C t :=
    funext fun x => core_cgf n V A hV ht.le x
  have hC (x : ℝ) : HasDerivAt C (R x) x :=
    (analyticAt_cgf (exp_interior n (uniformSphere n) (continuous_projection n _) x)).differentiableAt.hasDerivAt
  have hR : HasDerivAt R (deriv R t) t :=
    (analyticAt_cgf (exp_interior n (uniformSphere n) (continuous_projection n _) t)).deriv.differentiableAt.hasDerivAt
  have hr0 : r 0 = t := by simp [r, Real.sqrt_sq ht.le]
  have hp0 : 0 < t ^ 2 + 2 * t * 0 * a + (0 : ℝ) ^ 2 * b := by
    simp only [mul_zero, zero_mul, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero]
    positivity
  have hd0 : d 0 = a := by
    simp only [d, zero_mul, add_zero, hr0]
    field_simp [ht.ne']
  have hdr0 : HasDerivAt r a 0 := by
    have h := hasDerivAt_radial hp0
    change HasDerivAt r (d 0) 0 at h
    exact hd0 ▸ h
  have hdd0 : HasDerivAt d ((b - a ^ 2) / t) 0 := by
    have hn : HasDerivAt (fun x : ℝ => t * a + x * b) b 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add (t * a)
    have h := hn.div hdr0 (by rw [hr0]; exact ht.ne')
    convert h using 1
    simp only [zero_mul, add_zero, hr0]
    field_simp [ht.ne']
  have hnear : ∀ᶠ x : ℝ in 𝓝 0, 0 < t ^ 2 + 2 * t * x * a + x ^ 2 * b :=
    (isOpen_lt continuous_const (by fun_prop : Continuous
      (fun x : ℝ => t ^ 2 + 2 * t * x * a + x ^ 2 * b))).eventually_mem hp0
  have hDnear : deriv (cgf f μ) =ᶠ[𝓝 0] fun x => R (r x) * d x := by
    filter_upwards [hnear] with x hx
    have hd : HasDerivAt r (d x) x := hasDerivAt_radial hx
    have h := ((hC (r x)).comp x hd).sub_const (C t)
    rw [hCGF]
    exact h.deriv
  have hD0 : deriv (cgf f μ) 0 = R t * a := by
    have h := ((hC (r 0)).comp 0 hdr0).sub_const (C t)
    rw [hCGF]
    simpa only [hr0, Function.comp_def] using h.deriv
  have hRr : HasDerivAt (fun x : ℝ => R (r x)) (deriv R t * a) 0 := by
    have h : HasDerivAt R (deriv R t) (r 0) := hr0.symm ▸ hR
    exact h.comp 0 hdr0
  have hD2 := (hRr.mul hdd0).deriv
  change deriv (fun x => R (r x) * d x) 0 = _ at hD2
  have hf0 := exp_interior n μ (continuous_projection n A) 0
  have hmean := deriv_cgf_zero hf0
  have hvar := variance_tilted_mul hf0
  have htilt : μ.tilted (0 * f ·) = μ := by
    simpa only [zero_mul] using tilted_const μ 0
  rw [htilt, iteratedDeriv_succ, iteratedDeriv_one, hDnear.deriv_eq, hD2] at hvar
  constructor
  · change deriv (cgf f μ) 0 = (∫ x : S, f x ∂μ) / μ.real univ at hmean
    rw [hD0] at hmean
    simpa [Measure.real, μ, f, R] using hmean.symm
  · rw [hd0, hr0] at hvar
    convert hvar using 1
    ring

/-- Full bilinear covariance, obtained by real polarization. -/
theorem covariance (V A B : E) (hV : ‖V‖ = 1) {t : ℝ} (ht : 0 < t) :
    cov[projection n A, projection n B; vmf n (t • V)] =
      deriv (resultant n) t * inner ℝ V A * inner ℝ V B +
        resultant n t / t * (inner ℝ A B - inner ℝ V A * inner ℝ V B) := by
  let μ := vmf n (t • V)
  have hA : MemLp (projection n A) 2 μ :=
    (continuous_projection n A).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hB : MemLp (projection n B) 2 μ :=
    (continuous_projection n B).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsum : projection n (A + B) = projection n A + projection n B := by
    funext x
    simp [projection, inner_add_left, Pi.add_apply]
  have h := variance_add hA hB
  rw [← hsum] at h
  change Var[projection n (A+B); vmf n (t • V)] =
    Var[projection n A; vmf n (t • V)] + 2 * cov[projection n A, projection n B; vmf n (t • V)] +
      Var[projection n B; vmf n (t • V)] at h
  rw [(mean_variance n V (A+B) hV ht).2, (mean_variance n V A hV ht).2,
    (mean_variance n V B hV ht).2, norm_add_sq_real, inner_add_right] at h
  linear_combination (-1/2 : ℝ) * h

private theorem coordinate_sq_sum (x : E) : ∑ i : Fin n, (x i) ^ 2 = ‖x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [Real.norm_eq_abs, sq_abs]

/-- The Riccati identity for the mean resultant length. This is the trace
identity for the covariance matrix on the unit sphere. -/
theorem resultant_riccati (V : E) (hV : ‖V‖ = 1) {t : ℝ} (ht : 0 < t) :
    deriv (resultant n) t + ((n : ℝ) - 1) * resultant n t / t =
      1 - resultant n t ^ 2 := by
  let μ := vmf n (t • V)
  let R := resultant n t
  let dR := deriv (resultant n) t
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hstat (i : Fin n) : projection n (b i) = fun x : S => x.1 i := by
    funext x
    exact EuclideanSpace.basisFun_inner (Fin n) ℝ x.1 i
  have hcoord (i : Fin n) : inner ℝ V (b i) = V i :=
    EuclideanSpace.inner_basisFun_real (Fin n) V i
  have hLp (i : Fin n) : MemLp (projection n (b i)) 2 μ :=
    (continuous_projection n (b i)).memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hterm (i : Fin n) :
      (∫ x : S, (x.1 i) ^ 2 ∂μ) =
        (dR + R ^ 2 - R / t) * (V i) ^ 2 + R / t := by
    have h := variance_eq_sub (hLp i)
    have hm := mean_variance n V (b i) hV ht
    rw [hm.1, hm.2, hcoord i, b.norm_eq_one i] at h
    simp only [hstat i, Pi.pow_apply] at h
    change dR * (V i) ^ 2 + R / t * (1 ^ 2 - (V i) ^ 2) =
      (∫ x : S, (x.1 i) ^ 2 ∂μ) - (R * V i) ^ 2 at h
    linear_combination -h
  have hsum : (∑ i : Fin n, (∫ x : S, (x.1 i) ^ 2 ∂μ)) = 1 := by
    rw [← integral_finset_sum]
    · have h : (fun x : S => ∑ i : Fin n, (x.1 i) ^ 2) = fun _ => (1 : ℝ) := by
        funext x
        rw [coordinate_sq_sum, sphere_norm n x, one_pow]
      rw [h, integral_const]
      simp [Measure.real]
    · intro i hi
      have he : (fun x : S => x.1 i ^ 2) = fun x => projection n (b i) x ^ 2 := by
        funext x
        rw [hstat]
      rw [he]
      exact ((continuous_projection n (b i)).pow 2).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  simp_rw [hterm] at hsum
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, coordinate_sq_sum, hV, one_pow,
    mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  change dR + ((n : ℝ) - 1) * R / t = 1 - R ^ 2
  linear_combination hsum

theorem resultant_eq_partition_deriv (t : ℝ) :
    resultant n t = deriv (partition n) t / partition n t := by
  unfold resultant
  rw [deriv_cgf (exp_interior n (uniformSphere n) (continuous_projection n _) t),
    partition, deriv_mgf (exp_interior n (uniformSphere n) (continuous_projection n _) t)]

/-- The exact radial differential equation for the uniform spherical partition. -/
theorem partition_ode :
    (fun t : ℝ => t * iteratedDeriv 2 (partition n) t + ((n : ℝ) - 1) *
      deriv (partition n) t) = fun t => t * partition n t := by
  let Z := partition n
  have ha (t : ℝ) : AnalyticAt ℝ Z t := partition_analytic n t
  have hp (t : ℝ) : Z t ≠ 0 := (partition_pos n t).ne'
  have hpositive (t : ℝ) (ht : 0 < t) :
      t * iteratedDeriv 2 Z t + ((n : ℝ) - 1) * deriv Z t = t * Z t := by
    have h := resultant_riccati n (axis n) (norm_axis n) ht
    have hR : resultant n = fun x => deriv Z x / Z x := funext (resultant_eq_partition_deriv n)
    have hder := ((ha t).deriv.differentiableAt.hasDerivAt.div
      (ha t).differentiableAt.hasDerivAt (hp t)).deriv
    rw [hR] at h
    change deriv (deriv Z / Z) t + ((n : ℝ) - 1) * (deriv Z t / Z t) / t =
      1 - (deriv Z t / Z t) ^ 2 at h
    rw [hder] at h
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    field_simp [hp t, ht.ne'] at h
    apply mul_left_cancel₀ (hp t)
    linear_combination h
  apply AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℝ) (z₀ := (1 : ℝ))
  · intro x hx
    have hz2 : AnalyticAt ℝ (iteratedDeriv 2 Z) x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (ha x).deriv.deriv
    exact (analyticAt_id.mul hz2).add (analyticAt_const.mul (ha x).deriv)
  · intro x hx
    exact analyticAt_id.mul (ha x)
  · filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    exact hpositive t ht

/-- The m-th axial moment of actual uniform sphere probability. -/
def axialMoment (m : ℕ) : ℝ :=
  ∫ x : S, (projection n (axis n) x) ^ m ∂uniformSphere n

theorem axialMoment_eq_iteratedDeriv (m : ℕ) :
    axialMoment n m = iteratedDeriv m (partition n) 0 := by
  exact (iteratedDeriv_mgf_zero
    (exp_interior n (uniformSphere n) (continuous_projection n _) 0) m).symm

@[simp] theorem axialMoment_zero : axialMoment n 0 = 1 := by
  simp [axialMoment, integral_const, Measure.real]

theorem axialMoment_one (hn : 2 ≤ n) : axialMoment n 1 = 0 := by
  have h := congrFun (partition_ode n) 0
  simp only [zero_mul, zero_add] at h
  rw [axialMoment_eq_iteratedDeriv, iteratedDeriv_one]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  exact (mul_eq_zero.mp h).resolve_left (by linarith : ((n : ℝ) - 1) ≠ 0)

private theorem iteratedDeriv_id_mul_zero (f : ℝ → ℝ) (k : ℕ)
    (hf : ContDiffAt ℝ (k + 1) f 0) :
    iteratedDeriv (k + 1) (fun t => t * f t) 0 =
      ((k : ℝ) + 1) * iteratedDeriv k f 0 := by
  have hm := iteratedDeriv_mul (f := id) (g := f) (x := (0 : ℝ))
    (n := k + 1) contDiffAt_id hf
  change iteratedDeriv (k+1) (fun t => t * f t) 0 = _ at hm
  rw [hm]
  simp only [iteratedDeriv_id, if_pos, if_false]
  rw [Finset.sum_eq_single 1]
  · simp [Nat.choose_one_right]
  · intro i hi hne
    simp [hne]
  · simp

/-- The axial moments obey the dimension-dependent exact recurrence,
the coefficients of the entire partition ODE. -/
theorem axialMoment_recurrence (k : ℕ) :
    ((k : ℝ) + (n : ℝ)) * axialMoment n (k + 2) =
      ((k : ℝ) + 1) * axialMoment n k := by
  let Z := partition n
  have ha (x : ℝ) : AnalyticAt ℝ Z x := partition_analytic n x
  have hf : ContDiffAt ℝ (k + 1) (iteratedDeriv 2 Z) 0 := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    exact (ha 0).deriv.deriv.contDiffAt
  have hg : ContDiffAt ℝ (k + 1) (deriv Z) 0 := (ha 0).deriv.contDiffAt
  have hZ : ContDiffAt ℝ (k + 1) Z 0 := (ha 0).contDiffAt
  have h := congrFun (congrArg (iteratedDeriv (k + 1)) (partition_ode n)) 0
  change iteratedDeriv (k + 1)
      (fun t => t * iteratedDeriv 2 Z t + ((n : ℝ) - 1) * deriv Z t) 0 =
      iteratedDeriv (k + 1) (fun t => t * Z t) 0 at h
  have ha1 : ContDiffAt ℝ (k+1) (fun t => t * iteratedDeriv 2 Z t) 0 :=
    contDiffAt_id.mul hf
  have ha2 : ContDiffAt ℝ (k+1) (fun t => ((n : ℝ)-1)*deriv Z t) 0 :=
    contDiffAt_const.mul hg
  have hadd := iteratedDeriv_fun_add ha1 ha2
  rw [hadd, iteratedDeriv_id_mul_zero _ _ hf, iteratedDeriv_id_mul_zero _ _ hZ] at h
  have hmul := iteratedDeriv_const_mul ((n : ℝ)-1) hg
  change iteratedDeriv (k+1) (fun t => ((n : ℝ)-1)*deriv Z t) 0 = _ at hmul
  rw [hmul] at h
  have h1 : iteratedDeriv k (iteratedDeriv 2 Z) = iteratedDeriv (k+2) Z := by
    rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
      Function.iterate_add_apply]
  have h2 : iteratedDeriv (k+1) (deriv Z) = iteratedDeriv (k+2) Z :=
    (iteratedDeriv_succ' (n := k+1) (f := Z)).symm
  rw [h1, h2] at h
  simp only [axialMoment_eq_iteratedDeriv]
  change ((k : ℝ) + n) * iteratedDeriv (k+2) Z 0 = ((k : ℝ) + 1) * iteratedDeriv k Z 0
  linear_combination h

/-- The Taylor expansion of the axial exponential integral, globally in the
real tilting parameter and with an arbitrary integer moment insertion. -/
theorem moment_exp_hasSum (m : ℕ) (t : ℝ) :
    HasSum (fun k : ℕ => axialMoment n (m+k) * (t ^ k / (k.factorial : ℝ)))
      (∫ x : S, (projection n (axis n) x)^m *
        Real.exp (t * projection n (axis n) x) ∂uniformSphere n) := by
  let X := projection n (axis n)
  let μ := uniformSphere n
  have hx : Continuous X := continuous_projection n _
  have hX (x : S) : |X x| ≤ 1 := by
    simpa [X] using abs_projection_le_norm n (axis n) x
  have hExp (u : ℝ) : HasSum (fun k : ℕ => u^k / (k.factorial : ℝ)) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp u
  let F := fun k : ℕ => fun x : S => X x ^ m * ((t * X x)^k / (k.factorial : ℝ))
  have hF (k : ℕ) : Continuous (F k) := by
    dsimp [F]
    fun_prop
  have hsum := hasSum_integral_of_dominated_convergence
    (μ := μ) (F := F) (f := fun x => X x ^ m * Real.exp (t * X x))
    (fun k _ => |t|^k / (k.factorial : ℝ))
    (fun k => (hF k).aestronglyMeasurable)
    (fun k => Eventually.of_forall fun x => by
      dsimp [F]
      simp only [abs_mul, abs_div, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ k.factorial), mul_pow]
      have h1 : |X x|^m ≤ 1 := pow_le_one₀ (abs_nonneg _) (hX x)
      have h2 : |X x|^k ≤ 1 := pow_le_one₀ (abs_nonneg _) (hX x)
      calc
        _ ≤ 1 * (|t|^k * |X x|^k / (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ _ := by
          rw [one_mul]
          exact div_le_div_of_nonneg_right
            (by simpa using mul_le_mul_of_nonneg_left h2 (show 0 ≤ |t|^k by positivity)) (by positivity))
    (Eventually.of_forall fun _ => (hExp |t|).summable)
    (by simp only [(hExp |t|).tsum_eq]; exact integrable_const _)
    (Eventually.of_forall fun x => (hExp (t * X x)).mul_left (X x ^ m))
  have he (k : ℕ) : (∫ x : S, F k x ∂μ) =
      axialMoment n (m+k) * (t ^ k / (k.factorial : ℝ)) := by
    have heq : F k = fun x : S => X x^(m+k) * (t^k / (k.factorial : ℝ)) := by
      funext x
      simp only [F, mul_pow, pow_add]
      ring
    rw [heq, integral_mul_const]
    rfl
  simpa only [he] using hsum

end
end TruthMines.Core.Probability.VonMisesFisher

