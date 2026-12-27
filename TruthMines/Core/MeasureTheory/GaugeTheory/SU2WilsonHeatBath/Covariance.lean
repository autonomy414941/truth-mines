module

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

/-- Under the quaternionic polar factorization, the staple observable is
the scaled half trace. This reuses the established exact staple density. -/
theorem su2StapleObservable_polar {A : Matrix (Fin 2) (Fin 2) ℂ} {r : ℝ}
    (W : SUN 2) (hA : A = (r : ℂ) • W.1) (g : SUN 2) :
    su2StapleObservable A g = r * halfTrace (g * W) := by
  have h : A = (r : ℂ) • ((W⁻¹)⁻¹).1 := by simpa using hA
  have he := stapleWeight_polar h 1 g
  change Real.exp (1 * su2StapleObservable A g) =
    Real.exp ((1 * r) * halfTrace (g * (W⁻¹)⁻¹)) at he
  exact Real.exp_injective (by simpa using he)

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

theorem su2_vmf_axial_mean (t : ℝ) :
    (∫ g : SUN 2, halfTrace g ∂(su2VmfMeasure t 1)) = wilsonNormalizedCoeff 1 t := by
  have ht := mem_exp_interior_of_continuous (sunHaar 2) continuous_halfTrace t
  rw [← deriv_cgf_halfTrace_eq_wilsonNormalizedCoeff]
  simpa [su2VmfMeasure] using integral_tilted_mul_self ht

theorem su2_vmf_axial_variance (t : ℝ) :
    Var[halfTrace; su2VmfMeasure t 1] = deriv (wilsonNormalizedCoeff 1) t := by
  have ht := mem_exp_interior_of_continuous (sunHaar 2) continuous_halfTrace t
  have h := variance_tilted_mul ht
  have he : deriv (cgf halfTrace (sunHaar 2)) = wilsonNormalizedCoeff 1 :=
    funext deriv_cgf_halfTrace_eq_wilsonNormalizedCoeff
  rw [iteratedDeriv_succ, iteratedDeriv_one, he] at h
  simpa [su2VmfMeasure] using h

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

/-- The signed linear-combination observable uses the actual matrix sum. -/
theorem su2StapleObservable_sum {α : Type*} (S : Finset α) (c : α → ℝ)
    (F : α → SUN 2) (g : SUN 2) :
    su2StapleObservable (∑ k ∈ S, (c k : ℂ) • (F k).1) g =
      ∑ k ∈ S, c k * halfTrace (g * F k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [su2StapleObservable]
  | @insert k S hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    have he := stapleObservable_add_smul (F k).1 (∑ j ∈ S, (c j : ℂ) • (F j).1)
      (c k) 1 g
    have h1 : su2StapleObservable (F k).1 g = halfTrace (g * F k) := rfl
    simpa only [Complex.ofReal_one, one_smul, one_mul, h1, ih] using he

private theorem perturbation_polar (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h11 : A 1 1 = star (A 0 0)) (h10 : A 1 0 = -star (A 0 1))
    (t e : ℝ) (V : SUN 2) :
    ∃ W : SUN 2, ((t : ℂ) • (V⁻¹).1 + (e : ℂ) • A) =
      (Real.sqrt (t ^ 2 + 2 * t * e * su2StapleObservable A V + e ^ 2 * A.det.re) : ℂ) •
        (W⁻¹).1 := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := (t : ℂ) • (V⁻¹).1 + (e : ℂ) • A
  obtain ⟨v11, v10⟩ := su2_entries_conj (V⁻¹)
  have b11 : B 1 1 = star (B 0 0) := by
    simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, v11, h11,
      Complex.star_def, map_add, map_mul, Complex.conj_ofReal]
  have b10 : B 1 0 = -star (B 0 1) := by
    simp only [B, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, v10, h10,
      Complex.star_def, map_add, map_mul, Complex.conj_ofReal]
    ring
  obtain ⟨W, hW⟩ := su2_matrix_polar_of_entries B b11 b10
  let r : ℝ := Real.sqrt (‖B 0 0‖ ^ 2 + ‖B 0 1‖ ^ 2)
  have hW' : B = (r : ℂ) • ((W⁻¹)⁻¹).1 := by simpa [r] using hW
  have hr := su2_staple_polar_det (Real.sqrt_nonneg _) hW'
  have hV : V.1.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp V.2).2
  have hdet : (V.1 * B).det = B.det := by rw [Matrix.det_mul, hV, one_mul]
  have hVB : V.1 * B = (t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
      (e : ℂ) • (V.1 * A) := by
    rw [show B = (t : ℂ) • (V⁻¹).1 + (e : ℂ) • A by rfl,
      Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul]
    congr 2
    change (V * V⁻¹).1 = (1 : SUN 2).1
    rw [mul_inv_cancel]
  have he : B.det.re = t ^ 2 + 2 * t * e * su2StapleObservable A V +
      e ^ 2 * A.det.re := by
    rw [← hdet, hVB]
    let C : Matrix (Fin 2) (Fin 2) ℂ := V.1 * A
    have hC : C.det = A.det := by rw [show C = V.1 * A by rfl, Matrix.det_mul, hV, one_mul]
    have hp : ((t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (e : ℂ) • C).det =
        (t : ℂ) ^ 2 + (t : ℂ) * (e : ℂ) * C.trace + (e : ℂ) ^ 2 * C.det := by
      rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two]
      norm_num [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
      ring
    change ((t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + (e : ℂ) • C).det.re = _
    rw [hp, hC]
    simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, pow_two, zero_mul, mul_zero, sub_zero, add_zero,
      su2StapleObservable, C]
    ring
  change r = _ at hr
  rw [he] at hr
  refine ⟨W⁻¹, ?_⟩
  exact hW'.trans (by rw [hr])

private theorem cgf_vmf_perturbation (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h11 : A 1 1 = star (A 0 0)) (h10 : A 1 0 = -star (A 0 1))
    (t e : ℝ) (V : SUN 2) :
    cgf (su2StapleObservable A) (su2VmfMeasure t V) e =
      cgf halfTrace (sunHaar 2)
        (Real.sqrt (t ^ 2 + 2 * t * e * su2StapleObservable A V + e ^ 2 * A.det.re)) -
      cgf halfTrace (sunHaar 2) t := by
  let r := Real.sqrt (t ^ 2 + 2 * t * e * su2StapleObservable A V + e ^ 2 * A.det.re)
  obtain ⟨W, hW⟩ := perturbation_polar A h11 h10 t e V
  let B : Matrix (Fin 2) (Fin 2) ℂ := (t : ℂ) • (V⁻¹).1 + (e : ℂ) • A
  have hB : B = (r : ℂ) • (W⁻¹).1 := hW
  have hnum : (∫ g : SUN 2, Real.exp ((t * halfTrace (g * V⁻¹)) +
      e * su2StapleObservable A g) ∂(sunHaar 2)) = stapleNormalizer r (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have hweight : ∀ g : SUN 2, Real.exp (t * halfTrace (g * V⁻¹) +
        e * su2StapleObservable A g) = stapleWeight 1 B g := by
      intro g
      unfold stapleWeight
      change _ = Real.exp (1 * su2StapleObservable B g)
      rw [one_mul, show B = (t : ℂ) • (V⁻¹).1 + (e : ℂ) • A by rfl,
        stapleObservable_add_smul]
      rfl
    simp_rw [hweight, stapleWeight_polar hB, one_mul]
    exact su2_vmf_normalizer r W
  rw [cgf, cgf, cgf, mgf, mgf, mgf, su2VmfMeasure, integral_exp_tilted]
  change Real.log ((∫ g : SUN 2, Real.exp (t * halfTrace (g * V⁻¹) +
    e * su2StapleObservable A g) ∂(sunHaar 2)) /
    (∫ g : SUN 2, Real.exp (t * halfTrace (g * V⁻¹)) ∂(sunHaar 2))) = _
  rw [hnum, su2_vmf_normalizer, ← stapleNormalizer_su2_one, ← stapleNormalizer_su2_one,
    Real.log_div (stapleNormalizer_pos _ _).ne' (stapleNormalizer_pos _ _).ne']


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

/-- The exact mean and quadratic covariance form of the vMF law on SU(2).
These are the axial/transverse eigenvalues of the log-partition Hessian:
R'(t) in the modal direction and R(t)/t in its orthogonal complement,
where R is the native spin-1/2 (fundamental) Wilson coefficient I₂(t)/I₁(t).
The coefficient matrix A may be any quaternionic matrix, not merely a
unit vector or a positive staple sum. -/
theorem su2_vmf_mean_variance (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h11 : A 1 1 = star (A 0 0)) (h10 : A 1 0 = -star (A 0 1))
    {t : ℝ} (ht : 0 < t) (V : SUN 2) :
    let a := su2StapleObservable A V
    let R := wilsonNormalizedCoeff 1
    (∫ g : SUN 2, su2StapleObservable A g ∂(su2VmfMeasure t V)) = R t * a ∧
    Var[su2StapleObservable A; su2VmfMeasure t V] =
      deriv R t * a ^ 2 + R t / t * (A.det.re - a ^ 2) := by
  intro a R
  let b : ℝ := A.det.re
  let μ := su2VmfMeasure t V
  let f := su2StapleObservable A
  let C := cgf halfTrace (sunHaar 2)
  let r : ℝ → ℝ := fun x => Real.sqrt (t ^ 2 + 2 * t * x * a + x ^ 2 * b)
  let d : ℝ → ℝ := fun x => (t * a + x * b) / r x
  have hCGF : cgf f μ = fun x => C (r x) - C t :=
    funext fun x => cgf_vmf_perturbation A h11 h10 t x V
  have hC (x : ℝ) : HasDerivAt C (R x) x := by
    have h := (analyticAt_cgf
      (mem_exp_interior_of_continuous (sunHaar 2) continuous_halfTrace x)).differentiableAt.hasDerivAt
    rw [deriv_cgf_halfTrace_eq_wilsonNormalizedCoeff] at h
    exact h
  have hR : HasDerivAt R (deriv R t) t := by
    have ha := (analyticAt_cgf
      (mem_exp_interior_of_continuous (sunHaar 2) continuous_halfTrace t)).deriv
    rw [funext deriv_cgf_halfTrace_eq_wilsonNormalizedCoeff] at ha
    exact ha.differentiableAt.hasDerivAt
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
  have hf : Continuous f := continuous_su2StapleObservable A
  have hf0 := mem_exp_interior_of_continuous μ hf 0
  have hmean := deriv_cgf_zero hf0
  have hvar := variance_tilted_mul hf0
  have htilt : μ.tilted (0 * f ·) = μ := by
    simpa only [zero_mul] using tilted_const μ 0
  rw [htilt, iteratedDeriv_succ, iteratedDeriv_one, hDnear.deriv_eq, hD2] at hvar
  constructor
  · simpa [Measure.real, hD0] using hmean.symm
  · rw [hd0, hr0] at hvar
    convert hvar using 1
    ring

private theorem halfTrace_haar_mean :
    (∫ g : SUN 2, halfTrace g ∂(sunHaar 2)) = 0 := by
  have h := integral_spinCharacter_mul 1 0
  simp only [spinCharacter_one, spinCharacter_zero, mul_one,
    ite_eq_right (by decide : (1 : ℕ) ≠ 0)] at h
  have he : (fun g : SUN 2 => g.1.trace.re) = fun g => 2 * halfTrace g := by
    funext g
    unfold halfTrace
    ring
  rw [he, integral_const_mul] at h
  linarith

private theorem halfTrace_haar_second :
    (∫ g : SUN 2, halfTrace g ^ 2 ∂(sunHaar 2)) = 1 / 4 := by
  have h := integral_spinCharacter_mul 1 1
  norm_num [spinCharacter_one] at h
  have he : (fun g : SUN 2 => g.1.trace.re * g.1.trace.re) =
      fun g => 4 * halfTrace g ^ 2 := by
    funext g
    unfold halfTrace
    ring
  rw [he, integral_const_mul] at h
  linarith

@[simp] theorem su2VmfMeasure_zero (V : SUN 2) :
    su2VmfMeasure 0 V = sunHaar 2 := by
  simp [su2VmfMeasure]

/-- At zero concentration the native Haar covariance is isotropic, with
each of its four real quaternion coordinates having variance 1/4. -/
theorem su2_vmf_mean_variance_zero (A : Matrix (Fin 2) (Fin 2) ℂ)
    (h11 : A 1 1 = star (A 0 0)) (h10 : A 1 0 = -star (A 0 1))
    (V : SUN 2) :
    (∫ g : SUN 2, su2StapleObservable A g ∂(su2VmfMeasure 0 V)) = 0 ∧
    Var[su2StapleObservable A; su2VmfMeasure 0 V] = A.det.re / 4 := by
  obtain ⟨W, hW⟩ := su2_matrix_polar_of_entries A h11 h10
  let κ := Real.sqrt (‖A 0 0‖ ^ 2 + ‖A 0 1‖ ^ 2)
  have hA : A = (κ : ℂ) • W.1 := hW
  have hdet : A.det.re = κ ^ 2 := by
    have hWu : W.1.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp W.2).2
    rw [hA, Matrix.det_smul, Fintype.card_fin, hWu, mul_one, ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hf : su2StapleObservable A = fun g => κ * halfTrace (g * W) :=
    funext (su2StapleObservable_polar W hA)
  have hm : (∫ g : SUN 2, su2StapleObservable A g ∂(sunHaar 2)) = 0 := by
    rw [hf, integral_const_mul, integral_mul_right_eq_self, halfTrace_haar_mean, mul_zero]
  rw [su2VmfMeasure_zero]
  refine ⟨hm, ?_⟩
  rw [variance_eq_integral (continuous_su2StapleObservable A).measurable.aemeasurable, hm, hf]
  simp only [sub_zero, mul_pow]
  rw [integral_const_mul, integral_mul_right_eq_self (fun g : SUN 2 => halfTrace g ^ 2),
    halfTrace_haar_second, hdet]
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
