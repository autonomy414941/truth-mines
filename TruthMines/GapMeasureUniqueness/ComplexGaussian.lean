/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Integration
public import TruthMines.GapMeasureUniqueness.UnitaryHaar

/-!
# Complex Gaussian Measures, Characteristic Functions, and the Haar–Gaussian Sphere Bridge

This module develops the exact measure-theoretic properties of `stdComplexGaussianI ι` and
`complexGaussian A`:

* Unitary invariance of `stdComplexGaussianI ι` (`stdComplexGaussianI_map_unitary`) and atomlessness
  at `0` (`stdComplexGaussianI_singleton_zero`) for nonempty `ι`.
* **Haar–Gaussian Sphere Bridge** (`map_unitaryRightHaar_apply_eq`): for any unit vector `v₀` on
  `EuclideanSpace ℂ ι` (`[Nonempty ι]`), the pushforward of `unitaryRightHaar ι` under
  `U ↦ U • v₀` equals the pushforward of `stdComplexGaussianI ι` under radial normalization.
* Orthonormal real coordinate representation (`stdComplexGaussianI_eq_map_pi`), second moments
  (`integral_coord_mul_star_stdComplexGaussianI`, `integral_norm_sq_stdComplexGaussianI`), fourth
  radial moment (`integral_norm_sq_sub_card_sq_stdComplexGaussianI`), and the elementary radial
  normalization concentration bound (`integral_norm_proj_sub_scaled_sq_le`):
  `∫ z, ‖genProjSphereVec z - (√|ι|)⁻¹ • z‖² ∂(stdComplexGaussianI ι) ≤ 1 / |ι|`.
* Characteristic function characterization of `complexGaussian A` for positive semidefinite `A`
  (`charFun_complexGaussian`, `eq_complexGaussian_of_charFun`) together with unitary covariance and
  bipartite partial-inner-product projection (`complexGaussian_map_partialInnerRight`).
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Metric Set Finset
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder ENNReal NNReal

namespace TruthMines.GapMeasureUniqueness

section GeneralIndexGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Standard circularly symmetric complex Gaussian measure `CN(0, I_ι)` on `EuclideanSpace ℂ ι`:
pushforward of real `stdGaussian` (`N(0, I_{2|ι|})` with unit variance on each real coordinate)
under `(1 / √2) • ·`, so each complex coordinate has independent `N(0, 1/2)` real and imaginary
parts (`𝔼[|z_i|²] = 1/2 + 1/2 = 1`) and real-inner-product characteristic function
`𝔼[exp(i ⟨z, t⟩_ℝ)] = exp(-‖t‖² / 4)`. -/
noncomputable def stdComplexGaussianI (ι : Type*) [Fintype ι] : Measure (EuclideanSpace ℂ ι) :=
  (stdGaussian (EuclideanSpace ℂ ι)).map (fun x : EuclideanSpace ℂ ι => ((1 / Real.sqrt 2 : ℝ) • x))

theorem stdComplexGaussian_eq_I (d : ℕ) : stdComplexGaussian d = stdComplexGaussianI (Fin d) := rfl

/-- Scaling `x ↦ (1 / √2) • x` as a continuous `ℝ`-linear map on `EuclideanSpace ℂ ι`. -/
noncomputable def invSqrtTwoCLM (ι : Type*) [Fintype ι] :
    EuclideanSpace ℂ ι →L[ℝ] EuclideanSpace ℂ ι :=
  (1 / Real.sqrt 2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℂ ι)

omit [DecidableEq ι] in
theorem stdComplexGaussianI_eq_map_clm :
    stdComplexGaussianI ι = (stdGaussian (EuclideanSpace ℂ ι)).map (invSqrtTwoCLM ι) := rfl

instance instIsGaussianStdComplexGaussianI : IsGaussian (stdComplexGaussianI ι) := by
  rw [stdComplexGaussianI_eq_map_clm]
  infer_instance

instance instIsProbabilityMeasureStdComplexGaussianI :
    IsProbabilityMeasure (stdComplexGaussianI ι) :=
  inferInstance

omit [DecidableEq ι] in
theorem real_inner_eq_re_complex_inner (u v : EuclideanSpace ℂ ι) :
    inner ℝ u v = (inner ℂ u v).re := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.inner, mul_comm]

omit [DecidableEq ι] in
theorem charFun_stdComplexGaussianI (t : EuclideanSpace ℂ ι) :
    charFun (stdComplexGaussianI ι) t = Complex.exp (- ((‖t‖ ^ 2 : ℝ) : ℂ) / 4) := by
  rw [charFun_apply, stdComplexGaussianI,
    integral_map (Measurable.aemeasurable (by fun_prop))
      (Measurable.aestronglyMeasurable (by fun_prop))]
  have hinner : ∀ x : EuclideanSpace ℂ ι,
      inner ℝ ((1 / Real.sqrt 2 : ℝ) • x) t = inner ℝ x ((1 / Real.sqrt 2 : ℝ) • t) := by
    intro x
    rw [real_inner_smul_left, real_inner_smul_right]
  simp_rw [hinner, ← charFun_apply, charFun_stdGaussian]
  congr 1
  have hsq : ((‖(1 / Real.sqrt 2 : ℝ) • t‖ : ℝ) ^ 2 : ℝ) = ‖t‖ ^ 2 / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), mul_pow, one_div, inv_pow,
      Real.sq_sqrt (by norm_num)]
    ring
  have hcast : ((‖(1 / Real.sqrt 2 : ℝ) • t‖ : ℂ) ^ 2) = (((‖t‖ ^ 2 / 2 : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_pow, hsq]
  rw [hcast]
  push_cast
  ring

/-- `stdComplexGaussianI ι` is invariant under every unitary matrix `U ∈ U(ι)`. -/
theorem stdComplexGaussianI_map_unitary (U : Matrix.unitaryGroup ι ℂ) :
    (stdComplexGaussianI ι).map (genMatApply U.1) = stdComplexGaussianI ι := by
  let e : EuclideanSpace ℂ ι ≃ₗᵢ[ℝ] EuclideanSpace ℂ ι := unitaryToRealLinearIsometryEquiv U
  have hmeas_U : Measurable (genMatApply U.1) := e.continuous.measurable
  have hmeas_s : Measurable (fun x : EuclideanSpace ℂ ι => ((1 / Real.sqrt 2 : ℝ) • x)) := by
    fun_prop
  unfold stdComplexGaussianI
  rw [Measure.map_map hmeas_U hmeas_s]
  have hcomm : (genMatApply U.1 ∘ fun x : EuclideanSpace ℂ ι => ((1 / Real.sqrt 2 : ℝ) • x)) =
      ((fun x : EuclideanSpace ℂ ι => ((1 / Real.sqrt 2 : ℝ) • x)) ∘ ⇑e) := by
    ext1 x
    exact genMatApply_smul_real U.1 (1 / Real.sqrt 2) x
  rw [hcomm, ← Measure.map_map hmeas_s e.continuous.measurable, stdGaussian_map e]

/-! ## Explicit `ℝ`-orthonormal basis representation of `stdComplexGaussianI ι` -/

/-- Standard real-and-imaginary `ℝ`-orthonormal family on `EuclideanSpace ℂ ι` indexed by
`ι × Fin 2`: `(i, 0)` is `e_i` and `(i, 1)` is `I • e_i`. -/
noncomputable def reImVec (p : ι × Fin 2) : EuclideanSpace ℂ ι :=
  if p.2 = 0 then EuclideanSpace.single p.1 1 else EuclideanSpace.single p.1 Complex.I

theorem orthonormal_reImVec : Orthonormal ℝ (reImVec (ι := ι)) := by
  rw [orthonormal_iff_ite]
  intro p q
  rw [real_inner_eq_re_complex_inner]
  rcases p with ⟨i, a⟩
  rcases q with ⟨j, b⟩
  by_cases hij : i = j <;> fin_cases a <;> fin_cases b <;>
    simp [reImVec, EuclideanSpace.inner_single_left, hij, eq_comm]

/-- `ℝ`-orthonormal basis of `EuclideanSpace ℂ ι` indexed by `ι × Fin 2`. -/
noncomputable def reImOrthonormalBasis (ι : Type*) [Fintype ι] [DecidableEq ι] :
    OrthonormalBasis (ι × Fin 2) ℝ (EuclideanSpace ℂ ι) :=
  OrthonormalBasis.mk (orthonormal_reImVec (ι := ι))
    (by
      intro v _
      have hv : v = ∑ p : ι × Fin 2,
          (if p.2 = 0 then (v.ofLp p.1).re else (v.ofLp p.1).im) • reImVec p := by
        ext i
        rw [Fintype.sum_prod_type]
        have hsum : (∑ j : ι, ∑ a : Fin 2,
            ((if a = 0 then (v.ofLp j).re else (v.ofLp j).im) • reImVec (j, a)).ofLp i) =
            ((v.ofLp i).re : ℂ) + ((v.ofLp i).im : ℂ) * Complex.I := by
          rw [Finset.sum_eq_single i]
          · rw [Fin.sum_univ_two]
            simp [reImVec, Complex.real_smul]
          · intro j _ hji
            rw [Fin.sum_univ_two]
            simp [reImVec, hji.symm]
          · intro hi; exact False.elim (hi (Finset.mem_univ i))
        simpa [Complex.re_add_im] using hsum.symm
      rw [hv]
      exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩))

/-- Map assembling `2 |ι|` standard real Gaussians into `ℂ^ι` scaled by `1 / √2`. -/
noncomputable def fromRealGaussianPi (x : ι × Fin 2 → ℝ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i : ι =>
    ((x (i, 0) / Real.sqrt 2 : ℝ) : ℂ) + ((x (i, 1) / Real.sqrt 2 : ℝ) : ℂ) * Complex.I

omit [DecidableEq ι] in
@[fun_prop]
theorem measurable_fromRealGaussianPi : Measurable (fromRealGaussianPi (ι := ι)) := by
  refine (PiLp.continuous_toLp 2 (fun _ : ι => ℂ)).measurable.comp ?_
  rw [measurable_pi_iff]
  intro i
  have h0 : Measurable fun x : ι × Fin 2 → ℝ => x (i, 0) := measurable_pi_apply (i, 0)
  have h1 : Measurable fun x : ι × Fin 2 → ℝ => x (i, 1) := measurable_pi_apply (i, 1)
  exact ((Complex.continuous_ofReal.measurable.comp (h0.div_const _)).add
    ((Complex.continuous_ofReal.measurable.comp (h1.div_const _)).mul_const _))

omit [Fintype ι] [DecidableEq ι] in
theorem norm_sq_fromRealGaussianPi_apply (x : ι × Fin 2 → ℝ) (i : ι) :
    ‖(fromRealGaussianPi x).ofLp i‖ ^ 2 = (x (i, 0) ^ 2 + x (i, 1) ^ 2) / 2 := by
  rw [← Complex.normSq_eq_norm_sq]
  have hs2 : (Real.sqrt 2)⁻¹ ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num), one_div]
  simp only [fromRealGaussianPi, Complex.normSq_apply, Complex.add_re, Complex.ofReal_re,
    Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero,
    add_zero, Complex.add_im, Complex.mul_im, zero_add]
  ring_nf
  rw [hs2]
  ring

theorem stdComplexGaussianI_eq_map_pi :
    stdComplexGaussianI ι =
      (Measure.pi fun _ : ι × Fin 2 => gaussianReal 0 1).map (fromRealGaussianPi (ι := ι)) := by
  unfold stdComplexGaussianI
  rw [stdGaussian_eq_map_pi_orthonormalBasis (reImOrthonormalBasis ι),
    Measure.map_map (by fun_prop)
      ((Finset.measurable_sum _ fun p _ => (measurable_pi_apply p).smul_const _))]
  congr 1
  ext1 x
  ext i
  simp only [Function.comp_apply, PiLp.smul_apply, reImOrthonormalBasis, OrthonormalBasis.coe_mk,
    fromRealGaussianPi]
  rw [Fintype.sum_prod_type]
  have hsum : (∑ j : ι, ∑ a : Fin 2, (x (j, a) • reImVec (j, a)).ofLp i) =
      (x (i, 0) : ℂ) + (x (i, 1) : ℂ) * Complex.I := by
    rw [Finset.sum_eq_single i]
    · rw [Fin.sum_univ_two]
      simp [reImVec, Complex.real_smul]
    · intro j _ hji
      rw [Fin.sum_univ_two]
      simp [reImVec, hji.symm]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hpush : (∑ j : ι, ∑ a : Fin 2, x (j, a) • reImVec (j, a)).ofLp i =
      ∑ j : ι, ∑ a : Fin 2, (x (j, a) • reImVec (j, a)).ofLp i := by
    simp
  rw [hpush, Complex.real_smul, hsum]
  push_cast
  ring

theorem stdComplexGaussianI_singleton_zero [Nonempty ι] :
    (stdComplexGaussianI ι) ({0} : Set (EuclideanSpace ℂ ι)) = 0 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [stdComplexGaussianI_eq_map_pi,
    Measure.map_apply measurable_fromRealGaussianPi (measurableSet_singleton 0)]
  have hsub : fromRealGaussianPi ⁻¹' ({0} : Set (EuclideanSpace ℂ ι)) ⊆
      (fun x : ι × Fin 2 → ℝ => x (i₀, 0)) ⁻¹' ({0} : Set ℝ) := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx ⊢
    have hre := congr_arg Complex.re (congr_fun (congr_arg WithLp.ofLp hx) i₀)
    simp only [fromRealGaussianPi, WithLp.ofLp_zero, Pi.zero_apply, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, Complex.ofReal_im,
      Complex.I_im, mul_one, sub_zero, add_zero, Complex.zero_re] at hre
    have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    exact (div_eq_zero_iff.mp hre).resolve_right hs2
  refine measure_mono_null hsub ?_
  have hpres : MeasurePreserving (fun x : ι × Fin 2 → ℝ => x (i₀, 0))
      (Measure.pi fun _ : ι × Fin 2 => gaussianReal 0 1) (gaussianReal 0 1) :=
    MeasureTheory.measurePreserving_eval _ (i₀, 0)
  rw [← Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton 0), hpres.map_eq]
  have : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  exact measure_singleton 0

/-! ## The Haar–Gaussian Sphere Bridge on `EuclideanSpace ℂ ι` -/

/-- Radial projection onto `Metric.sphere (0 : EuclideanSpace ℂ ι) 1` for nonempty `ι`. -/
noncomputable def genProjSphere [Nonempty ι] (v : EuclideanSpace ℂ ι) :
    Metric.sphere (0 : EuclideanSpace ℂ ι) 1 :=
  if hv : v = 0 then ⟨EuclideanSpace.single (Classical.arbitrary ι) 1, by simp⟩
  else ⟨(‖v‖⁻¹ : ℝ) • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]⟩

theorem genProjSphere_coe_of_ne_zero [Nonempty ι] {v : EuclideanSpace ℂ ι} (hv : v ≠ 0) :
    (genProjSphere v : EuclideanSpace ℂ ι) = (‖v‖⁻¹ : ℝ) • v := by
  simp [genProjSphere, hv]

@[fun_prop]
theorem measurable_genProjSphere [Nonempty ι] : Measurable (genProjSphere (ι := ι)) := by
  have hval : Measurable (fun v : EuclideanSpace ℂ ι =>
      (genProjSphere v : EuclideanSpace ℂ ι)) := by
    have heq : (fun v : EuclideanSpace ℂ ι => (genProjSphere v : EuclideanSpace ℂ ι)) =
        fun v : EuclideanSpace ℂ ι =>
          if v = 0 then EuclideanSpace.single (Classical.arbitrary ι) 1 else (‖v‖⁻¹ : ℝ) • v := by
      ext1 v
      by_cases hv : v = 0 <;> simp [genProjSphere, hv]
    rw [heq]
    exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (measurable_id.norm.inv.smul measurable_id)
  exact hval.subtype_mk

/-- Action of `U ∈ U(ι)` on `Metric.sphere (0 : EuclideanSpace ℂ ι) 1`. -/
def genUnitarySphereAct (U : Matrix.unitaryGroup ι ℂ)
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ ι) 1) :
    Metric.sphere (0 : EuclideanSpace ℂ ι) 1 :=
  ⟨genMatApply U.1 ψ.1, by
    rw [mem_sphere_zero_iff_norm, norm_unitary_genMatApply]
    exact mem_sphere_zero_iff_norm.mp ψ.2⟩

@[fun_prop]
theorem continuous_genUnitarySphereAct_pair :
    Continuous (fun p : Matrix.unitaryGroup ι ℂ × Metric.sphere (0 : EuclideanSpace ℂ ι) 1 =>
      genUnitarySphereAct p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  refine (PiLp.continuous_toLp 2 (fun _ : ι => ℂ)).comp ?_
  rw [continuous_pi_iff]
  intro i
  refine continuous_finsetSum Finset.univ fun j _ => ?_
  have hU : Continuous (fun p : Matrix.unitaryGroup ι ℂ ×
      Metric.sphere (0 : EuclideanSpace ℂ ι) 1 => (p.1 : Matrix ι ι ℂ)) :=
    (continuous_subtype_val (p := fun A : Matrix ι ι ℂ => A ∈ Matrix.unitaryGroup ι ℂ)).comp
      continuous_fst
  have h1 : Continuous (fun p : Matrix.unitaryGroup ι ℂ ×
      Metric.sphere (0 : EuclideanSpace ℂ ι) 1 => p.1.1 i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp hU)
  have h2 : Continuous (fun p : Matrix.unitaryGroup ι ℂ ×
      Metric.sphere (0 : EuclideanSpace ℂ ι) 1 => p.2.1.ofLp j) :=
    (PiLp.continuous_apply 2 (fun _ : ι => ℂ) j).comp
      (continuous_subtype_val.comp continuous_snd)
  exact h1.mul h2

@[fun_prop]
theorem measurable_genUnitarySphereAct (U : Matrix.unitaryGroup ι ℂ) :
    Measurable (genUnitarySphereAct U) :=
  (continuous_genUnitarySphereAct_pair.comp (continuous_const.prodMk continuous_id)).measurable

@[fun_prop]
theorem measurable_genUnitarySphereAct_left
    (ψ : Metric.sphere (0 : EuclideanSpace ℂ ι) 1) :
    Measurable (fun U : Matrix.unitaryGroup ι ℂ => genUnitarySphereAct U ψ) :=
  (continuous_genUnitarySphereAct_pair.comp (continuous_id.prodMk continuous_const)).measurable

/-- **Haar–Gaussian Sphere Bridge**: pushing `unitaryRightHaar ι` forward by `U ↦ U • v₀` for any
unit vector `v₀` produces the exact same measure on the unit sphere as radially projecting
`stdComplexGaussianI ι`. -/
theorem map_unitaryRightHaar_apply_eq [Nonempty ι]
    (v₀ : Metric.sphere (0 : EuclideanSpace ℂ ι) 1) :
    (unitaryRightHaar ι).map (fun U => genUnitarySphereAct U v₀) =
      (stdComplexGaussianI ι).map genProjSphere := by
  set σ : Measure (Metric.sphere (0 : EuclideanSpace ℂ ι) 1) :=
    (stdComplexGaussianI ι).map genProjSphere
  have : IsProbabilityMeasure σ :=
    ⟨by rw [Measure.map_apply measurable_genProjSphere MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hσ_inv : ∀ U : Matrix.unitaryGroup ι ℂ, σ.map (genUnitarySphereAct U) = σ := by
    intro U
    dsimp only [σ]
    have hmeasU : Measurable (genMatApply U.1) :=
      (unitaryToRealLinearIsometryEquiv U).continuous.measurable
    conv_rhs => rw [← stdComplexGaussianI_map_unitary U]
    rw [Measure.map_map (measurable_genUnitarySphereAct U) measurable_genProjSphere,
      Measure.map_map measurable_genProjSphere hmeasU]
    refine Measure.map_congr ?_
    have h0 : ∀ᵐ z ∂(stdComplexGaussianI ι), z ≠ 0 := by
      rw [ae_iff]
      simpa using stdComplexGaussianI_singleton_zero (ι := ι)
    filter_upwards [h0] with z hz
    have hUz : genMatApply U.1 z ≠ 0 := by
      intro h0'
      have : ‖z‖ = 0 := by rw [← norm_unitary_genMatApply U z, h0', norm_zero]
      exact hz (norm_eq_zero.mp this)
    ext1
    simp only [Function.comp_apply, genUnitarySphereAct]
    rw [genProjSphere_coe_of_ne_zero hz, genProjSphere_coe_of_ne_zero hUz,
      norm_unitary_genMatApply, genMatApply_smul_real]
  ext s hs
  rw [Measure.map_apply (measurable_genUnitarySphereAct_left v₀) hs]
  have h1 : σ s = ∫⁻ U : Matrix.unitaryGroup ι ℂ, σ.map (genUnitarySphereAct U) s
      ∂(unitaryRightHaar ι) := by
    simp_rw [hσ_inv]
    simp
  rw [h1]
  simp_rw [Measure.map_apply (measurable_genUnitarySphereAct _) hs]
  have hprod :
      ∫⁻ U : Matrix.unitaryGroup ι ℂ, σ (genUnitarySphereAct U ⁻¹' s) ∂(unitaryRightHaar ι) =
        ∫⁻ w : Metric.sphere (0 : EuclideanSpace ℂ ι) 1,
          (unitaryRightHaar ι) ((fun U => genUnitarySphereAct U w) ⁻¹' s) ∂σ := by
    have hmeas_ind : Measurable (fun p : Matrix.unitaryGroup ι ℂ ×
        Metric.sphere (0 : EuclideanSpace ℂ ι) 1 =>
          Set.indicator s (1 : Metric.sphere (0 : EuclideanSpace ℂ ι) 1 → ℝ≥0∞)
            (genUnitarySphereAct p.1 p.2)) :=
      (measurable_one.indicator hs).comp continuous_genUnitarySphereAct_pair.measurable
    calc
      ∫⁻ U, σ (genUnitarySphereAct U ⁻¹' s) ∂(unitaryRightHaar ι)
          = ∫⁻ U, (∫⁻ w, Set.indicator s (1 : Metric.sphere (0 : EuclideanSpace ℂ ι) 1 → ℝ≥0∞)
              (genUnitarySphereAct U w) ∂σ) ∂(unitaryRightHaar ι) := by
            congr 1; ext1 U
            have hpre := lintegral_indicator_one
              (μ := σ) (hs.preimage (measurable_genUnitarySphereAct U))
            exact hpre.symm
      _ = ∫⁻ w, (∫⁻ U, Set.indicator s (1 : Metric.sphere (0 : EuclideanSpace ℂ ι) 1 → ℝ≥0∞)
            (genUnitarySphereAct U w) ∂(unitaryRightHaar ι)) ∂σ :=
            lintegral_lintegral_swap hmeas_ind.aemeasurable
      _ = ∫⁻ w, (unitaryRightHaar ι) ((fun U => genUnitarySphereAct U w) ⁻¹' s) ∂σ := by
            congr 1; ext1 w
            exact lintegral_indicator_one
              (μ := unitaryRightHaar ι) (hs.preimage (measurable_genUnitarySphereAct_left w))
  rw [hprod]
  have hconst : ∀ w : Metric.sphere (0 : EuclideanSpace ℂ ι) 1,
      (unitaryRightHaar ι) ((fun U => genUnitarySphereAct U w) ⁻¹' s) =
        (unitaryRightHaar ι) ((fun U => genUnitarySphereAct U v₀) ⁻¹' s) := by
    intro w
    obtain ⟨V, hV⟩ := exists_unitary_apply_eq
      (mem_sphere_zero_iff_norm.mp v₀.2) (mem_sphere_zero_iff_norm.mp w.2)
    have hact : ∀ U : Matrix.unitaryGroup ι ℂ,
        genUnitarySphereAct U w = genUnitarySphereAct (U * V) v₀ := by
      intro U
      ext1
      change genMatApply U.1 w.1 = genMatApply (U.1 * V.1) v₀.1
      rw [genMatApply_mul, hV]
    have hpre : ((fun U => genUnitarySphereAct U w) ⁻¹' s) =
        (fun U => U * V) ⁻¹' ((fun U => genUnitarySphereAct U v₀) ⁻¹' s) := by
      ext U; simp [hact]
    rw [hpre, ← Measure.map_apply (continuous_mul_const V).measurable
      (hs.preimage (measurable_genUnitarySphereAct_left v₀)), unitaryRightHaar_map_mul_right]
  simp_rw [hconst]
  simp

/-! ## Moments and radial normalization concentration of `stdComplexGaussianI ι` -/

private theorem integral_pow_two_gaussianReal_zero_one :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv
  simpa using hv

private theorem integral_pow_four_gaussianReal_zero_one :
    ∫ x : ℝ, x ^ 4 ∂(gaussianReal 0 1) = 3 := by
  have hmgf := (iteratedDeriv_mgf_zero (μ := gaussianReal 0 1) (X := fun x : ℝ => x)
    (by simp) 4).symm
  simp only [Pi.pow_apply] at hmgf
  rw [hmgf, mgf_fun_id_gaussianReal]
  simp only [zero_mul, NNReal.coe_one, one_mul, zero_add]
  have hd1 : deriv (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
      fun t : ℝ => t * Real.exp (t ^ 2 / 2) := by
    ext t; rw [_root_.deriv_exp (by fun_prop)]
    have : deriv (fun s : ℝ => s ^ 2 / 2) t = t := by
      simp [deriv_div_const]
    rw [this]; ring
  have hd2 : deriv (fun t : ℝ => t * Real.exp (t ^ 2 / 2)) =
      fun t : ℝ => (t ^ 2 + 1) * Real.exp (t ^ 2 / 2) := by
    ext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), hd1, deriv_id'']
    ring
  have hd3 : deriv (fun t : ℝ => (t ^ 2 + 1) * Real.exp (t ^ 2 / 2)) =
      fun t : ℝ => (t ^ 3 + 3 * t) * Real.exp (t ^ 2 / 2) := by
    ext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), hd1]
    have : deriv (fun s : ℝ => s ^ 2 + 1) t = 2 * t := by simp
    rw [this]; ring
  have hd4 : deriv (fun t : ℝ => (t ^ 3 + 3 * t) * Real.exp (t ^ 2 / 2)) =
      fun t : ℝ => (t ^ 4 + 6 * t ^ 2 + 3) * Real.exp (t ^ 2 / 2) := by
    ext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), hd1]
    have : deriv (fun s : ℝ => s ^ 3 + 3 * s) t = 3 * t ^ 2 + 3 := by
      rw [deriv_fun_add (by fun_prop) (by fun_prop)]
      simp
    rw [this]; ring
  rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_one,
    hd1, hd2, hd3, hd4]
  norm_num

private theorem integrable_pow_gaussianReal_zero_one (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hmem := memLp_id_gaussianReal (μ := 0) (v := 1) (k : ℝ≥0)
    have hint := hmem.integrable_norm_rpow (by exact_mod_cast hk) (by simp)
    refine hint.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    simp [Real.norm_eq_abs]

omit [DecidableEq ι] in
private theorem integrable_comp_eval_gaussianReal_pi (p : ι × Fin 2) {g : ℝ → ℝ}
    (hg : Integrable g (gaussianReal 0 1)) :
    Integrable (fun x : ι × Fin 2 → ℝ => g (x p))
      (Measure.pi fun _ : ι × Fin 2 => gaussianReal 0 1) :=
  (MeasureTheory.measurePreserving_eval (fun _ : ι × Fin 2 => gaussianReal 0 1)
    p).integrable_comp_of_integrable hg

omit [DecidableEq ι] in
private theorem integral_comp_eval_gaussianReal_pi (p : ι × Fin 2) {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g (gaussianReal 0 1)) :
    ∫ x : ι × Fin 2 → ℝ, g (x p) ∂(Measure.pi fun _ : ι × Fin 2 => gaussianReal 0 1) =
      ∫ t : ℝ, g t ∂(gaussianReal 0 1) := by
  have hpres : MeasurePreserving (fun x : ι × Fin 2 → ℝ => x p)
      (Measure.pi fun _ : ι × Fin 2 => gaussianReal 0 1) (gaussianReal 0 1) :=
    MeasureTheory.measurePreserving_eval (fun _ : ι × Fin 2 => gaussianReal 0 1) p
  have hmeas : Measurable (fun x : ι × Fin 2 → ℝ => x p) := measurable_pi_apply p
  rw [← hpres.map_eq] at hg
  conv_rhs => rw [← hpres.map_eq]
  exact (integral_map hmeas.aemeasurable hg).symm

/-- Exact second-moment covariance of `stdComplexGaussianI ι`:
`∫ z, z_i * conj(z_j) ∂(stdComplexGaussianI ι) = δ_{i,j}`. -/
theorem integral_coord_mul_star_stdComplexGaussianI (i j : ι) :
    ∫ z : EuclideanSpace ℂ ι, z.ofLp i * star (z.ofLp j) ∂(stdComplexGaussianI ι) =
      if i = j then 1 else 0 := by
  let ν := Measure.pi fun _ : ι × Fin 2 => gaussianReal 0 1
  rw [stdComplexGaussianI_eq_map_pi,
    integral_map measurable_fromRealGaussianPi.aemeasurable (by
      have hcont : Continuous (fun z : EuclideanSpace ℂ ι => z.ofLp i * star (z.ofLp j)) :=
        (PiLp.continuous_apply 2 _ i).mul (continuous_star.comp (PiLp.continuous_apply 2 _ j))
      exact hcont.aestronglyMeasurable)]
  have hint1 : ∀ p : ι × Fin 2, Integrable (fun x : ι × Fin 2 → ℝ => x p) ν := fun p =>
    (integrable_comp_eval_gaussianReal_pi p (integrable_pow_gaussianReal_zero_one 1)).congr
      (ae_of_all _ fun x => by simp)
  have hint2 : ∀ p : ι × Fin 2, Integrable (fun x : ι × Fin 2 → ℝ => (x p) ^ 2) ν := fun p =>
    integrable_comp_eval_gaussianReal_pi p (integrable_pow_gaussianReal_zero_one 2)
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hnorm : ∀ x : ι × Fin 2 → ℝ,
        (fromRealGaussianPi x).ofLp i * star ((fromRealGaussianPi x).ofLp i) =
          (((x (i, 0) ^ 2 + x (i, 1) ^ 2) / 2 : ℝ) : ℂ) := by
      intro x
      rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
        norm_sq_fromRealGaussianPi_apply]
    simp_rw [hnorm]
    rw [integral_complex_ofReal]
    have hrew : (∫ x, (x (i, 0) ^ 2 + x (i, 1) ^ 2) / 2 ∂ν) =
        ((∫ x, x (i, 0) ^ 2 ∂ν) + (∫ x, x (i, 1) ^ 2 ∂ν)) / 2 := by
      rw [integral_div, integral_add (hint2 (i, 0)) (hint2 (i, 1))]
    rw [hrew,
      integral_comp_eval_gaussianReal_pi (i, 0) (g := fun t : ℝ => t ^ 2) (by fun_prop),
      integral_comp_eval_gaussianReal_pi (i, 1) (g := fun t : ℝ => t ^ 2) (by fun_prop),
      integral_pow_two_gaussianReal_zero_one]
    norm_num
  · simp only [hij, ↓reduceIte]
    have hind : ∀ (a b : Fin 2),
        IndepFun (fun x : ι × Fin 2 → ℝ => x (i, a)) (fun x : ι × Fin 2 → ℝ => x (j, b)) ν := by
      intro a b
      have hne : (i, a) ≠ (j, b) := fun h => hij (congr_arg Prod.fst h)
      exact (iIndepFun_pi (μ := fun _ : ι × Fin 2 => gaussianReal 0 1)
        (fun _ => measurable_id.aemeasurable)).indepFun hne
    have hprod_zero : ∀ (a b : Fin 2),
        ∫ x : ι × Fin 2 → ℝ, x (i, a) * x (j, b) ∂ν = 0 := by
      intro a b
      rw [(hind a b).integral_fun_mul_eq_mul_integral
        (hint1 (i, a)).aestronglyMeasurable (hint1 (j, b)).aestronglyMeasurable]
      have hzero : ∫ x : ι × Fin 2 → ℝ, x (i, a) ∂ν = 0 := by
        rw [integral_comp_eval_gaussianReal_pi (i, a) (g := fun t : ℝ => t) (by fun_prop)]
        exact integral_id_gaussianReal
      rw [hzero, zero_mul]
    have hint_prod : ∀ (a b : Fin 2),
        Integrable (fun x : ι × Fin 2 → ℝ => x (i, a) * x (j, b)) ν := fun a b =>
      (hind a b).integrable_bilin (hint1 (i, a)) (hint1 (j, b)) (ContinuousLinearMap.mul ℝ ℝ)
    have hexp : ∀ x : ι × Fin 2 → ℝ,
        (fromRealGaussianPi x).ofLp i * star ((fromRealGaussianPi x).ofLp j) =
          ((((x (i, 0) * x (j, 0) + x (i, 1) * x (j, 1)) / 2 : ℝ) : ℂ) +
            (((x (i, 1) * x (j, 0) - x (i, 0) * x (j, 1)) / 2 : ℝ) : ℂ) * Complex.I) := by
      intro x
      simp only [fromRealGaussianPi, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
        Complex.conj_I]
      have hs2 : (Real.sqrt 2) ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
      apply Complex.ext
      · simp [div_mul_div_comm, ← sq, hs2]; ring
      · simp [div_mul_div_comm, ← sq, hs2]; ring
    simp_rw [hexp]
    have hre_int : Integrable (fun x : ι × Fin 2 → ℝ =>
        (((x (i, 0) * x (j, 0) + x (i, 1) * x (j, 1)) / 2 : ℝ) : ℂ)) ν :=
      (((hint_prod 0 0).add (hint_prod 1 1)).div_const 2).ofReal
    have him_int : Integrable (fun x : ι × Fin 2 → ℝ =>
        (((x (i, 1) * x (j, 0) - x (i, 0) * x (j, 1)) / 2 : ℝ) : ℂ) * Complex.I) ν :=
      (((hint_prod 1 0).sub (hint_prod 0 1)).div_const 2).ofReal.mul_const Complex.I
    rw [integral_add hre_int him_int, integral_mul_const, integral_complex_ofReal,
      integral_complex_ofReal, integral_div, integral_div,
      integral_add (hint_prod 0 0) (hint_prod 1 1),
      integral_sub (hint_prod 1 0) (hint_prod 0 1),
      hprod_zero 0 0, hprod_zero 1 1, hprod_zero 1 0, hprod_zero 0 1]
    simp

theorem integrable_norm_sq_stdComplexGaussianI :
    Integrable (fun z : EuclideanSpace ℂ ι => ‖z‖ ^ 2) (stdComplexGaussianI ι) := by
  rw [stdComplexGaussianI_eq_map_pi,
    integrable_map_measure (by fun_prop) measurable_fromRealGaussianPi.aemeasurable]
  have heq : (fun z : EuclideanSpace ℂ ι => ‖z‖ ^ 2) ∘ fromRealGaussianPi =
      fun x : ι × Fin 2 → ℝ => ∑ i : ι, (x (i, 0) ^ 2 + x (i, 1) ^ 2) / 2 := by
    ext1 x
    simp only [Function.comp_apply, EuclideanSpace.norm_sq_eq, norm_sq_fromRealGaussianPi_apply]
  rw [heq]
  refine integrable_finsetSum _ fun i _ => ?_
  exact ((integrable_comp_eval_gaussianReal_pi (i, 0) (integrable_pow_gaussianReal_zero_one 2)).add
    (integrable_comp_eval_gaussianReal_pi (i, 1)
      (integrable_pow_gaussianReal_zero_one 2))).div_const 2

theorem integral_norm_sq_stdComplexGaussianI :
    ∫ z : EuclideanSpace ℂ ι, ‖z‖ ^ 2 ∂(stdComplexGaussianI ι) = (Fintype.card ι : ℝ) := by
  have hsum : ∀ z : EuclideanSpace ℂ ι, ‖z‖ ^ 2 = ∑ i : ι, ‖z.ofLp i‖ ^ 2 :=
    fun z => EuclideanSpace.norm_sq_eq z
  simp_rw [hsum]
  rw [integral_finsetSum]
  · have hcoord : ∀ i : ι, ∫ z : EuclideanSpace ℂ ι, ‖z.ofLp i‖ ^ 2 ∂(stdComplexGaussianI ι) = 1 := by
      intro i
      have hc := congr_arg Complex.re (integral_coord_mul_star_stdComplexGaussianI (ι := ι) i i)
      simp only [↓reduceIte, Complex.one_re] at hc
      rw [← hc]
      have hint : Integrable (fun z : EuclideanSpace ℂ ι => z.ofLp i * star (z.ofLp i))
          (stdComplexGaussianI ι) := by
        refine integrable_norm_sq_stdComplexGaussianI.mono' (by
          exact ((PiLp.continuous_apply 2 _ i).mul
            (continuous_star.comp (PiLp.continuous_apply 2 _ i))).aestronglyMeasurable)
          (ae_of_all _ fun z => ?_)
        rw [norm_mul, norm_star, ← sq, EuclideanSpace.norm_sq_eq]
        exact Finset.single_le_sum (f := fun j : ι => ‖z.ofLp j‖ ^ 2)
          (fun j _ => sq_nonneg ‖z.ofLp j‖) (Finset.mem_univ i)
      have hre := Complex.reCLM.integral_comp_comm hint
      simp only [Complex.reCLM_apply] at hre
      rw [← hre]
      congr 1; ext1 z
      simp [Complex.mul_conj', ← Complex.ofReal_pow]
    simp_rw [hcoord, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · intro i _
    refine integrable_norm_sq_stdComplexGaussianI.mono'
      ((continuous_norm.comp (PiLp.continuous_apply 2 _ i)).pow 2).aestronglyMeasurable
      (ae_of_all _ fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (f := fun j : ι => ‖z.ofLp j‖ ^ 2)
      (fun j _ => sq_nonneg ‖z.ofLp j‖) (Finset.mem_univ i)

theorem integrable_norm_sq_sub_card_sq_stdComplexGaussianI :
    Integrable (fun z : EuclideanSpace ℂ ι => (‖z‖ ^ 2 - (Fintype.card ι : ℝ)) ^ 2)
      (stdComplexGaussianI ι) := by
  let ν := Measure.pi fun _ : ι × Fin 2 => gaussianReal 0 1
  rw [stdComplexGaussianI_eq_map_pi,
    integrable_map_measure (by fun_prop) measurable_fromRealGaussianPi.aemeasurable]
  let Y : (ι × Fin 2) → (ι × Fin 2 → ℝ) → ℝ := fun p x => (x p ^ 2 - 1) / 2
  have heq : ((fun z : EuclideanSpace ℂ ι => (‖z‖ ^ 2 - (Fintype.card ι : ℝ)) ^ 2) ∘
      fromRealGaussianPi) =
      fun x : ι × Fin 2 → ℝ => ∑ p : ι × Fin 2, ∑ q : ι × Fin 2, Y p x * Y q x := by
    ext1 x
    simp only [Function.comp_apply]
    have hdiff : ‖fromRealGaussianPi x‖ ^ 2 - (Fintype.card ι : ℝ) =
        ∑ p : ι × Fin 2, Y p x := by
      rw [Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq]
      have h2 : (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [norm_sq_fromRealGaussianPi_apply, Fin.sum_univ_two]
      dsimp only [Y]; ring
    rw [hdiff, sq, Finset.sum_mul_sum]
  rw [heq]
  have hindY : iIndepFun Y ν :=
    (iIndepFun_pi (μ := fun _ : ι × Fin 2 => gaussianReal 0 1)
      (fun _ => measurable_id.aemeasurable)).comp
      (fun _ t => (t ^ 2 - 1) / 2) (fun _ => by fun_prop)
  have hintY : ∀ p, Integrable (Y p) ν := fun p =>
    integrable_comp_eval_gaussianReal_pi p
      (((integrable_pow_gaussianReal_zero_one 2).sub (integrable_const 1)).div_const 2)
  have hintY2 : ∀ p, Integrable (fun x => (Y p x) ^ 2) ν := by
    intro p
    have h1d : Integrable (fun t : ℝ => ((t ^ 2 - 1) / 2) ^ 2) (gaussianReal 0 1) := by
      have heq1 : (fun t : ℝ => ((t ^ 2 - 1) / 2) ^ 2) =
          fun t : ℝ => (t ^ 4 - 2 * t ^ 2 + 1) / 4 := by ext t; ring
      rw [heq1]
      exact (((integrable_pow_gaussianReal_zero_one 4).sub
        ((integrable_pow_gaussianReal_zero_one 2).const_mul 2)).add
        (integrable_const 1)).div_const 4
    exact integrable_comp_eval_gaussianReal_pi p h1d
  refine integrable_finsetSum _ fun p _ => integrable_finsetSum _ fun q _ => ?_
  by_cases hpq : p = q
  · subst hpq; simpa [sq] using hintY2 p
  · exact (hindY.indepFun hpq).integrable_bilin (hintY p) (hintY q)
      (ContinuousLinearMap.mul ℝ ℝ)

/-- Exact variance of `‖z‖²` under `stdComplexGaussianI ι`:
`∫ z, (‖z‖² - |ι|)² ∂(stdComplexGaussianI ι) = |ι|`. -/
theorem integral_norm_sq_sub_card_sq_stdComplexGaussianI :
    ∫ z : EuclideanSpace ℂ ι, (‖z‖ ^ 2 - (Fintype.card ι : ℝ)) ^ 2 ∂(stdComplexGaussianI ι) =
      (Fintype.card ι : ℝ) := by
  let ν := Measure.pi fun _ : ι × Fin 2 => gaussianReal 0 1
  rw [stdComplexGaussianI_eq_map_pi,
    integral_map measurable_fromRealGaussianPi.aemeasurable (by fun_prop)]
  let Y : (ι × Fin 2) → (ι × Fin 2 → ℝ) → ℝ := fun p x => (x p ^ 2 - 1) / 2
  have heq : ∀ x : ι × Fin 2 → ℝ,
      ‖fromRealGaussianPi x‖ ^ 2 - (Fintype.card ι : ℝ) = ∑ p : ι × Fin 2, Y p x := by
    intro x
    rw [Fintype.sum_prod_type, EuclideanSpace.norm_sq_eq]
    have h2 : (Fintype.card ι : ℝ) = ∑ _i : ι, (1 : ℝ) := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [h2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_sq_fromRealGaussianPi_apply, Fin.sum_univ_two]
    dsimp only [Y]; ring
  simp_rw [heq]
  have hindY : iIndepFun Y ν :=
    (iIndepFun_pi (μ := fun _ : ι × Fin 2 => gaussianReal 0 1)
      (fun _ => measurable_id.aemeasurable)).comp
      (fun _ t => (t ^ 2 - 1) / 2) (fun _ => by fun_prop)
  have hintY : ∀ p, Integrable (Y p) ν := fun p =>
    integrable_comp_eval_gaussianReal_pi p
      (((integrable_pow_gaussianReal_zero_one 2).sub (integrable_const 1)).div_const 2)
  have hintY2 : ∀ p, Integrable (fun x => (Y p x) ^ 2) ν := by
    intro p
    have h1d : Integrable (fun t : ℝ => ((t ^ 2 - 1) / 2) ^ 2) (gaussianReal 0 1) := by
      have heq1 : (fun t : ℝ => ((t ^ 2 - 1) / 2) ^ 2) =
          fun t : ℝ => (t ^ 4 - 2 * t ^ 2 + 1) / 4 := by ext t; ring
      rw [heq1]
      exact (((integrable_pow_gaussianReal_zero_one 4).sub
        ((integrable_pow_gaussianReal_zero_one 2).const_mul 2)).add
        (integrable_const 1)).div_const 4
    exact integrable_comp_eval_gaussianReal_pi p h1d
  have hmeanY : ∀ p, ∫ x, Y p x ∂ν = 0 := by
    intro p
    rw [integral_comp_eval_gaussianReal_pi p (g := fun t : ℝ => (t ^ 2 - 1) / 2) (by fun_prop),
      integral_div,
      integral_sub (integrable_pow_gaussianReal_zero_one 2) (integrable_const 1),
      integral_pow_two_gaussianReal_zero_one, integral_const]
    simp
  have hsqY : ∀ p, ∫ x, (Y p x) ^ 2 ∂ν = 1 / 2 := by
    intro p
    rw [integral_comp_eval_gaussianReal_pi p
      (g := fun t : ℝ => ((t ^ 2 - 1) / 2) ^ 2) (by fun_prop)]
    have heq1 : (fun t : ℝ => ((t ^ 2 - 1) / 2) ^ 2) =
        fun t : ℝ => ((t ^ 4 - 2 * t ^ 2) + 1) / 4 := by ext t; ring
    rw [heq1, integral_div]
    have hsub_int : Integrable (fun t : ℝ => t ^ 4 - 2 * t ^ 2) (gaussianReal 0 1) :=
      (integrable_pow_gaussianReal_zero_one 4).sub
        ((integrable_pow_gaussianReal_zero_one 2).const_mul 2)
    rw [integral_add hsub_int (integrable_const 1),
      integral_sub (integrable_pow_gaussianReal_zero_one 4)
        ((integrable_pow_gaussianReal_zero_one 2).const_mul 2),
      integral_const_mul, integral_pow_four_gaussianReal_zero_one,
      integral_pow_two_gaussianReal_zero_one, integral_const]
    norm_num
  have hexpand : ∀ x, (∑ p : ι × Fin 2, Y p x) ^ 2 =
      ∑ p : ι × Fin 2, ∑ q : ι × Fin 2, Y p x * Y q x := by
    intro x; rw [sq, Finset.sum_mul_sum]
  simp_rw [hexpand]
  rw [integral_finsetSum]
  · have hrow : ∀ p : ι × Fin 2,
        ∫ x, (∑ q : ι × Fin 2, Y p x * Y q x) ∂ν = 1 / 2 := by
      intro p
      rw [integral_finsetSum]
      · rw [Finset.sum_eq_single p]
        · simpa [sq] using hsqY p
        · intro q _ hqp
          rw [(hindY.indepFun hqp.symm).integral_fun_mul_eq_mul_integral
            (hintY p).aestronglyMeasurable (hintY q).aestronglyMeasurable,
            hmeanY p, zero_mul]
        · intro hp; exact False.elim (hp (Finset.mem_univ p))
      · intro q _
        by_cases hpq : p = q
        · subst hpq
          convert hintY2 p using 2; ring
        · exact (hindY.indepFun hpq).integrable_bilin (hintY p) (hintY q)
            (ContinuousLinearMap.mul ℝ ℝ)
    rw [Finset.sum_congr rfl fun p _ => hrow p,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · intro p _
    refine integrable_finsetSum _ fun q _ => ?_
    by_cases hpq : p = q
    · subst hpq
      convert hintY2 p using 2; ring
    · exact (hindY.indepFun hpq).integrable_bilin (hintY p) (hintY q)
        (ContinuousLinearMap.mul ℝ ℝ)

/-- **Elementary Radial Normalization Concentration Bound**:
For nonempty finite `ι` of cardinality `D = Fintype.card ι ≥ 1`,
`∫ z, ‖(genProjSphere z : ℂ^ι) - (√D)⁻¹ • z‖² ∂(stdComplexGaussianI ι) ≤ 1 / D`. -/
theorem integral_norm_proj_sub_scaled_sq_le [Nonempty ι] :
    ∫ z : EuclideanSpace ℂ ι,
      ‖(genProjSphere z : EuclideanSpace ℂ ι) -
        ((Real.sqrt (Fintype.card ι : ℝ))⁻¹ : ℝ) • z‖ ^ 2 ∂(stdComplexGaussianI ι) ≤
      1 / (Fintype.card ι : ℝ) := by
  set D : ℝ := (Fintype.card ι : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr Fintype.card_pos
  have hsD_pos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hD_pos
  have h0 : ∀ᵐ z ∂(stdComplexGaussianI ι), z ≠ 0 := by
    rw [ae_iff]
    simpa using stdComplexGaussianI_singleton_zero (ι := ι)
  have hpt : ∀ᵐ z ∂(stdComplexGaussianI ι),
      ‖(genProjSphere z : EuclideanSpace ℂ ι) - ((Real.sqrt D)⁻¹ : ℝ) • z‖ ^ 2 ≤
        (‖z‖ ^ 2 - D) ^ 2 / D ^ 2 := by
    filter_upwards [h0] with z hz
    have hrew : (genProjSphere z : EuclideanSpace ℂ ι) - ((Real.sqrt D)⁻¹ : ℝ) • z =
        (1 - ‖z‖ / Real.sqrt D : ℝ) • (genProjSphere z : EuclideanSpace ℂ ι) := by
      rw [genProjSphere_coe_of_ne_zero hz, sub_smul, one_smul, smul_smul]
      congr 2
      have hnz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
      field_simp [hnz, hsD_pos.ne']
    rw [hrew, norm_smul, mem_sphere_zero_iff_norm.mp (genProjSphere z).2, mul_one,
      Real.norm_eq_abs, sq_abs]
    set r : ℝ := ‖z‖ / Real.sqrt D
    have hr_nonneg : 0 ≤ r := div_nonneg (norm_nonneg z) hsD_pos.le
    have halg : (1 - r) ^ 2 ≤ (1 - r ^ 2) ^ 2 := by
      have h1r : 1 ≤ (1 + r) ^ 2 := by nlinarith
      nlinarith [sq_nonneg (1 - r)]
    have hr2 : 1 - r ^ 2 = (D - ‖z‖ ^ 2) / D := by
      dsimp only [r]
      rw [div_pow, Real.sq_sqrt hD_pos.le]
      field_simp [hD_pos.ne']
    calc
      (1 - r) ^ 2 ≤ (1 - r ^ 2) ^ 2 := halg
      _ = ((D - ‖z‖ ^ 2) / D) ^ 2 := by rw [hr2]
      _ = (‖z‖ ^ 2 - D) ^ 2 / D ^ 2 := by rw [div_pow]; ring
  have hint_rhs : Integrable (fun z : EuclideanSpace ℂ ι => (‖z‖ ^ 2 - D) ^ 2 / D ^ 2)
      (stdComplexGaussianI ι) :=
    integrable_norm_sq_sub_card_sq_stdComplexGaussianI.div_const (D ^ 2)
  have hint_lhs : Integrable (fun z : EuclideanSpace ℂ ι =>
      ‖(genProjSphere z : EuclideanSpace ℂ ι) - ((Real.sqrt D)⁻¹ : ℝ) • z‖ ^ 2)
      (stdComplexGaussianI ι) := by
    have hmeas_sub : Measurable (fun z : EuclideanSpace ℂ ι =>
        (genProjSphere z : EuclideanSpace ℂ ι) - ((Real.sqrt D)⁻¹ : ℝ) • z) :=
      ((continuous_subtype_val (p := fun w : EuclideanSpace ℂ ι =>
        w ∈ Metric.sphere (0 : EuclideanSpace ℂ ι) 1)).measurable.comp
          measurable_genProjSphere).sub
        ((continuous_const_smul ((Real.sqrt D)⁻¹ : ℝ)).measurable)
    have hmeas_norm_sq : Measurable (fun z : EuclideanSpace ℂ ι =>
        ‖(genProjSphere z : EuclideanSpace ℂ ι) - ((Real.sqrt D)⁻¹ : ℝ) • z‖ ^ 2) :=
      ((continuous_norm (E := EuclideanSpace ℂ ι)).pow 2).measurable.comp hmeas_sub
    refine hint_rhs.mono' hmeas_norm_sq.aestronglyMeasurable ?_
    filter_upwards [hpt] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hz
  calc
    ∫ z, ‖(genProjSphere z : EuclideanSpace ℂ ι) - ((Real.sqrt D)⁻¹ : ℝ) • z‖ ^ 2
        ∂(stdComplexGaussianI ι)
        ≤ ∫ z, (‖z‖ ^ 2 - D) ^ 2 / D ^ 2 ∂(stdComplexGaussianI ι) :=
          integral_mono_ae hint_lhs hint_rhs hpt
    _ = (∫ z, (‖z‖ ^ 2 - D) ^ 2 ∂(stdComplexGaussianI ι)) / D ^ 2 := integral_div _ _
    _ = D / D ^ 2 := by rw [integral_norm_sq_sub_card_sq_stdComplexGaussianI]
    _ = 1 / D := by field_simp [hD_pos.ne']

end GeneralIndexGaussian

/-! ## Covariance and characteristic function of `complexGaussian A` on `ℂ^d` -/

section ComplexGaussianMatrix

theorem real_smul_chilbert {d : ℕ} (r : ℝ) (v : CHilbert d) :
    r • v = (r : ℂ) • v := by
  ext i
  simp [Complex.real_smul]

instance instIsProbabilityMeasureStdComplexGaussian (d : ℕ) :
    IsProbabilityMeasure (stdComplexGaussian d) := by
  rw [stdComplexGaussian_eq_I]
  infer_instance

instance instIsProbabilityMeasureComplexGaussian {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    IsProbabilityMeasure (complexGaussian A) :=
  ⟨by rw [complexGaussian, Measure.map_apply (measurable_matApply _) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

/-- Characteristic function of `complexGaussian A` for positive semidefinite `A`:
`charFun (complexGaussian A) t = exp (- Re ⟨t, A t⟩ / 4)`. -/
theorem charFun_complexGaussian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef)
    (t : CHilbert d) :
    charFun (complexGaussian A) t =
      Complex.exp (- (((inner ℂ t (matApply A t)).re : ℝ) : ℂ) / 4) := by
  set S := CFC.sqrt A
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_herm : Sᴴ = S := hS_psd.isHermitian
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  rw [charFun_apply, complexGaussian,
    integral_map (measurable_matApply S).aemeasurable (by fun_prop)]
  have hinner : ∀ z : CHilbert d, inner ℝ (matApply S z) t = inner ℝ z (matApply S t) := by
    intro z
    rw [real_inner_eq_re_complex_inner, real_inner_eq_re_complex_inner, inner_matApply_left,
      hS_herm]
  simp_rw [hinner, ← charFun_apply, stdComplexGaussian_eq_I, charFun_stdComplexGaussianI]
  congr 2
  have hnorm : (‖matApply S t‖ ^ 2 : ℝ) = (inner ℂ t (matApply A t)).re := by
    have h1 : inner ℂ (matApply S t) (matApply S t) = inner ℂ t (matApply A t) := by
      rw [inner_matApply_left, hS_herm]
      congr 1
      ext i
      simp [matApply, Matrix.mulVec_mulVec, hS_sq]
    have hre := congr_arg Complex.re h1
    rw [inner_self_eq_norm_sq_to_K] at hre
    norm_cast at hre
  rw [hnorm]

/-- Any finite Borel measure `ν` on `ℂ^d` whose characteristic function matches
`exp (- Re ⟨t, A t⟩ / 4)` for `A.PosSemidef` equals `complexGaussian A`. -/
theorem eq_complexGaussian_of_charFun {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef)
    {ν : Measure (CHilbert d)} [IsFiniteMeasure ν]
    (hcf : ∀ t : CHilbert d,
      charFun ν t = Complex.exp (- (((inner ℂ t (matApply A t)).re : ℝ) : ℂ) / 4)) :
    ν = complexGaussian A := by
  apply Measure.ext_of_charFun
  ext t
  rw [hcf t, charFun_complexGaussian hA t]

/-- Unitary covariance of `complexGaussian`: `U_* G(A) = G(U A U*)`. -/
theorem complexGaussian_map_unitary {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef)
    (U : UnitaryMat d) :
    (complexGaussian A).map (matApply U.1) = complexGaussian (U.1 * A * U.1ᴴ) := by
  apply eq_complexGaussian_of_charFun (posSemidef_conj_unitary hA U)
  intro t
  rw [charFun_apply, integral_map (measurable_matApply U.1).aemeasurable (by fun_prop)]
  have hinner : ∀ z : CHilbert d, inner ℝ (matApply U.1 z) t = inner ℝ z (matApply U.1ᴴ t) := by
    intro z
    rw [real_inner_eq_re_complex_inner, real_inner_eq_re_complex_inner, inner_matApply_left]
  simp_rw [hinner, ← charFun_apply, charFun_complexGaussian hA (matApply U.1ᴴ t)]
  congr 2
  have hquad : inner ℂ (matApply U.1ᴴ t) (matApply A (matApply U.1ᴴ t)) =
      inner ℂ t (matApply (U.1 * A * U.1ᴴ) t) := by
    rw [inner_matApply_left, Matrix.conjTranspose_conjTranspose]
    congr 1
    ext i
    simp [matApply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hquad]

/-- Scaling covariance of `complexGaussian`: `(c • ·)_* G(A) = G(c² • A)` for `c ≥ 0`. -/
theorem complexGaussian_map_smul_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.PosSemidef)
    {c : ℝ} (_hc : 0 ≤ c) :
    (complexGaussian A).map (fun z : CHilbert d => c • z) =
      complexGaussian ((c ^ 2 : ℝ) • A) := by
  have hc2A : ((c ^ 2 : ℝ) • A).PosSemidef := by
    have : ((c ^ 2 : ℝ) • A) = (((c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) * A *
        ((c : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ) := by
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.mul_smul, Matrix.mul_one, smul_smul]
      ext i j
      simp only [Matrix.smul_apply, Complex.real_smul, Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    rw [this]
    exact hA.mul_mul_conjTranspose_same _
  apply eq_complexGaussian_of_charFun hc2A
  intro t
  rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hinner : ∀ z : CHilbert d, inner ℝ (c • z) t = inner ℝ z (c • t) := by
    intro z; rw [real_inner_smul_left, real_inner_smul_right]
  simp_rw [hinner, ← charFun_apply, charFun_complexGaussian hA (c • t)]
  congr 2
  have hquad : inner ℂ (c • t) (matApply A (c • t)) =
      inner ℂ t (matApply ((c ^ 2 : ℝ) • A) t) := by
    have hsm : matApply A (c • t) = (c : ℂ) • matApply A t := by
      ext i
      change (A.mulVec ((c : ℂ) • t.ofLp)) i = (c : ℂ) * (A.mulVec t.ofLp i)
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    have hsm2 : matApply ((c ^ 2 : ℝ) • A) t = ((c ^ 2 : ℝ) : ℂ) • matApply A t := by
      ext i
      simp [matApply, Matrix.smul_mulVec, Complex.real_smul]
    rw [hsm, hsm2, real_smul_chilbert c t, inner_smul_left, inner_smul_right, inner_smul_right]
    push_cast
    simp; ring
  rw [hquad]

/-- Second-moment matrix entry of `complexGaussian A` for `A.PosSemidef`:
`∫ φ, φ_i * conj(φ_j) ∂(complexGaussian A) = A_{i,j}`. -/
theorem integral_coord_mul_star_complexGaussian {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.PosSemidef) (i j : Fin d) :
    ∫ φ : CHilbert d, φ.ofLp i * star (φ.ofLp j) ∂(complexGaussian A) = A i j := by
  set S := CFC.sqrt A
  have hS_psd : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hS_herm : Sᴴ = S := hS_psd.isHermitian
  have hS_sq : S * S = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  rw [complexGaussian, integral_map (measurable_matApply S).aemeasurable (by
    exact ((PiLp.continuous_apply 2 _ i).mul
      (continuous_star.comp (PiLp.continuous_apply 2 _ j))).aestronglyMeasurable)]
  have hexp : ∀ z : CHilbert d,
      (matApply S z).ofLp i * star ((matApply S z).ofLp j) =
        ∑ a : Fin d, ∑ b : Fin d, (S i a * star (S j b)) * (z.ofLp a * star (z.ofLp b)) := by
    intro z
    simp only [matApply_ofLp, Matrix.mulVec, dotProduct, star_sum, star_mul', Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  simp_rw [hexp]
  have hint : ∀ (a b : Fin d),
      Integrable (fun z : CHilbert d => z.ofLp a * star (z.ofLp b)) (stdComplexGaussian d) := by
    intro a b
    rw [stdComplexGaussian_eq_I]
    refine integrable_norm_sq_stdComplexGaussianI.mono'
      (((PiLp.continuous_apply 2 _ a).mul
        (continuous_star.comp (PiLp.continuous_apply 2 _ b))).aestronglyMeasurable)
      (ae_of_all _ fun z => ?_)
    rw [norm_mul, norm_star]
    have hcs : ‖z.ofLp a‖ * ‖z.ofLp b‖ ≤ (‖z.ofLp a‖ ^ 2 + ‖z.ofLp b‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖z.ofLp a‖ - ‖z.ofLp b‖)]
    have ha : (‖z.ofLp a‖ ^ 2 : ℝ) ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (f := fun k : Fin d => ‖z.ofLp k‖ ^ 2)
        (fun k _ => sq_nonneg ‖z.ofLp k‖) (Finset.mem_univ a)
    have hb : (‖z.ofLp b‖ ^ 2 : ℝ) ≤ ‖z‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (f := fun k : Fin d => ‖z.ofLp k‖ ^ 2)
        (fun k _ => sq_nonneg ‖z.ofLp k‖) (Finset.mem_univ b)
    linarith
  rw [integral_finsetSum _ fun a _ =>
    integrable_finsetSum _ fun b _ => (hint a b).const_mul _]
  have hrow : ∀ a : Fin d,
      ∫ z : CHilbert d, (∑ b : Fin d, (S i a * star (S j b)) * (z.ofLp a * star (z.ofLp b)))
        ∂(stdComplexGaussian d) = S i a * star (S j a) := by
    intro a
    rw [integral_finsetSum _ fun b _ => (hint a b).const_mul _]
    simp_rw [integral_const_mul, stdComplexGaussian_eq_I,
      integral_coord_mul_star_stdComplexGaussianI]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [hba.symm]
    · intro ha; exact False.elim (ha (Finset.mem_univ a))
  simp_rw [hrow]
  have hmul : ∑ a : Fin d, S i a * star (S j a) = (S * Sᴴ) i j := by
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hmul, hS_herm, hS_sq]

/-- **Bipartite Partial-Inner-Product Projection of `complexGaussian`**:
For positive semidefinite `A₁` (`d₁ × d₁`) and `A₂` (`d₂ × d₂`), and any vector `q ∈ ℂ^{d₂}`,
pushing `G(A₁ ⊗ A₂)` forward by `partialInnerRight q` produces `G(Re⟨q, A₂ q⟩ • A₁)`. -/
theorem complexGaussian_map_partialInnerRight {d₁ d₂ : ℕ}
    {A₁ : Matrix (Fin d₁) (Fin d₁) ℂ} {A₂ : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hA₁ : A₁.PosSemidef) (hA₂ : A₂.PosSemidef) (q : CHilbert d₂) :
    (complexGaussian (kronMatrix A₁ A₂)).map (partialInnerRight q) =
      complexGaussian ((inner ℂ q (matApply A₂ q)).re • A₁) := by
  have hw_nonneg : 0 ≤ (inner ℂ q (matApply A₂ q)).re := by
    have heq : inner ℂ q (matApply A₂ q) = dotProduct (star q.ofLp) (A₂.mulVec q.ofLp) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
    rw [heq]
    simpa using hA₂.re_dotProduct_nonneg q.ofLp
  have hw_im : (inner ℂ q (matApply A₂ q)).im = 0 := by
    have hself : star (inner ℂ q (matApply A₂ q)) = inner ℂ q (matApply A₂ q) := by
      rw [Complex.star_def, inner_conj_symm, inner_matApply_left, hA₂.isHermitian.eq]
    exact Complex.conj_eq_iff_im.mp hself
  have hpsd_rhs : ((inner ℂ q (matApply A₂ q)).re • A₁).PosSemidef := by
    set w := (inner ℂ q (matApply A₂ q)).re
    have : w • A₁ = (((Real.sqrt w : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ)) * A₁ *
        ((Real.sqrt w : ℂ) • (1 : Matrix (Fin d₁) (Fin d₁) ℂ))ᴴ) := by
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        Matrix.mul_smul, Matrix.mul_one, smul_smul]
      ext i j
      simp only [Matrix.smul_apply, Complex.real_smul, Complex.star_def, Complex.conj_ofReal,
        smul_eq_mul]
      have hsq : ((Real.sqrt w : ℂ) * (Real.sqrt w : ℂ)) = (w : ℂ) := by
        norm_cast; rw [← sq, Real.sq_sqrt hw_nonneg]
      rw [hsq]
    rw [this]
    exact hA₁.mul_mul_conjTranspose_same _
  apply eq_complexGaussian_of_charFun hpsd_rhs
  intro t
  rw [charFun_apply, integral_map (measurable_partialInnerRight q).aemeasurable (by fun_prop)]
  have hadj : ∀ Ψ : CHilbert (d₁ * d₂),
      inner ℝ (partialInnerRight q Ψ) t = inner ℝ Ψ (kronVec t q) := by
    intro Ψ
    rw [real_inner_eq_re_complex_inner, real_inner_eq_re_complex_inner]
    congr 1
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.star_apply, partialInnerRight_apply, star_sum, star_mul', star_star,
      kronVec_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by ring
  simp_rw [hadj, ← charFun_apply,
    charFun_complexGaussian (posSemidef_kronMatrix hA₁ hA₂) (kronVec t q)]
  congr 2
  have hmat_kron : matApply (kronMatrix A₁ A₂) (kronVec t q) =
      kronVec (matApply A₁ t) (matApply A₂ q) := by
    ext k
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    simp only [matApply_ofLp, Matrix.mulVec, dotProduct, kronVec_apply]
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    simp only [kronMatrix_apply, kronVec_apply]
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hmat_kron, inner_kronVec]
  have hsm : matApply ((inner ℂ q (matApply A₂ q)).re • A₁) t =
      (((inner ℂ q (matApply A₂ q)).re : ℝ) : ℂ) • matApply A₁ t := by
    ext i; simp [matApply, Matrix.smul_mulVec, Complex.real_smul]
  rw [hsm, inner_smul_right]
  have hq_real : inner ℂ q (matApply A₂ q) = ((inner ℂ q (matApply A₂ q)).re : ℂ) := by
    apply Complex.ext <;> simp [hw_im]
  rw [hq_real, mul_comm]
  simp

end ComplexGaussianMatrix

end TruthMines.GapMeasureUniqueness
