module

public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import TruthMines.Core.LinearAlgebra.Unitary

/-!
# Multivariate Gaussian Moments, Orthonormal Projection Invariance, Wick Covariance, and Fourth-Moment-Free `L²` Plaquette Coupling Bridge

Provides the exact Gaussian calculus and fourth-moment-free `L²`-coupling covariance lower bound
underlying the 4D `SU(N)` weak-coupling mesoscopic plaquette estimate:

1. **Standard Normal Raw Moments (`1..6`) & Product Gaussian Measure `stdNormalPi`**
   (`integral_stdNormal_pow_two = 1`, `integral_stdNormal_pow_four = 3`,
   `integral_stdNormal_pow_six = 15`);
2. **Exact Gaussian Law of Linear Functionals & Orthonormal Projection Invariance**
   (`map_linearComb_stdNormalPi`, `measurePreserving_orthonormal_stdNormalPi`);
3. **Polarized 4th-Moment Wick Quadratic Covariance & 6th-Moment Loss Majorant**
   (`integral_linearComb_sq_mul_sq`, `cov_gaussianHalfNormSq_eq_wick`,
   `integral_gaussianHalfNormSq_sq_mul_normSq_le`);
4. **Fourth-Moment-Free `L²`-Coupling Plaquette Covariance Lower Bound**
   (`covariance_ge_wick_sub_of_l2Coupling`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open MeasureTheory ProbabilityTheory Filter Topology Set Finset Matrix
open scoped BigOperators Matrix ENNReal NNReal

/-! ## Section 1: Standard Normal Raw Moments (`1..6`) via MGF Differentiation -/

/-- Univariate standard normal probability measure `𝒩(0, 1)`. -/
noncomputable abbrev stdNormalMeasure : Measure ℝ :=
  gaussianReal 0 1

/-- Finite-product standard normal probability measure `𝒩(0, I_ι)` on `ι → ℝ`. -/
noncomputable def stdNormalPi (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi (fun _ : ι => stdNormalMeasure)

instance instIsProbabilityMeasureStdNormalPi (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (stdNormalPi ι) := by
  unfold stdNormalPi
  infer_instance

theorem integrable_pow_stdNormalMeasure (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n) stdNormalMeasure := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hlp : MemLp (id : ℝ → ℝ) (n : NNReal) stdNormalMeasure :=
      memLp_id_gaussianReal (n : NNReal)
    have hnorm := hlp.integrable_norm_pow (by exact_mod_cast hn.ne')
    refine hnorm.mono (measurable_id.pow_const n).aestronglyMeasurable ?_
    exact Filter.Eventually.of_forall fun x => by simp [norm_pow]

private theorem stdNormal_all_mem_interior (t : ℝ) :
    t ∈ interior (integrableExpSet (id : ℝ → ℝ) stdNormalMeasure) := by
  rw [integrableExpSet_id_gaussianReal, interior_univ]
  trivial

private theorem stdNormal_mgf_eq (t : ℝ) :
    (∫ x : ℝ, Real.exp (t * x) ∂stdNormalMeasure) = Real.exp (t ^ 2 / 2) := by
  have h := congrFun (mgf_id_gaussianReal (μ := (0 : ℝ)) (v := (1 : NNReal))) t
  simpa [mgf] using h

private theorem hasDerivAt_exp_half_sq (t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.exp (s ^ 2 / 2)) (t * Real.exp (t ^ 2 / 2)) t := by
  have h1 : HasDerivAt (fun s : ℝ => s ^ 2 / 2) t t := by
    convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1
    ring
  convert h1.exp using 1
  ring

private theorem stdNormal_moment_gen_step (n : ℕ) {P P' : ℝ → ℝ}
    (h_prev : ∀ s : ℝ,
      (∫ x : ℝ, x ^ n * Real.exp (s * x) ∂stdNormalMeasure) = P s * Real.exp (s ^ 2 / 2))
    (hP : ∀ s : ℝ, HasDerivAt P (P' s) s) (t : ℝ) :
    (∫ x : ℝ, x ^ (n + 1) * Real.exp (t * x) ∂stdNormalMeasure) =
      (P' t + t * P t) * Real.exp (t ^ 2 / 2) := by
  have hd_int := hasDerivAt_integral_pow_mul_exp_real (stdNormal_all_mem_interior t) n
  simp only [id_eq] at hd_int
  have hfn :
      (fun s : ℝ => ∫ x : ℝ, x ^ n * Real.exp (s * x) ∂stdNormalMeasure) =
        fun s : ℝ => P s * Real.exp (s ^ 2 / 2) :=
    funext h_prev
  rw [hfn] at hd_int
  have hd_rhs :
      HasDerivAt (fun s : ℝ => P s * Real.exp (s ^ 2 / 2))
        ((P' t + t * P t) * Real.exp (t ^ 2 / 2)) t := by
    convert (hP t).mul (hasDerivAt_exp_half_sq t) using 1
    ring
  exact hd_int.unique hd_rhs

private theorem stdNormal_moment_eval_zero (n : ℕ) {P : ℝ → ℝ}
    (h_gen : ∀ s : ℝ,
      (∫ x : ℝ, x ^ n * Real.exp (s * x) ∂stdNormalMeasure) = P s * Real.exp (s ^ 2 / 2)) :
    (∫ x : ℝ, x ^ n ∂stdNormalMeasure) = P 0 := by
  have h0 := h_gen 0
  simp only [zero_mul, Real.exp_zero, mul_one, zero_pow (by norm_num : 2 ≠ 0), zero_div] at h0
  exact h0

private theorem stdNormal_gen_0 (s : ℝ) :
    (∫ x : ℝ, x ^ 0 * Real.exp (s * x) ∂stdNormalMeasure) =
      (1 : ℝ) * Real.exp (s ^ 2 / 2) := by
  simp only [pow_zero, one_mul]; exact stdNormal_mgf_eq s

private theorem stdNormal_gen_1 (s : ℝ) :
    (∫ x : ℝ, x ^ 1 * Real.exp (s * x) ∂stdNormalMeasure) = s * Real.exp (s ^ 2 / 2) :=
  (stdNormal_moment_gen_step 0 stdNormal_gen_0 (fun u => hasDerivAt_const u (1 : ℝ)) s).trans
    (by ring)

private theorem stdNormal_gen_2 (s : ℝ) :
    (∫ x : ℝ, x ^ 2 * Real.exp (s * x) ∂stdNormalMeasure) =
      (1 + s ^ 2) * Real.exp (s ^ 2 / 2) :=
  (stdNormal_moment_gen_step 1 stdNormal_gen_1 (fun u => hasDerivAt_id u) s).trans (by ring)

private theorem stdNormal_gen_3 (s : ℝ) :
    (∫ x : ℝ, x ^ 3 * Real.exp (s * x) ∂stdNormalMeasure) =
      (3 * s + s ^ 3) * Real.exp (s ^ 2 / 2) :=
  (stdNormal_moment_gen_step 2 stdNormal_gen_2
    (fun u => (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_pow 2 u)) s).trans (by ring)

private theorem stdNormal_gen_4 (s : ℝ) :
    (∫ x : ℝ, x ^ 4 * Real.exp (s * x) ∂stdNormalMeasure) =
      (3 + 6 * s ^ 2 + s ^ 4) * Real.exp (s ^ 2 / 2) :=
  (stdNormal_moment_gen_step 3 stdNormal_gen_3
    (fun u => ((hasDerivAt_id' u).const_mul (3 : ℝ)).fun_add (hasDerivAt_pow 3 u)) s).trans
    (by ring)

private theorem stdNormal_gen_5 (s : ℝ) :
    (∫ x : ℝ, x ^ 5 * Real.exp (s * x) ∂stdNormalMeasure) =
      (15 * s + 10 * s ^ 3 + s ^ 5) * Real.exp (s ^ 2 / 2) :=
  (stdNormal_moment_gen_step 4 stdNormal_gen_4
    (fun u => ((hasDerivAt_const u (3 : ℝ)).fun_add
      ((hasDerivAt_pow 2 u).const_mul (6 : ℝ))).fun_add (hasDerivAt_pow 4 u)) s).trans (by ring)

private theorem stdNormal_gen_6 (s : ℝ) :
    (∫ x : ℝ, x ^ 6 * Real.exp (s * x) ∂stdNormalMeasure) =
      (15 + 45 * s ^ 2 + 15 * s ^ 4 + s ^ 6) * Real.exp (s ^ 2 / 2) :=
  (stdNormal_moment_gen_step 5 stdNormal_gen_5
    (fun u => (((hasDerivAt_id' u).const_mul (15 : ℝ)).fun_add
      ((hasDerivAt_pow 3 u).const_mul (10 : ℝ))).fun_add (hasDerivAt_pow 5 u)) s).trans (by ring)

theorem integral_stdNormal_id : (∫ x : ℝ, x ∂stdNormalMeasure) = 0 := by
  have h := stdNormal_moment_eval_zero 1 stdNormal_gen_1
  simpa only [pow_one] using h

theorem integral_stdNormal_pow_two : (∫ x : ℝ, x ^ 2 ∂stdNormalMeasure) = 1 := by
  have h := stdNormal_moment_eval_zero 2 stdNormal_gen_2; norm_num at h; exact h

theorem integral_stdNormal_pow_four : (∫ x : ℝ, x ^ 4 ∂stdNormalMeasure) = 3 := by
  have h := stdNormal_moment_eval_zero 4 stdNormal_gen_4; norm_num at h; exact h

theorem integral_stdNormal_pow_six : (∫ x : ℝ, x ^ 6 ∂stdNormalMeasure) = 15 := by
  have h := stdNormal_moment_eval_zero 6 stdNormal_gen_6; norm_num at h; exact h

/-! ## Section 2: Exact Gaussian Law of Linear Functionals & Orthonormal Projection Invariance -/

theorem measurable_linearComb {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    Measurable (fun z : ι → ℝ => ∑ i : ι, u i * z i) :=
  Finset.measurable_sum Finset.univ fun i _ => measurable_const.mul (measurable_pi_apply i)

private theorem map_finset_linearComb_stdNormalPi {ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (s : Finset ι) :
    (stdNormalPi ι).map (fun z : ι → ℝ => ∑ i ∈ s, u i * z i) =
      gaussianReal 0 (∑ i ∈ s, NNReal.mk ((u i) ^ 2) (sq_nonneg (u i))) := by
  let X : ι → (ι → ℝ) → ℝ := fun i z => u i * z i
  have hX_meas : ∀ i : ι, Measurable (X i) :=
    fun i => measurable_const.mul (measurable_pi_apply i)
  have h_eval_indep : iIndepFun (fun (i : ι) (z : ι → ℝ) => z i) (stdNormalPi ι) := by
    unfold stdNormalPi
    simpa using (iIndepFun_pi (μ := fun _ : ι => stdNormalMeasure)
      (X := fun (_ : ι) (t : ℝ) => t) (fun _ => aemeasurable_id))
  have hX_indep : iIndepFun X (stdNormalPi ι) :=
    h_eval_indep.comp (fun i t => u i * t) (fun _ => measurable_const.mul measurable_id)
  have hX_law : ∀ i : ι,
      HasLaw (X i) (gaussianReal 0 (NNReal.mk ((u i) ^ 2) (sq_nonneg (u i)))) (stdNormalPi ι) := by
    intro i
    refine ⟨(hX_meas i).aemeasurable, ?_⟩
    have hmp : MeasurePreserving (Function.eval i) (stdNormalPi ι) stdNormalMeasure := by
      unfold stdNormalPi
      exact measurePreserving_eval (fun _ : ι => stdNormalMeasure) i
    have hmap1 : ((stdNormalPi ι).map (Function.eval i)).map (fun t : ℝ => u i * t) =
        (stdNormalPi ι).map (X i) :=
      Measure.map_map (measurable_const.mul measurable_id) (measurable_pi_apply i)
    rw [← hmap1, hmp.map_eq]
    simpa [stdNormalMeasure] using
      (gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (u i))
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [Measure.map_const, measure_univ, one_smul, gaussianReal_zero_var]
  | @insert a s ha ih =>
    have hsum_meas : Measurable (fun z : ι → ℝ => ∑ i ∈ s, X i z) :=
      Finset.measurable_sum s fun i _ => hX_meas i
    have hind : IndepFun (X a) (fun z : ι → ℝ => ∑ i ∈ s, X i z) (stdNormalPi ι) := by
      have h1 := (hX_indep.indepFun_finsetSum_of_notMem hX_meas ha).symm
      have hfn : (∑ i ∈ s, X i) = (fun z : ι → ℝ => ∑ i ∈ s, X i z) := by
        funext z; simp
      rwa [hfn] at h1
    have hsum_law :
        HasLaw (fun z : ι → ℝ => ∑ i ∈ s, X i z)
          (gaussianReal 0 (∑ i ∈ s, NNReal.mk ((u i) ^ 2) (sq_nonneg (u i))))
          (stdNormalPi ι) :=
      ⟨hsum_meas.aemeasurable, ih⟩
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hind (hX_law a) hsum_law
    simp only [add_zero, Finset.sum_insert ha] at hadd ⊢
    exact hadd

/-- Every finite linear functional `z ↦ ∑ i, u_i z_i` on `(ι → ℝ, stdNormalPi ι)` has exact
centered Gaussian distribution `gaussianReal 0 (∑ i, u_i²)`. -/
theorem map_linearComb_stdNormalPi {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    (stdNormalPi ι).map (fun z : ι → ℝ => ∑ i : ι, u i * z i) =
      gaussianReal 0 (NNReal.mk (∑ i : ι, (u i) ^ 2)
        (Finset.sum_nonneg fun i _ => sq_nonneg (u i))) := by
  classical
  have h := map_finset_linearComb_stdNormalPi u Finset.univ
  have hnn : (∑ i ∈ Finset.univ, NNReal.mk ((u i) ^ 2) (sq_nonneg (u i))) =
      NNReal.mk (∑ i : ι, (u i) ^ 2) (Finset.sum_nonneg fun i _ => sq_nonneg (u i)) := by
    ext; simp
  rwa [hnn] at h

private theorem gaussianReal_zero_eq_map_sqrt {s : ℝ} (hs : 0 ≤ s) :
    gaussianReal 0 (NNReal.mk s hs) =
      stdNormalMeasure.map (fun t : ℝ => Real.sqrt s * t) := by
  have h := gaussianReal_map_const_mul (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) (Real.sqrt s)
  simp only [stdNormalMeasure, mul_zero, mul_one] at h ⊢
  rw [h]
  congr 1
  ext
  change s = (Real.sqrt s) ^ 2
  exact (Real.sq_sqrt hs).symm

theorem integrable_linearComb_pow {ι : Type*} [Fintype ι] (u : ι → ℝ) (n : ℕ) :
    Integrable (fun z : ι → ℝ => (∑ i : ι, u i * z i) ^ n) (stdNormalPi ι) := by
  set s : ℝ := ∑ i : ι, (u i) ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg (u i)
  have hlaw : (stdNormalPi ι).map (fun z : ι → ℝ => ∑ i : ι, u i * z i) =
      stdNormalMeasure.map (fun t : ℝ => Real.sqrt s * t) :=
    (map_linearComb_stdNormalPi u).trans (gaussianReal_zero_eq_map_sqrt hs)
  have hint_t : Integrable ((fun y : ℝ => y ^ n) ∘ (fun t : ℝ => Real.sqrt s * t))
      stdNormalMeasure := by
    have hfn : ((fun y : ℝ => y ^ n) ∘ (fun t : ℝ => Real.sqrt s * t)) =
        fun t : ℝ => (Real.sqrt s) ^ n * t ^ n := by
      funext t; simp [mul_pow]
    rw [hfn]
    exact (integrable_pow_stdNormalMeasure n).const_mul _
  have hint_map : Integrable (fun y : ℝ => y ^ n)
      (stdNormalMeasure.map (fun t : ℝ => Real.sqrt s * t)) :=
    (integrable_map_measure (measurable_id.pow_const n).aestronglyMeasurable
      (measurable_const.mul measurable_id).aemeasurable).mpr hint_t
  rw [← hlaw] at hint_map
  exact (integrable_map_measure (measurable_id.pow_const n).aestronglyMeasurable
    (measurable_linearComb u).aemeasurable).mp hint_map

private theorem integral_linearComb_pow_eq {ι : Type*} [Fintype ι] (u : ι → ℝ) (n : ℕ) :
    (∫ z : ι → ℝ, (∑ i : ι, u i * z i) ^ n ∂(stdNormalPi ι)) =
      (Real.sqrt (∑ i : ι, (u i) ^ 2)) ^ n * (∫ t : ℝ, t ^ n ∂stdNormalMeasure) := by
  set s : ℝ := ∑ i : ι, (u i) ^ 2
  have hs : 0 ≤ s := Finset.sum_nonneg fun i _ => sq_nonneg (u i)
  have hlaw : (stdNormalPi ι).map (fun z : ι → ℝ => ∑ i : ι, u i * z i) =
      stdNormalMeasure.map (fun t : ℝ => Real.sqrt s * t) :=
    (map_linearComb_stdNormalPi u).trans (gaussianReal_zero_eq_map_sqrt hs)
  have hm1 := integral_map (μ := stdNormalPi ι) (φ := fun z : ι → ℝ => ∑ i : ι, u i * z i)
    (measurable_linearComb u).aemeasurable
    (f := fun y : ℝ => y ^ n) (measurable_id.pow_const n).aestronglyMeasurable
  have hm2 := integral_map (μ := stdNormalMeasure) (φ := fun t : ℝ => Real.sqrt s * t)
    (measurable_const.mul measurable_id).aemeasurable
    (f := fun y : ℝ => y ^ n) (measurable_id.pow_const n).aestronglyMeasurable
  rw [← hm1, hlaw, hm2]
  simp_rw [mul_pow]
  exact integral_const_mul _ _

theorem integral_linearComb_eq_zero {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    (∫ z : ι → ℝ, (∑ i : ι, u i * z i) ∂(stdNormalPi ι)) = 0 := by
  have h := integral_linearComb_pow_eq u 1
  simp only [pow_one, integral_stdNormal_id, mul_zero] at h
  exact h

theorem integral_linearComb_pow_two {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    (∫ z : ι → ℝ, (∑ i : ι, u i * z i) ^ 2 ∂(stdNormalPi ι)) = ∑ i : ι, (u i) ^ 2 := by
  rw [integral_linearComb_pow_eq u 2, integral_stdNormal_pow_two, mul_one,
    Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg (u i))]

theorem integral_linearComb_pow_four {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    (∫ z : ι → ℝ, (∑ i : ι, u i * z i) ^ 4 ∂(stdNormalPi ι)) =
      3 * (∑ i : ι, (u i) ^ 2) ^ 2 := by
  rw [integral_linearComb_pow_eq u 4, integral_stdNormal_pow_four]
  have hs : 0 ≤ ∑ i : ι, (u i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (u i)
  have h4 : (Real.sqrt (∑ i : ι, (u i) ^ 2)) ^ 4 = (∑ i : ι, (u i) ^ 2) ^ 2 := by
    calc
      (Real.sqrt (∑ i : ι, (u i) ^ 2)) ^ 4
          = ((Real.sqrt (∑ i : ι, (u i) ^ 2)) ^ 2) ^ 2 := by ring
      _ = (∑ i : ι, (u i) ^ 2) ^ 2 := by rw [Real.sq_sqrt hs]
  rw [h4]; ring

theorem integral_linearComb_pow_six {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    (∫ z : ι → ℝ, (∑ i : ι, u i * z i) ^ 6 ∂(stdNormalPi ι)) =
      15 * (∑ i : ι, (u i) ^ 2) ^ 3 := by
  rw [integral_linearComb_pow_eq u 6, integral_stdNormal_pow_six]
  have hs : 0 ≤ ∑ i : ι, (u i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (u i)
  have h6 : (Real.sqrt (∑ i : ι, (u i) ^ 2)) ^ 6 = (∑ i : ι, (u i) ^ 2) ^ 3 := by
    calc
      (Real.sqrt (∑ i : ι, (u i) ^ 2)) ^ 6
          = ((Real.sqrt (∑ i : ι, (u i) ^ 2)) ^ 2) ^ 3 := by ring
      _ = (∑ i : ι, (u i) ^ 2) ^ 3 := by rw [Real.sq_sqrt hs]
  rw [h6]; ring

theorem integral_linearComb_mul {ι : Type*} [Fintype ι] (u w : ι → ℝ) :
    (∫ z : ι → ℝ, (∑ i : ι, u i * z i) * (∑ i : ι, w i * z i) ∂(stdNormalPi ι)) =
      ∑ i : ι, u i * w i := by
  have hpol : (fun z : ι → ℝ => (∑ i : ι, u i * z i) * (∑ i : ι, w i * z i)) =
      fun z => (1 / 4 : ℝ) * ((∑ i : ι, (u i + w i) * z i) ^ 2 -
        (∑ i : ι, (u i - w i) * z i) ^ 2) := by
    funext z
    have hplus : (∑ i : ι, (u i + w i) * z i) =
        (∑ i : ι, u i * z i) + (∑ i : ι, w i * z i) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    have hminus : (∑ i : ι, (u i - w i) * z i) =
        (∑ i : ι, u i * z i) - (∑ i : ι, w i * z i) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hplus, hminus]; ring
  rw [hpol, integral_const_mul,
    integral_sub (integrable_linearComb_pow (fun i => u i + w i) 2)
      (integrable_linearComb_pow (fun i => u i - w i) 2),
    integral_linearComb_pow_two, integral_linearComb_pow_two, ← Finset.sum_sub_distrib]
  calc
    (1 / 4 : ℝ) * ∑ i : ι, ((u i + w i) ^ 2 - (u i - w i) ^ 2)
        = (1 / 4 : ℝ) * ∑ i : ι, (4 * (u i * w i)) := by
          congr 1
          exact Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i : ι, u i * w i := by rw [← Finset.mul_sum]; ring

/-- **Orthonormal Projection Invariance of `stdNormalPi`**:
If `V : κ → ι → ℝ` is an orthonormal row family (`∑ i, V a i * V b i = δ_{a, b}`), then
`z ↦ (a ↦ ∑ i, V a i * z i)` is measure-preserving from `stdNormalPi ι` to `stdNormalPi κ`. -/
theorem measurePreserving_orthonormal_stdNormalPi {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (V : κ → ι → ℝ)
    (horth : ∀ a b : κ, (∑ i : ι, V a i * V b i) = if a = b then (1 : ℝ) else 0) :
    MeasurePreserving (fun (z : ι → ℝ) (a : κ) => ∑ i : ι, V a i * z i)
      (stdNormalPi ι) (stdNormalPi κ) := by
  let Y : κ → (ι → ℝ) → ℝ := fun a z => ∑ i : ι, V a i * z i
  have hY_meas : ∀ a : κ, Measurable (Y a) := fun a => measurable_linearComb (V a)
  refine ⟨measurable_pi_iff.mpr hY_meas, ?_⟩
  have h_id_gauss : HasGaussianLaw (fun (z : ι → ℝ) (i : ι) => z i) (stdNormalPi ι) := by
    have heval_indep : iIndepFun (fun (i : ι) (z : ι → ℝ) => z i) (stdNormalPi ι) := by
      unfold stdNormalPi
      simpa using (iIndepFun_pi (μ := fun _ : ι => stdNormalMeasure)
        (X := fun (_ : ι) (t : ℝ) => t) (fun _ => aemeasurable_id))
    refine heval_indep.hasGaussianLaw fun i => ?_
    have hmp : MeasurePreserving (Function.eval i) (stdNormalPi ι) stdNormalMeasure := by
      unfold stdNormalPi
      exact measurePreserving_eval (fun _ : ι => stdNormalMeasure) i
    have hlaw : HasLaw (fun z : ι → ℝ => z i) (gaussianReal 0 1) (stdNormalPi ι) :=
      ⟨(measurable_pi_apply i).aemeasurable, hmp.map_eq⟩
    exact hlaw.hasGaussianLaw
  let L : (ι → ℝ) →L[ℝ] (κ → ℝ) :=
    ContinuousLinearMap.pi fun a =>
      ∑ i : ι, (V a i) • (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) i)
  have hY_gauss : HasGaussianLaw (fun z : ι → ℝ => (Y · z)) (stdNormalPi ι) := by
    have hmap := h_id_gauss.map_fun L
    have hL_eq : (fun z : ι → ℝ => L z) = (fun z : ι → ℝ => (Y · z)) := by
      funext z a
      simp [L, Y, smul_eq_mul]
    rwa [hL_eq] at hmap
  have hcov : ∀ a b : κ, a ≠ b → cov[Y a, Y b; stdNormalPi ι] = 0 := by
    intro a b hab
    rw [covariance_eq_sub (hY_gauss.eval a).memLp_two (hY_gauss.eval b).memLp_two]
    change (∫ z : ι → ℝ, Y a z * Y b z ∂(stdNormalPi ι)) -
        (∫ z : ι → ℝ, Y a z ∂(stdNormalPi ι)) * (∫ z : ι → ℝ, Y b z ∂(stdNormalPi ι)) = 0
    rw [integral_linearComb_mul, integral_linearComb_eq_zero, integral_linearComb_eq_zero,
      horth a b]
    simp [hab]
  have hY_indep : iIndepFun Y (stdNormalPi ι) :=
    hY_gauss.iIndepFun_of_covariance_eq_zero hcov
  have hmap_pi := hY_indep.map_fun_eq_pi_map (fun a => (hY_meas a).aemeasurable)
  have hmarg : ∀ a : κ, (stdNormalPi ι).map (Y a) = stdNormalMeasure := by
    intro a
    rw [map_linearComb_stdNormalPi (V a)]
    have h1 : ∑ i : ι, (V a i) ^ 2 = 1 := by
      simpa [pow_two] using horth a a
    congr 1; ext; simp [h1]
  change (stdNormalPi ι).map (fun z a => Y a z) = Measure.pi (fun _ : κ => stdNormalMeasure)
  rw [hmap_pi]
  congr 1; funext a; exact hmarg a

/-! ## Section 3: Polarized 4th-Moment Wick Identity & Multi-Color Plaquette Observables -/

/-- Exact 1-color quadratic Wick expectation via 4th-moment polarization
`12 U² W² = (U + W)⁴ + (U - W)⁴ - 2 U⁴ - 2 W⁴`. -/
theorem integral_linearComb_sq_mul_sq {ι : Type*} [Fintype ι] (u w : ι → ℝ) :
    (∫ z : ι → ℝ, (∑ i : ι, u i * z i) ^ 2 * (∑ i : ι, w i * z i) ^ 2 ∂(stdNormalPi ι)) =
      (∑ i : ι, (u i) ^ 2) * (∑ i : ι, (w i) ^ 2) + 2 * (∑ i : ι, u i * w i) ^ 2 := by
  let fp : (ι → ℝ) → ℝ := fun z => (∑ i : ι, (u i + w i) * z i) ^ 4
  let fm : (ι → ℝ) → ℝ := fun z => (∑ i : ι, (u i - w i) * z i) ^ 4
  let fu : (ι → ℝ) → ℝ := fun z => 2 * (∑ i : ι, u i * z i) ^ 4
  let fw : (ι → ℝ) → ℝ := fun z => 2 * (∑ i : ι, w i * z i) ^ 4
  have hpol : (fun z : ι → ℝ => (∑ i : ι, u i * z i) ^ 2 * (∑ i : ι, w i * z i) ^ 2) =
      fun z => (1 / 12 : ℝ) * ((fp z + fm z) - (fu z + fw z)) := by
    funext z
    dsimp only [fp, fm, fu, fw]
    have hplus : (∑ i : ι, (u i + w i) * z i) =
        (∑ i : ι, u i * z i) + (∑ i : ι, w i * z i) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    have hminus : (∑ i : ι, (u i - w i) * z i) =
        (∑ i : ι, u i * z i) - (∑ i : ι, w i * z i) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hplus, hminus]; ring
  have hi_p : Integrable fp (stdNormalPi ι) :=
    integrable_linearComb_pow (fun i => u i + w i) 4
  have hi_m : Integrable fm (stdNormalPi ι) :=
    integrable_linearComb_pow (fun i => u i - w i) 4
  have hi_u : Integrable fu (stdNormalPi ι) :=
    (integrable_linearComb_pow u 4).const_mul (2 : ℝ)
  have hi_w : Integrable fw (stdNormalPi ι) :=
    (integrable_linearComb_pow w 4).const_mul (2 : ℝ)
  have hi_pm : Integrable (fun z => fp z + fm z) (stdNormalPi ι) := hi_p.add hi_m
  have hi_uw : Integrable (fun z => fu z + fw z) (stdNormalPi ι) := hi_u.add hi_w
  rw [hpol, integral_const_mul, integral_sub hi_pm hi_uw,
    integral_add hi_p hi_m, integral_add hi_u hi_w]
  dsimp only [fp, fm, fu, fw]
  rw [integral_const_mul, integral_const_mul,
    integral_linearComb_pow_four, integral_linearComb_pow_four,
    integral_linearComb_pow_four, integral_linearComb_pow_four]
  have hsp : ∑ i : ι, (u i + w i) ^ 2 =
      (∑ i : ι, (u i) ^ 2) + 2 * (∑ i : ι, u i * w i) + (∑ i : ι, (w i) ^ 2) := by
    calc
      ∑ i : ι, (u i + w i) ^ 2 = ∑ i : ι, ((u i) ^ 2 + 2 * (u i * w i) + (w i) ^ 2) :=
        Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsm : ∑ i : ι, (u i - w i) ^ 2 =
      (∑ i : ι, (u i) ^ 2) - 2 * (∑ i : ι, u i * w i) + (∑ i : ι, (w i) ^ 2) := by
    calc
      ∑ i : ι, (u i - w i) ^ 2 = ∑ i : ι, ((u i) ^ 2 - 2 * (u i * w i) + (w i) ^ 2) :=
        Finset.sum_congr rfl fun i _ => by ring
      _ = _ := by simp_rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsp, hsm]; ring

theorem integrable_linearComb_sq_mul_sq {ι : Type*} [Fintype ι] (u w : ι → ℝ) :
    Integrable (fun z : ι → ℝ => (∑ i : ι, u i * z i) ^ 2 * (∑ i : ι, w i * z i) ^ 2)
      (stdNormalPi ι) := by
  have hpol : (fun z : ι → ℝ => (∑ i : ι, u i * z i) ^ 2 * (∑ i : ι, w i * z i) ^ 2) =
      fun z => (1 / 12 : ℝ) *
        (((∑ i : ι, (u i + w i) * z i) ^ 4 + (∑ i : ι, (u i - w i) * z i) ^ 4) -
          (2 * (∑ i : ι, u i * z i) ^ 4 + 2 * (∑ i : ι, w i * z i) ^ 4)) := by
    funext z
    have hplus : (∑ i : ι, (u i + w i) * z i) =
        (∑ i : ι, u i * z i) + (∑ i : ι, w i * z i) := by
      simp_rw [add_mul, Finset.sum_add_distrib]
    have hminus : (∑ i : ι, (u i - w i) * z i) =
        (∑ i : ι, u i * z i) - (∑ i : ι, w i * z i) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [hplus, hminus]; ring
  rw [hpol]
  exact (((integrable_linearComb_pow (fun i => u i + w i) 4).add
    (integrable_linearComb_pow (fun i => u i - w i) 4)).sub
    (((integrable_linearComb_pow u 4).const_mul 2).add
      ((integrable_linearComb_pow w 4).const_mul 2))).const_mul (1 / 12 : ℝ)

/-- `D`-color Gaussian vector `G_u(z)(a) = ∑ i, u_i * z(i, a)` on `ι × Fin D → ℝ`. -/
def colorGaussianVec (D : ℕ) {ι : Type*} [Fintype ι] (u : ι → ℝ)
    (z : ι × Fin D → ℝ) : Fin D → ℝ :=
  fun a => ∑ i : ι, u i * z (i, a)

/-- Half-squared Euclidean norm `B'(g) = (1 / 2) * ∑_{a = 1}^D g_a²`. -/
noncomputable def gaussianHalfNormSq (D : ℕ) (g : Fin D → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin D, (g a) ^ 2

private def colorSliceCoeff (D : ℕ) {ι : Type*} (u : ι → ℝ) (a : Fin D)
    (p : ι × Fin D) : ℝ :=
  if p.2 = a then u p.1 else 0

private theorem colorGaussianVec_eq_linearComb (D : ℕ) {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (z : ι × Fin D → ℝ) (a : Fin D) :
    colorGaussianVec D u z a = ∑ p : ι × Fin D, colorSliceCoeff D u a p * z p := by
  unfold colorGaussianVec colorSliceCoeff
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

private theorem sum_colorSliceCoeff_mul (D : ℕ) {ι : Type*} [Fintype ι]
    (u w : ι → ℝ) (a b : Fin D) :
    (∑ p : ι × Fin D, colorSliceCoeff D u a p * colorSliceCoeff D w b p) =
      if a = b then ∑ i : ι, u i * w i else 0 := by
  unfold colorSliceCoeff
  rw [Fintype.sum_prod_type]
  by_cases hab : a = b
  · subst hab
    simp only [↓reduceIte]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun c _ => ?_
    by_cases hca : c = a
    · subst hca
      have hcb : c ≠ b := hab
      simp [hcb]
    · simp [hca]

private theorem sum_colorSliceCoeff_sq (D : ℕ) {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (a : Fin D) :
    (∑ p : ι × Fin D, (colorSliceCoeff D u a p) ^ 2) = ∑ i : ι, (u i) ^ 2 := by
  have h := sum_colorSliceCoeff_mul D u u a a
  simpa [pow_two] using h

/-- A single color coefficient has exactly a rescaled standard normal
law, including the case of a row of norm zero. -/
theorem map_colorGaussian_coordinate (D : ℕ) {ι : Type*} [Fintype ι]
    (u : ι → ℝ) (a : Fin D) :
    (stdNormalPi (ι × Fin D)).map (fun z => colorGaussianVec D u z a) =
      stdNormalMeasure.map (fun t : ℝ => Real.sqrt (∑ i, (u i) ^ 2) * t) := by
  simp_rw [colorGaussianVec_eq_linearComb]
  rw [map_linearComb_stdNormalPi, gaussianReal_zero_eq_map_sqrt, sum_colorSliceCoeff_sq]

theorem integrable_gaussianHalfNormSq (D : ℕ) {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    Integrable (fun z : ι × Fin D → ℝ => gaussianHalfNormSq D (colorGaussianVec D u z))
      (stdNormalPi (ι × Fin D)) := by
  unfold gaussianHalfNormSq
  refine (integrable_finsetSum Finset.univ fun a _ => ?_).const_mul (1 / 2 : ℝ)
  simp_rw [colorGaussianVec_eq_linearComb]
  exact integrable_linearComb_pow (colorSliceCoeff D u a) 2

theorem integral_gaussianHalfNormSq (D : ℕ) {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    (∫ z : ι × Fin D → ℝ, gaussianHalfNormSq D (colorGaussianVec D u z)
        ∂(stdNormalPi (ι × Fin D))) =
      ((D : ℝ) / 2) * ∑ i : ι, (u i) ^ 2 := by
  unfold gaussianHalfNormSq
  rw [integral_const_mul, integral_finsetSum Finset.univ fun a _ => by
    simp_rw [colorGaussianVec_eq_linearComb]
    exact integrable_linearComb_pow (colorSliceCoeff D u a) 2]
  have hterm : ∀ a : Fin D,
      (∫ z : ι × Fin D → ℝ, (colorGaussianVec D u z a) ^ 2 ∂(stdNormalPi (ι × Fin D))) =
        ∑ i : ι, (u i) ^ 2 := by
    intro a
    simp_rw [colorGaussianVec_eq_linearComb]
    rw [integral_linearComb_pow_two, sum_colorSliceCoeff_sq]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem integrable_gaussianHalfNormSq_mul (D : ℕ) {ι : Type*} [Fintype ι] (u w : ι → ℝ) :
    Integrable (fun z : ι × Fin D → ℝ =>
      gaussianHalfNormSq D (colorGaussianVec D u z) *
        gaussianHalfNormSq D (colorGaussianVec D w z))
      (stdNormalPi (ι × Fin D)) := by
  have hexp : (fun z : ι × Fin D → ℝ =>
      gaussianHalfNormSq D (colorGaussianVec D u z) *
        gaussianHalfNormSq D (colorGaussianVec D w z)) =
      fun z => (1 / 4 : ℝ) * ∑ a : Fin D, ∑ b : Fin D,
        (colorGaussianVec D u z a) ^ 2 * (colorGaussianVec D w z b) ^ 2 := by
    funext z
    unfold gaussianHalfNormSq
    have h1 : ((1 / 2 : ℝ) * ∑ a : Fin D, (colorGaussianVec D u z a) ^ 2) *
        ((1 / 2 : ℝ) * ∑ b : Fin D, (colorGaussianVec D w z b) ^ 2) =
        (1 / 4 : ℝ) * ((∑ a : Fin D, (colorGaussianVec D u z a) ^ 2) *
          (∑ b : Fin D, (colorGaussianVec D w z b) ^ 2)) := by ring
    rw [h1, Finset.sum_mul_sum]
  rw [hexp]
  refine (integrable_finsetSum Finset.univ fun a _ =>
    integrable_finsetSum Finset.univ fun b _ => ?_).const_mul (1 / 4 : ℝ)
  simp_rw [colorGaussianVec_eq_linearComb]
  exact integrable_linearComb_sq_mul_sq (colorSliceCoeff D u a) (colorSliceCoeff D w b)

/-- **Exact `D`-Color Quadratic Plaquette Wick Covariance Identity**:
`Cov(B'_u, B'_w) = (D / 2) * (∑ i, u_i * w_i)²`. -/
theorem cov_gaussianHalfNormSq_eq_wick (D : ℕ) {ι : Type*} [Fintype ι] (u w : ι → ℝ) :
    (∫ z : ι × Fin D → ℝ,
        gaussianHalfNormSq D (colorGaussianVec D u z) *
          gaussianHalfNormSq D (colorGaussianVec D w z) ∂(stdNormalPi (ι × Fin D))) -
      (∫ z : ι × Fin D → ℝ, gaussianHalfNormSq D (colorGaussianVec D u z)
          ∂(stdNormalPi (ι × Fin D))) *
        (∫ z : ι × Fin D → ℝ, gaussianHalfNormSq D (colorGaussianVec D w z)
          ∂(stdNormalPi (ι × Fin D))) =
      ((D : ℝ) / 2) * (∑ i : ι, u i * w i) ^ 2 := by
  have hexp : (fun z : ι × Fin D → ℝ =>
      gaussianHalfNormSq D (colorGaussianVec D u z) *
        gaussianHalfNormSq D (colorGaussianVec D w z)) =
      fun z => (1 / 4 : ℝ) * ∑ a : Fin D, ∑ b : Fin D,
        (colorGaussianVec D u z a) ^ 2 * (colorGaussianVec D w z b) ^ 2 := by
    funext z
    unfold gaussianHalfNormSq
    have h1 : ((1 / 2 : ℝ) * ∑ a : Fin D, (colorGaussianVec D u z a) ^ 2) *
        ((1 / 2 : ℝ) * ∑ b : Fin D, (colorGaussianVec D w z b) ^ 2) =
        (1 / 4 : ℝ) * ((∑ a : Fin D, (colorGaussianVec D u z a) ^ 2) *
          (∑ b : Fin D, (colorGaussianVec D w z b) ^ 2)) := by ring
    rw [h1, Finset.sum_mul_sum]
  rw [hexp, integral_const_mul,
    integral_finsetSum Finset.univ (fun a _ =>
      integrable_finsetSum Finset.univ fun b _ => by
        simp_rw [colorGaussianVec_eq_linearComb]
        exact integrable_linearComb_sq_mul_sq (colorSliceCoeff D u a) (colorSliceCoeff D w b)),
    integral_gaussianHalfNormSq, integral_gaussianHalfNormSq]
  have hinner : ∀ a : Fin D,
      (∫ z : ι × Fin D → ℝ, ∑ b : Fin D,
          (colorGaussianVec D u z a) ^ 2 * (colorGaussianVec D w z b) ^ 2
        ∂(stdNormalPi (ι × Fin D))) =
        (D : ℝ) * (∑ i : ι, (u i) ^ 2) * (∑ i : ι, (w i) ^ 2) +
          2 * (∑ i : ι, u i * w i) ^ 2 := by
    intro a
    rw [integral_finsetSum Finset.univ fun b _ => by
      simp_rw [colorGaussianVec_eq_linearComb]
      exact integrable_linearComb_sq_mul_sq (colorSliceCoeff D u a) (colorSliceCoeff D w b)]
    have hpair : ∀ b : Fin D,
        (∫ z : ι × Fin D → ℝ,
            (colorGaussianVec D u z a) ^ 2 * (colorGaussianVec D w z b) ^ 2
          ∂(stdNormalPi (ι × Fin D))) =
          (∑ i : ι, (u i) ^ 2) * (∑ i : ι, (w i) ^ 2) +
            (if a = b then 2 * (∑ i : ι, u i * w i) ^ 2 else 0) := by
      intro b
      simp_rw [colorGaussianVec_eq_linearComb]
      rw [integral_linearComb_sq_mul_sq, sum_colorSliceCoeff_sq, sum_colorSliceCoeff_sq,
        sum_colorSliceCoeff_mul]
      by_cases hab : a = b <;> simp [hab]
    simp_rw [hpair, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring
  have hsum_inner :
      (∑ a : Fin D, ∫ z : ι × Fin D → ℝ, ∑ b : Fin D,
          (colorGaussianVec D u z a) ^ 2 * (colorGaussianVec D w z b) ^ 2
        ∂(stdNormalPi (ι × Fin D))) =
      ∑ _a : Fin D, ((D : ℝ) * (∑ i : ι, (u i) ^ 2) * (∑ i : ι, (w i) ^ 2) +
        2 * (∑ i : ι, u i * w i) ^ 2) :=
    Finset.sum_congr rfl fun a _ => hinner a
  rw [hsum_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem sum_nonneg_cube_le (D : ℕ) {s : Fin D → ℝ} (hs : ∀ a, 0 ≤ s a) :
    (∑ a : Fin D, s a) ^ 3 ≤ (D : ℝ) ^ 2 * ∑ a : Fin D, (s a) ^ 3 := by
  have htriple : (∑ a : Fin D, s a) ^ 3 =
      ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, s a * s b * s c := by
    rw [pow_three, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => (mul_assoc _ _ _).symm
  have h_amgm : ∀ a b c : Fin D,
      s a * s b * s c ≤ ((s a) ^ 3 + (s b) ^ 3 + (s c) ^ 3) / 3 := by
    intro a b c
    have ha := hs a; have hb := hs b; have hc := hs c
    have hid : (s a) ^ 3 + (s b) ^ 3 + (s c) ^ 3 - 3 * (s a * s b * s c) =
        (1 / 2 : ℝ) * (s a + s b + s c) *
          ((s a - s b) ^ 2 + (s b - s c) ^ 2 + (s c - s a) ^ 2) := by ring
    have hnn : 0 ≤ (1 / 2 : ℝ) * (s a + s b + s c) *
        ((s a - s b) ^ 2 + (s b - s c) ^ 2 + (s c - s a) ^ 2) :=
      mul_nonneg (mul_nonneg (by norm_num) (by linarith))
        (add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _))
    linarith
  rw [htriple]
  calc
    ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D, s a * s b * s c
        ≤ ∑ a : Fin D, ∑ b : Fin D, ∑ c : Fin D,
          ((s a) ^ 3 + (s b) ^ 3 + (s c) ^ 3) / 3 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
            Finset.sum_le_sum fun c _ => h_amgm a b c
    _ = (D : ℝ) ^ 2 * ∑ a : Fin D, (s a) ^ 3 := by
          simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div]
          ring

theorem integrable_colorNormSq_cube (D : ℕ) {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    Integrable (fun z : ι × Fin D → ℝ => (∑ a : Fin D, (colorGaussianVec D u z a) ^ 2) ^ 3)
      (stdNormalPi (ι × Fin D)) := by
  have hmeas : Measurable (fun z : ι × Fin D → ℝ =>
      (∑ a : Fin D, (colorGaussianVec D u z a) ^ 2) ^ 3) :=
    (Finset.measurable_sum Finset.univ fun a _ =>
      (by simp_rw [colorGaussianVec_eq_linearComb]; exact (measurable_linearComb _).pow_const 2)).pow_const 3
  have hdom : Integrable (fun z : ι × Fin D → ℝ =>
      (D : ℝ) ^ 2 * ∑ a : Fin D, (colorGaussianVec D u z a) ^ 6)
      (stdNormalPi (ι × Fin D)) := by
    refine (integrable_finsetSum Finset.univ fun a _ => ?_).const_mul ((D : ℝ) ^ 2)
    simp_rw [colorGaussianVec_eq_linearComb]
    exact integrable_linearComb_pow (colorSliceCoeff D u a) 6
  refine hdom.mono hmeas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  have hnn : 0 ≤ (∑ a : Fin D, (colorGaussianVec D u z a) ^ 2) ^ 3 :=
    pow_nonneg (Finset.sum_nonneg fun a _ => sq_nonneg _) 3
  have hnn2 : 0 ≤ (D : ℝ) ^ 2 * ∑ a : Fin D, (colorGaussianVec D u z a) ^ 6 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ => by
      have : (colorGaussianVec D u z a) ^ 6 = ((colorGaussianVec D u z a) ^ 2) ^ 3 := by ring
      rw [this]; exact pow_nonneg (sq_nonneg _) 3)
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg hnn2]
  have hle := sum_nonneg_cube_le D (s := fun a => (colorGaussianVec D u z a) ^ 2)
    (fun a => sq_nonneg _)
  simpa only [show ∀ a : Fin D, ((colorGaussianVec D u z a) ^ 2) ^ 3 =
    (colorGaussianVec D u z a) ^ 6 from fun _ => by ring] using hle

/-- **6th-Moment Majorant for the One-Sided Product Loss**:
When `∑ i, u_i² ≤ 1` and `∑ i, w_i² ≤ 1`,
`∫ (B'_u)² * ‖G_w‖² ≤ (15 / 4) * D³`. -/
theorem integral_gaussianHalfNormSq_sq_mul_normSq_le (D : ℕ) {ι : Type*} [Fintype ι]
    {u w : ι → ℝ} (hu : ∑ i : ι, (u i) ^ 2 ≤ 1) (hw : ∑ i : ι, (w i) ^ 2 ≤ 1) :
    (∫ z : ι × Fin D → ℝ,
        (gaussianHalfNormSq D (colorGaussianVec D u z)) ^ 2 *
          (∑ a : Fin D, (colorGaussianVec D w z a) ^ 2) ∂(stdNormalPi (ι × Fin D))) ≤
      (15 / 4 : ℝ) * (D : ℝ) ^ 3 := by
  let f : (ι × Fin D → ℝ) → ℝ := fun z =>
    (gaussianHalfNormSq D (colorGaussianVec D u z)) ^ 2 *
      (∑ a : Fin D, (colorGaussianVec D w z a) ^ 2)
  let g : (ι × Fin D → ℝ) → ℝ := fun z =>
    (1 / 6 : ℝ) * ((D : ℝ) ^ 2 * ∑ a : Fin D, (colorGaussianVec D u z a) ^ 6) +
      (1 / 12 : ℝ) * ((D : ℝ) ^ 2 * ∑ a : Fin D, (colorGaussianVec D w z a) ^ 6)
  have hf_nn : ∀ z, 0 ≤ f z := fun z =>
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun a _ => sq_nonneg _)
  have hf_le_g : ∀ z, f z ≤ g z := by
    intro z
    set x : ℝ := ∑ a : Fin D, (colorGaussianVec D u z a) ^ 2
    set y : ℝ := ∑ a : Fin D, (colorGaussianVec D w z a) ^ 2
    have hx : 0 ≤ x := Finset.sum_nonneg fun a _ => sq_nonneg _
    have hy : 0 ≤ y := Finset.sum_nonneg fun a _ => sq_nonneg _
    have hamgm : (1 / 4 : ℝ) * x ^ 2 * y ≤ (1 / 6 : ℝ) * x ^ 3 + (1 / 12 : ℝ) * y ^ 3 := by
      have hid : 2 * x ^ 3 + y ^ 3 - 3 * x ^ 2 * y = (x - y) ^ 2 * (2 * x + y) := by ring
      have hnn : 0 ≤ (x - y) ^ 2 * (2 * x + y) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    have hfx : f z = (1 / 4 : ℝ) * x ^ 2 * y := by
      dsimp only [f, gaussianHalfNormSq, x, y]; ring
    have hcx : x ^ 3 ≤ (D : ℝ) ^ 2 * ∑ a : Fin D, (colorGaussianVec D u z a) ^ 6 := by
      have h := sum_nonneg_cube_le D (s := fun a => (colorGaussianVec D u z a) ^ 2)
        (fun _ => sq_nonneg _)
      simpa only [show ∀ a : Fin D, ((colorGaussianVec D u z a) ^ 2) ^ 3 =
        (colorGaussianVec D u z a) ^ 6 from fun _ => by ring] using h
    have hcy : y ^ 3 ≤ (D : ℝ) ^ 2 * ∑ a : Fin D, (colorGaussianVec D w z a) ^ 6 := by
      have h := sum_nonneg_cube_le D (s := fun a => (colorGaussianVec D w z a) ^ 2)
        (fun _ => sq_nonneg _)
      simpa only [show ∀ a : Fin D, ((colorGaussianVec D w z a) ^ 2) ^ 3 =
        (colorGaussianVec D w z a) ^ 6 from fun _ => by ring] using h
    dsimp only [g]
    linarith
  have hi_u6 : Integrable (fun z : ι × Fin D → ℝ =>
      ∑ a : Fin D, (colorGaussianVec D u z a) ^ 6) (stdNormalPi (ι × Fin D)) :=
    integrable_finsetSum Finset.univ fun a _ => by
      simp_rw [colorGaussianVec_eq_linearComb]
      exact integrable_linearComb_pow (colorSliceCoeff D u a) 6
  have hi_w6 : Integrable (fun z : ι × Fin D → ℝ =>
      ∑ a : Fin D, (colorGaussianVec D w z a) ^ 6) (stdNormalPi (ι × Fin D)) :=
    integrable_finsetSum Finset.univ fun a _ => by
      simp_rw [colorGaussianVec_eq_linearComb]
      exact integrable_linearComb_pow (colorSliceCoeff D w a) 6
  have hg_int : Integrable g (stdNormalPi (ι × Fin D)) :=
    ((hi_u6.const_mul ((D : ℝ) ^ 2)).const_mul (1 / 6 : ℝ)).add
      ((hi_w6.const_mul ((D : ℝ) ^ 2)).const_mul (1 / 12 : ℝ))
  have hf_meas : Measurable f :=
    (((Finset.measurable_sum Finset.univ fun a _ =>
      (by simp_rw [colorGaussianVec_eq_linearComb]; exact (measurable_linearComb _).pow_const 2)).const_mul
      (1 / 2 : ℝ)).pow_const 2).mul
      (Finset.measurable_sum Finset.univ fun a _ =>
        by simp_rw [colorGaussianVec_eq_linearComb]; exact (measurable_linearComb _).pow_const 2)
  have hf_int : Integrable f (stdNormalPi (ι × Fin D)) := by
    refine hg_int.mono hf_meas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have hgnn : 0 ≤ g z := le_trans (hf_nn z) (hf_le_g z)
    rw [Real.norm_of_nonneg (hf_nn z), Real.norm_of_nonneg hgnn]
    exact hf_le_g z
  have hu6_val : (∫ z : ι × Fin D → ℝ, ∑ a : Fin D, (colorGaussianVec D u z a) ^ 6
      ∂(stdNormalPi (ι × Fin D))) ≤ 15 * (D : ℝ) := by
    rw [integral_finsetSum Finset.univ fun a _ => by
      simp_rw [colorGaussianVec_eq_linearComb]
      exact integrable_linearComb_pow (colorSliceCoeff D u a) 6]
    have h1 : ∀ a : Fin D,
        (∫ z : ι × Fin D → ℝ, (colorGaussianVec D u z a) ^ 6 ∂(stdNormalPi (ι × Fin D))) ≤ 15 := by
      intro a
      simp_rw [colorGaussianVec_eq_linearComb]
      rw [integral_linearComb_pow_six, sum_colorSliceCoeff_sq]
      have hpow : (∑ i : ι, (u i) ^ 2) ^ 3 ≤ 1 :=
        pow_le_one₀ (Finset.sum_nonneg fun i _ => sq_nonneg _) hu
      linarith
    calc
      ∑ a : Fin D, ∫ z : ι × Fin D → ℝ, (colorGaussianVec D u z a) ^ 6
          ∂(stdNormalPi (ι × Fin D))
          ≤ ∑ _a : Fin D, (15 : ℝ) := Finset.sum_le_sum fun a _ => h1 a
      _ = 15 * (D : ℝ) := by simp [mul_comm]
  have hw6_val : (∫ z : ι × Fin D → ℝ, ∑ a : Fin D, (colorGaussianVec D w z a) ^ 6
      ∂(stdNormalPi (ι × Fin D))) ≤ 15 * (D : ℝ) := by
    rw [integral_finsetSum Finset.univ fun a _ => by
      simp_rw [colorGaussianVec_eq_linearComb]
      exact integrable_linearComb_pow (colorSliceCoeff D w a) 6]
    have h1 : ∀ a : Fin D,
        (∫ z : ι × Fin D → ℝ, (colorGaussianVec D w z a) ^ 6 ∂(stdNormalPi (ι × Fin D))) ≤ 15 := by
      intro a
      simp_rw [colorGaussianVec_eq_linearComb]
      rw [integral_linearComb_pow_six, sum_colorSliceCoeff_sq]
      have hpow : (∑ i : ι, (w i) ^ 2) ^ 3 ≤ 1 :=
        pow_le_one₀ (Finset.sum_nonneg fun i _ => sq_nonneg _) hw
      linarith
    calc
      ∑ a : Fin D, ∫ z : ι × Fin D → ℝ, (colorGaussianVec D w z a) ^ 6
          ∂(stdNormalPi (ι × Fin D))
          ≤ ∑ _a : Fin D, (15 : ℝ) := Finset.sum_le_sum fun a _ => h1 a
      _ = 15 * (D : ℝ) := by simp [mul_comm]
  calc
    (∫ z, f z ∂(stdNormalPi (ι × Fin D))) ≤ ∫ z, g z ∂(stdNormalPi (ι × Fin D)) :=
      integral_mono hf_int hg_int hf_le_g
    _ = (1 / 6 : ℝ) * ((D : ℝ) ^ 2 * ∫ z, ∑ a : Fin D, (colorGaussianVec D u z a) ^ 6
            ∂(stdNormalPi (ι × Fin D))) +
          (1 / 12 : ℝ) * ((D : ℝ) ^ 2 * ∫ z, ∑ a : Fin D, (colorGaussianVec D w z a) ^ 6
            ∂(stdNormalPi (ι × Fin D))) := by
          dsimp only [g]
          rw [integral_add ((hi_u6.const_mul _).const_mul _) ((hi_w6.const_mul _).const_mul _),
            integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ (1 / 6 : ℝ) * ((D : ℝ) ^ 2 * (15 * (D : ℝ))) +
          (1 / 12 : ℝ) * ((D : ℝ) ^ 2 * (15 * (D : ℝ))) := by
          gcongr
    _ = (15 / 4 : ℝ) * (D : ℝ) ^ 3 := by ring

/-! ## Section 4: Fourth-Moment-Free `L²`-Coupling Plaquette Covariance Lower Bound -/

private theorem hsNormSq_real_add_Expand {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    TruthMines.Core.LinearAlgebra.hsNormSq (((t : ℂ) • A) + B) =
      t ^ 2 * TruthMines.Core.LinearAlgebra.hsNormSq A + 2 * t * (TruthMines.Core.LinearAlgebra.hsInner A B).re +
        TruthMines.Core.LinearAlgebra.hsNormSq B := by
  have hre : ∀ M : Matrix (Fin N) (Fin N) ℂ,
      TruthMines.Core.LinearAlgebra.hsNormSq M = (TruthMines.Core.LinearAlgebra.hsInner M M).re := by
    intro M
    have h := congrArg Complex.re (TruthMines.Core.LinearAlgebra.hsInner_self_eq_hsNormSq M)
    simpa using h.symm
  rw [hre, hre, hre]
  unfold TruthMines.Core.LinearAlgebra.hsInner
  have hsym : ((Bᴴ * A).trace).re = ((Aᴴ * B).trace).re := by
    have hc : (Aᴴ * B)ᴴ = Bᴴ * A := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [← hc, Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul]
  simp only [← Complex.ofReal_mul, Complex.add_re, smul_eq_mul, Complex.re_ofReal_mul, hsym]
  ring

private theorem abs_hsInner_re_le_sqrt_mul_sqrt {N : ℕ}
    (A B : Matrix (Fin N) (Fin N) ℂ) :
    |(TruthMines.Core.LinearAlgebra.hsInner A B).re| ≤
      Real.sqrt (TruthMines.Core.LinearAlgebra.hsNormSq A) * Real.sqrt (TruthMines.Core.LinearAlgebra.hsNormSq B) := by
  set a : ℝ := TruthMines.Core.LinearAlgebra.hsNormSq A
  set b : ℝ := TruthMines.Core.LinearAlgebra.hsNormSq B
  set r : ℝ := (TruthMines.Core.LinearAlgebra.hsInner A B).re
  have ha : 0 ≤ a := TruthMines.Core.LinearAlgebra.hsNormSq_nonneg A
  have hb : 0 ≤ b := TruthMines.Core.LinearAlgebra.hsNormSq_nonneg B
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * a + 2 * t * r + b := by
    intro t
    have h1 := TruthMines.Core.LinearAlgebra.hsNormSq_nonneg (((t : ℂ) • A) + B)
    rwa [hsNormSq_real_add_Expand] at h1
  have hr_sq : r ^ 2 ≤ a * b := by
    rcases eq_or_lt_of_le ha with ha0 | ha_pos
    · by_contra hr_ne
      have hr0 : r ≠ 0 := by intro h0; apply hr_ne; rw [h0, ← ha0]; norm_num
      have hq := hquad (-(b + 1) / (2 * r))
      rw [← ha0] at hq
      have hsimp : (-(b + 1) / (2 * r)) ^ 2 * 0 +
          2 * (-(b + 1) / (2 * r)) * r + b = -1 := by
        field_simp [hr0]; ring
      linarith
    · have hq := hquad (-r / a)
      have hmul := mul_le_mul_of_nonneg_left hq (le_of_lt ha_pos)
      have hsimp : a * ((-r / a) ^ 2 * a + 2 * (-r / a) * r + b) = a * b - r ^ 2 := by
        field_simp [ne_of_gt ha_pos]; ring
      linarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul ha]
  exact Real.sqrt_le_sqrt hr_sq

theorem scaled_hsNormSq_comparison {N : ℕ} (hN : 1 ≤ N)
    (U G : Matrix (Fin N) (Fin N) ℂ) :
    ((1 / (2 * (N : ℝ))) * TruthMines.Core.LinearAlgebra.hsNormSq G -
        (1 / (2 * (N : ℝ))) * TruthMines.Core.LinearAlgebra.hsNormSq U ≤
      Real.sqrt ((1 / (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq G) *
        Real.sqrt ((1 / (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq (U - G))) ∧
    ((1 / (2 * (N : ℝ))) * TruthMines.Core.LinearAlgebra.hsNormSq U ≤
      (1 / (2 * (N : ℝ))) * TruthMines.Core.LinearAlgebra.hsNormSq G +
        Real.sqrt ((1 / (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq G) *
          Real.sqrt ((1 / (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq (U - G)) +
        (1 / (2 * (N : ℝ))) * TruthMines.Core.LinearAlgebra.hsNormSq (U - G)) := by
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let E : Matrix (Fin N) (Fin N) ℂ := U - G
  have hexp : TruthMines.Core.LinearAlgebra.hsNormSq U =
      TruthMines.Core.LinearAlgebra.hsNormSq G + 2 * (TruthMines.Core.LinearAlgebra.hsInner G E).re +
        TruthMines.Core.LinearAlgebra.hsNormSq E := by
    have h1 := hsNormSq_real_add_Expand G E 1
    have hU : (((1 : ℝ) : ℂ) • G) + E = U := by simp [E]
    rw [hU] at h1
    linarith
  have hcs := abs_hsInner_re_le_sqrt_mul_sqrt G E
  have hprod : (1 / (N : ℝ)) * (Real.sqrt (TruthMines.Core.LinearAlgebra.hsNormSq G) *
      Real.sqrt (TruthMines.Core.LinearAlgebra.hsNormSq E)) =
      Real.sqrt ((1 / (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq G) *
        Real.sqrt ((1 / (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq E) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have hsq : Real.sqrt (1 / (N : ℝ)) * Real.sqrt (1 / (N : ℝ)) = 1 / (N : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    calc
      1 / (N : ℝ) * (Real.sqrt (TruthMines.Core.LinearAlgebra.hsNormSq G) *
          Real.sqrt (TruthMines.Core.LinearAlgebra.hsNormSq E))
          = (Real.sqrt (1 / (N : ℝ)) * Real.sqrt (1 / (N : ℝ))) *
            (Real.sqrt (TruthMines.Core.LinearAlgebra.hsNormSq G) *
              Real.sqrt (TruthMines.Core.LinearAlgebra.hsNormSq E)) := by rw [hsq]
      _ = _ := by ring
  have hinner_bd : |(1 / (N : ℝ)) * (TruthMines.Core.LinearAlgebra.hsInner G E).re| ≤
      Real.sqrt ((1 / (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq G) *
        Real.sqrt ((1 / (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq E) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (N : ℝ)), ← hprod]
    exact mul_le_mul_of_nonneg_left hcs (by positivity)
  have hE_nn : 0 ≤ (1 / (2 * (N : ℝ))) * TruthMines.Core.LinearAlgebra.hsNormSq E :=
    mul_nonneg (by positivity) (TruthMines.Core.LinearAlgebra.hsNormSq_nonneg E)
  have hexp_div : (1 / (2 * (N : ℝ))) * TruthMines.Core.LinearAlgebra.hsNormSq U =
      (1 / (2 * (N : ℝ))) * TruthMines.Core.LinearAlgebra.hsNormSq G +
        (1 / (N : ℝ)) * (TruthMines.Core.LinearAlgebra.hsInner G E).re +
        (1 / (2 * (N : ℝ))) * TruthMines.Core.LinearAlgebra.hsNormSq E := by
    rw [hexp]; field_simp [ne_of_gt hNr]
  constructor
  · have hlow := (abs_le.mp hinner_bd).1
    dsimp only [E] at hexp_div hlow ⊢
    linarith
  · have hhi := (abs_le.mp hinner_bd).2
    dsimp only [E] at hexp_div hhi ⊢
    linarith

private theorem integrable_and_integral_mul_le_of_sq_bounds
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X Y : Ω → ℝ} (hX_meas : Measurable X) (hY_meas : Measurable Y)
    (hX_nn : ∀ ω, 0 ≤ X ω) (hY_nn : ∀ ω, 0 ≤ Y ω)
    (hX2_int : Integrable (fun ω => (X ω) ^ 2) P)
    (hY2_int : Integrable (fun ω => (Y ω) ^ 2) P)
    {C_X ε : ℝ} (hCX : 0 < C_X) (hε : 0 ≤ ε)
    (hX2_le : (∫ ω, (X ω) ^ 2 ∂P) ≤ C_X ^ 2)
    (hY2_le : (∫ ω, (Y ω) ^ 2 ∂P) ≤ ε ^ 2) :
    Integrable (fun ω => X ω * Y ω) P ∧ (∫ ω, X ω * Y ω ∂P) ≤ C_X * ε := by
  have hXY_int : Integrable (fun ω => X ω * Y ω) P := by
    refine (hX2_int.add hY2_int).mono (hX_meas.mul hY_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (mul_nonneg (hX_nn ω) (hY_nn ω)),
      Real.norm_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    nlinarith [sq_nonneg (X ω - Y ω)]
  refine ⟨hXY_int, le_of_forall_pos_le_add fun δ hδ => ?_⟩
  let ε' : ℝ := ε + δ / (2 * C_X)
  have hε'_pos : 0 < ε' := by positivity
  let α : ℝ := ε' / C_X
  have hα_pos : 0 < α := div_pos hε'_pos hCX
  have hpt : ∀ ω, X ω * Y ω ≤ (α / 2) * (X ω) ^ 2 + (1 / (2 * α)) * (Y ω) ^ 2 := by
    intro ω
    have hsq : 0 ≤ (α * X ω - Y ω) ^ 2 := sq_nonneg _
    have hmul : 2 * α * (X ω * Y ω) ≤ α ^ 2 * (X ω) ^ 2 + (Y ω) ^ 2 := by nlinarith
    have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * α)
    have h1 : 2 * α * (X ω * Y ω) / (2 * α) = X ω * Y ω := by
      field_simp [ne_of_gt hα_pos]
    have h2 : (α ^ 2 * (X ω) ^ 2 + (Y ω) ^ 2) / (2 * α) =
        (α / 2) * (X ω) ^ 2 + (1 / (2 * α)) * (Y ω) ^ 2 := by
      field_simp [ne_of_gt hα_pos]
    linarith
  have hdom_int : Integrable (fun ω => (α / 2) * (X ω) ^ 2 + (1 / (2 * α)) * (Y ω) ^ 2) P :=
    (hX2_int.const_mul _).add (hY2_int.const_mul _)
  have hint_le := integral_mono hXY_int hdom_int hpt
  rw [integral_add (hX2_int.const_mul _) (hY2_int.const_mul _),
    integral_const_mul, integral_const_mul] at hint_le
  have hε_le_ε' : ε ^ 2 ≤ ε' ^ 2 := by
    have : ε ≤ ε' := le_add_of_nonneg_right (by positivity)
    exact pow_le_pow_left₀ hε this 2
  have hbound : (α / 2) * (∫ ω, (X ω) ^ 2 ∂P) + (1 / (2 * α)) * (∫ ω, (Y ω) ^ 2 ∂P) ≤
      C_X * ε' := by
    calc
      (α / 2) * (∫ ω, (X ω) ^ 2 ∂P) + (1 / (2 * α)) * (∫ ω, (Y ω) ^ 2 ∂P)
          ≤ (α / 2) * C_X ^ 2 + (1 / (2 * α)) * ε' ^ 2 := by
            have h1 := mul_le_mul_of_nonneg_left hX2_le (by positivity : (0 : ℝ) ≤ α / 2)
            have h2 := mul_le_mul_of_nonneg_left (le_trans hY2_le hε_le_ε')
              (by positivity : (0 : ℝ) ≤ 1 / (2 * α))
            linarith
      _ = C_X * ε' := by
            dsimp only [α]
            field_simp [ne_of_gt hCX, ne_of_gt hε'_pos]
            ring
  have hfin : C_X * ε' = C_X * ε + δ / 2 := by
    dsimp only [ε']
    field_simp [ne_of_gt hCX]
  linarith

private theorem oneSided_prod_ge_sub {B₀ Br B'₀ B'r Δ₀ Δr : ℝ}
    (_hB₀ : 0 ≤ B₀) (_hBr : 0 ≤ Br) (hB'₀ : 0 ≤ B'₀) (hB'r : 0 ≤ B'r)
    (hΔ₀ : 0 ≤ Δ₀) (hΔr : 0 ≤ Δr)
    (hloss₀ : B'₀ - B₀ ≤ Δ₀) (hlossr : B'r - Br ≤ Δr) :
    B'₀ * B'r - B'₀ * Δr - B'r * Δ₀ ≤ B₀ * Br := by
  let L₀ : ℝ := max 0 (B'₀ - B₀)
  let Lr : ℝ := max 0 (B'r - Br)
  have hL₀_nn : 0 ≤ L₀ := le_max_left _ _
  have hLr_nn : 0 ≤ Lr := le_max_left _ _
  have hL₀_le : L₀ ≤ Δ₀ := max_le hΔ₀ hloss₀
  have hLr_le : Lr ≤ Δr := max_le hΔr hlossr
  have hmin₀_nn : 0 ≤ B'₀ - L₀ := by
    dsimp only [L₀]
    rcases le_total 0 (B'₀ - B₀) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hminr_nn : 0 ≤ B'r - Lr := by
    dsimp only [Lr]
    rcases le_total 0 (B'r - Br) with h | h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  have hmin₀_le : B'₀ - L₀ ≤ B₀ := by have : B'₀ - B₀ ≤ L₀ := le_max_right _ _; linarith
  have hminr_le : B'r - Lr ≤ Br := by have : B'r - Br ≤ Lr := le_max_right _ _; linarith
  calc
    B'₀ * B'r - B'₀ * Δr - B'r * Δ₀
        ≤ B'₀ * B'r - B'₀ * Lr - B'r * L₀ := by
          nlinarith [mul_le_mul_of_nonneg_left hLr_le hB'₀,
            mul_le_mul_of_nonneg_left hL₀_le hB'r]
    _ ≤ (B'₀ - L₀) * (B'r - Lr) := by nlinarith [mul_nonneg hL₀_nn hLr_nn]
    _ ≤ B₀ * Br := mul_le_mul hmin₀_le hminr_le hminr_nn (by linarith)

theorem measurable_hsNormSq_of_entries {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {M : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hM : ∀ j k : Fin N, Measurable (fun ω => M ω j k)) :
    Measurable (fun ω => TruthMines.Core.LinearAlgebra.hsNormSq (M ω)) := by
  unfold TruthMines.Core.LinearAlgebra.hsNormSq
  refine Finset.measurable_sum Finset.univ fun j _ =>
    Finset.measurable_sum Finset.univ fun k _ => ?_
  exact (continuous_norm.measurable.comp (hM j k)).pow_const 2

private theorem measurable_colorGaussianVec (D : ℕ) {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    Measurable (colorGaussianVec D u) := by
  refine measurable_pi_iff.mpr fun a => ?_
  unfold colorGaussianVec
  exact Finset.measurable_sum Finset.univ fun i _ =>
    measurable_const.mul (measurable_pi_apply (i, a))

private theorem measurable_gaussianHalfNormSq_color (D : ℕ) {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    Measurable (fun z : ι × Fin D → ℝ => gaussianHalfNormSq D (colorGaussianVec D u z)) := by
  unfold gaussianHalfNormSq
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun a _ => ?_)
  exact ((measurable_pi_apply a).comp (measurable_colorGaussianVec D u)).pow_const 2

private theorem measurable_colorNormSq (D : ℕ) {ι : Type*} [Fintype ι] (u : ι → ℝ) :
    Measurable (fun z : ι × Fin D → ℝ => ∑ a : Fin D, (colorGaussianVec D u z a) ^ 2) :=
  Finset.measurable_sum Finset.univ fun a _ =>
    ((measurable_pi_apply a).comp (measurable_colorGaussianVec D u)).pow_const 2

private theorem integrable_gaussianHalfNormSq_sq_mul_normSq (D : ℕ) {ι : Type*} [Fintype ι]
    (u w : ι → ℝ) :
    Integrable (fun z : ι × Fin D → ℝ =>
      (gaussianHalfNormSq D (colorGaussianVec D u z)) ^ 2 *
        (∑ a : Fin D, (colorGaussianVec D w z a) ^ 2))
      (stdNormalPi (ι × Fin D)) := by
  have hdom : Integrable (fun z : ι × Fin D → ℝ =>
      (1 / 6 : ℝ) * (∑ a : Fin D, (colorGaussianVec D u z a) ^ 2) ^ 3 +
        (1 / 12 : ℝ) * (∑ a : Fin D, (colorGaussianVec D w z a) ^ 2) ^ 3)
      (stdNormalPi (ι × Fin D)) :=
    ((integrable_colorNormSq_cube D u).const_mul _).add
      ((integrable_colorNormSq_cube D w).const_mul _)
  refine hdom.mono
    (((measurable_gaussianHalfNormSq_color D u).pow_const 2).mul
      (measurable_colorNormSq D w)).aestronglyMeasurable
    (Eventually.of_forall fun z => ?_)
  set x := ∑ a : Fin D, (colorGaussianVec D u z a) ^ 2
  set y := ∑ a : Fin D, (colorGaussianVec D w z a) ^ 2
  have hx : 0 ≤ x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hy : 0 ≤ y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hy),
    Real.norm_of_nonneg (by positivity)]
  change ((1 / 2 : ℝ) * x) ^ 2 * y ≤ (1 / 6 : ℝ) * x ^ 3 + (1 / 12 : ℝ) * y ^ 3
  have hid : 2 * x ^ 3 + y ^ 3 - 3 * x ^ 2 * y = (x - y) ^ 2 * (2 * x + y) := by ring
  nlinarith [sq_nonneg (x - y)]

private theorem mp_integral_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β}
    (hmp : MeasurePreserving f μ ν) {g : β → ℝ} (hg : Measurable g) :
    (∫ x, g (f x) ∂μ) = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.aemeasurable hg.aestronglyMeasurable]

theorem hsNormSq_sub_le_two_mul_add {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    TruthMines.Core.LinearAlgebra.hsNormSq (A - B) ≤
      2 * TruthMines.Core.LinearAlgebra.hsNormSq A + 2 * TruthMines.Core.LinearAlgebra.hsNormSq B := by
  have hexp1 := hsNormSq_real_add_Expand A (-B) 1
  have hexp2 := hsNormSq_real_add_Expand A B 1
  have hneg : TruthMines.Core.LinearAlgebra.hsNormSq (-B) = TruthMines.Core.LinearAlgebra.hsNormSq B := by
    unfold TruthMines.Core.LinearAlgebra.hsNormSq; simp
  have h1 : (((1 : ℝ) : ℂ) • A) + (-B) = A - B := by simp [sub_eq_add_neg]
  have h2 : (((1 : ℝ) : ℂ) • A) + B = A + B := by simp
  rw [h1, hneg] at hexp1
  rw [h2] at hexp2
  have hlin : (TruthMines.Core.LinearAlgebra.hsInner A (-B)).re = -(TruthMines.Core.LinearAlgebra.hsInner A B).re := by
    unfold TruthMines.Core.LinearAlgebra.hsInner
    rw [Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]
  rw [hlin] at hexp1
  have hnn := TruthMines.Core.LinearAlgebra.hsNormSq_nonneg (A + B)
  linarith

/-- **Master Fourth-Moment-Free `L²`-Coupling Plaquette Covariance Lower Bound**:
On any probability space `(Ω, P)` (`1 ≤ N`) carrying a `stdNormalPi (ι × Fin D)` Gaussian
projection `π_Z`, entrywise-measurable rescaled plaquette deviations
`u₀, u_r : Ω → Matrix (Fin N) (Fin N) ℂ` uniformly bounded by `hsNormSq (u₀ ω) ≤ M_bd` and
`hsNormSq (u_r ω) ≤ M_bd`, coefficient vectors `v₀, v_r : ι → ℝ` satisfying
`∑ i, (v₀ i)² ≤ 1` and `∑ i, (v_r i)² ≤ 1`, and a continuous isometric embedding
`Φ : (Fin D → ℝ) → Matrix (Fin N) (Fin N) ℂ` satisfying `hsNormSq (Φ g) = N * ∑ a, g_a²`,
if `G_p(ω) = colorGaussianVec D v_p (π_Z ω)` (`p ∈ {0, r}`) and the `L²` curvature coupling
errors satisfy `(1 / N) * ∫ hsNormSq (u_p - Φ (G_p)) ≤ ε²` with `0 ≤ ε ≤ 1`, then
`Cov_P(B₀, B_r) ≥ (D / 2) * (∑ i, v₀ i * v_r i)² - 8 * (D + 1)² * ε`,
where `B_p(ω) = (1 / (2 N)) * hsNormSq (u_p ω)` — requiring **no fourth-moment bound** on `u_p`. -/
theorem covariance_ge_wick_sub_of_l2Coupling
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N D : ℕ} (hN : 1 ≤ N)
    {ι : Type*} [Fintype ι]
    {π_Z : Ω → (ι × Fin D → ℝ)} (hZ : MeasurePreserving π_Z P (stdNormalPi (ι × Fin D)))
    {Φ : (Fin D → ℝ) → Matrix (Fin N) (Fin N) ℂ} (hΦ_cont : Continuous Φ)
    (hΦ_iso : ∀ g : Fin D → ℝ, TruthMines.Core.LinearAlgebra.hsNormSq (Φ g) = (N : ℝ) * ∑ a : Fin D, (g a) ^ 2)
    {u₀ u_r : Ω → Matrix (Fin N) (Fin N) ℂ}
    (hu₀_meas : ∀ j k : Fin N, Measurable (fun ω => u₀ ω j k))
    (hur_meas : ∀ j k : Fin N, Measurable (fun ω => u_r ω j k))
    {M_bd : ℝ} (hu₀_bd : ∀ ω, TruthMines.Core.LinearAlgebra.hsNormSq (u₀ ω) ≤ M_bd)
    (hur_bd : ∀ ω, TruthMines.Core.LinearAlgebra.hsNormSq (u_r ω) ≤ M_bd)
    {v₀ v_r : ι → ℝ} (hv₀ : ∑ i : ι, (v₀ i) ^ 2 ≤ 1) (hvr : ∑ i : ι, (v_r i) ^ 2 ≤ 1)
    {ε : ℝ} (hε_nn : 0 ≤ ε) (hε_le : ε ≤ 1)
    (herr₀ : (1 / (N : ℝ)) * (∫ ω, TruthMines.Core.LinearAlgebra.hsNormSq (u₀ ω -
        Φ (colorGaussianVec D v₀ (π_Z ω))) ∂P) ≤ ε ^ 2)
    (herr_r : (1 / (N : ℝ)) * (∫ ω, TruthMines.Core.LinearAlgebra.hsNormSq (u_r ω -
        Φ (colorGaussianVec D v_r (π_Z ω))) ∂P) ≤ ε ^ 2) :
    let B₀ : Ω → ℝ := fun ω => (1 / (2 * (N : ℝ))) * TruthMines.Core.LinearAlgebra.hsNormSq (u₀ ω)
    let Br : Ω → ℝ := fun ω => (1 / (2 * (N : ℝ))) * TruthMines.Core.LinearAlgebra.hsNormSq (u_r ω)
    ((D : ℝ) / 2) * (∑ i : ι, v₀ i * v_r i) ^ 2 - 8 * ((D : ℝ) + 1) ^ 2 * ε ≤
      (∫ ω, B₀ ω * Br ω ∂P) - (∫ ω, B₀ ω ∂P) * (∫ ω, Br ω ∂P) := by
  intro B₀ Br
  have hNr : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hΦ_entry_cont : ∀ j k : Fin N, Continuous (fun g : Fin D → ℝ => Φ g j k) := by
    intro j k
    change Continuous ((fun M : Fin N → Fin N → ℂ => M j k) ∘ Φ)
    exact ((continuous_apply k).comp (continuous_apply j)).comp hΦ_cont
  have hG₀_meas : Measurable (fun ω => colorGaussianVec D v₀ (π_Z ω)) :=
    (measurable_colorGaussianVec D v₀).comp hZ.measurable
  have hGr_meas : Measurable (fun ω => colorGaussianVec D v_r (π_Z ω)) :=
    (measurable_colorGaussianVec D v_r).comp hZ.measurable
  have hB₀_meas : Measurable B₀ :=
    measurable_const.mul (measurable_hsNormSq_of_entries hu₀_meas)
  have hBr_meas : Measurable Br :=
    measurable_const.mul (measurable_hsNormSq_of_entries hur_meas)
  have hdiff₀_meas : Measurable (fun ω =>
      TruthMines.Core.LinearAlgebra.hsNormSq (u₀ ω - Φ (colorGaussianVec D v₀ (π_Z ω)))) :=
    measurable_hsNormSq_of_entries fun j k =>
      (hu₀_meas j k).sub ((hΦ_entry_cont j k).measurable.comp hG₀_meas)
  have hdiffr_meas : Measurable (fun ω =>
      TruthMines.Core.LinearAlgebra.hsNormSq (u_r ω - Φ (colorGaussianVec D v_r (π_Z ω)))) :=
    measurable_hsNormSq_of_entries fun j k =>
      (hur_meas j k).sub ((hΦ_entry_cont j k).measurable.comp hGr_meas)
  let B'₀ : Ω → ℝ := fun ω => gaussianHalfNormSq D (colorGaussianVec D v₀ (π_Z ω))
  let B'r : Ω → ℝ := fun ω => gaussianHalfNormSq D (colorGaussianVec D v_r (π_Z ω))
  let nG₀ : Ω → ℝ := fun ω => Real.sqrt (∑ a : Fin D, (colorGaussianVec D v₀ (π_Z ω) a) ^ 2)
  let nGr : Ω → ℝ := fun ω => Real.sqrt (∑ a : Fin D, (colorGaussianVec D v_r (π_Z ω) a) ^ 2)
  let e₀ : Ω → ℝ := fun ω =>
    Real.sqrt ((1 / (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq (u₀ ω - Φ (colorGaussianVec D v₀ (π_Z ω))))
  let er : Ω → ℝ := fun ω =>
    Real.sqrt ((1 / (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq (u_r ω - Φ (colorGaussianVec D v_r (π_Z ω))))
  have hB'₀_meas : Measurable B'₀ := (measurable_gaussianHalfNormSq_color D v₀).comp hZ.measurable
  have hB'r_meas : Measurable B'r := (measurable_gaussianHalfNormSq_color D v_r).comp hZ.measurable
  have hnG₀_meas : Measurable nG₀ :=
    Real.continuous_sqrt.measurable.comp ((measurable_colorNormSq D v₀).comp hZ.measurable)
  have hnGr_meas : Measurable nGr :=
    Real.continuous_sqrt.measurable.comp ((measurable_colorNormSq D v_r).comp hZ.measurable)
  have he₀_meas : Measurable e₀ :=
    Real.continuous_sqrt.measurable.comp (measurable_const.mul hdiff₀_meas)
  have her_meas : Measurable er :=
    Real.continuous_sqrt.measurable.comp (measurable_const.mul hdiffr_meas)
  have hB₀_int : Integrable B₀ P := by
    refine (integrable_const ((1 / (2 * (N : ℝ))) * max 0 M_bd)).mono
      hB₀_meas.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    have hnn : 0 ≤ B₀ ω := mul_nonneg (by positivity) (TruthMines.Core.LinearAlgebra.hsNormSq_nonneg _)
    rw [Real.norm_of_nonneg hnn,
      Real.norm_of_nonneg (mul_nonneg (by positivity) (le_max_left 0 M_bd))]
    exact mul_le_mul_of_nonneg_left (le_trans (hu₀_bd ω) (le_max_right 0 M_bd)) (by positivity)
  have hBr_int : Integrable Br P := by
    refine (integrable_const ((1 / (2 * (N : ℝ))) * max 0 M_bd)).mono
      hBr_meas.aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    have hnn : 0 ≤ Br ω := mul_nonneg (by positivity) (TruthMines.Core.LinearAlgebra.hsNormSq_nonneg _)
    rw [Real.norm_of_nonneg hnn,
      Real.norm_of_nonneg (mul_nonneg (by positivity) (le_max_left 0 M_bd))]
    exact mul_le_mul_of_nonneg_left (le_trans (hur_bd ω) (le_max_right 0 M_bd)) (by positivity)
  have hB₀Br_int : Integrable (fun ω => B₀ ω * Br ω) P := by
    let K : ℝ := (1 / (2 * (N : ℝ))) * max 0 M_bd
    refine (integrable_const (K * K)).mono (hB₀_meas.mul hBr_meas).aestronglyMeasurable
      (Eventually.of_forall fun ω => ?_)
    have h0nn : 0 ≤ B₀ ω := mul_nonneg (by positivity) (TruthMines.Core.LinearAlgebra.hsNormSq_nonneg _)
    have hrnn : 0 ≤ Br ω := mul_nonneg (by positivity) (TruthMines.Core.LinearAlgebra.hsNormSq_nonneg _)
    have hKnn : 0 ≤ K := mul_nonneg (by positivity) (le_max_left 0 M_bd)
    rw [Real.norm_of_nonneg (mul_nonneg h0nn hrnn), Real.norm_of_nonneg (mul_nonneg hKnn hKnn)]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (le_trans (hu₀_bd ω) (le_max_right 0 M_bd)) (by positivity))
      (mul_le_mul_of_nonneg_left (le_trans (hur_bd ω) (le_max_right 0 M_bd)) (by positivity))
      hrnn hKnn
  have he₀_sq_eq : ∀ ω, (e₀ ω) ^ 2 =
      (1 / (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq (u₀ ω - Φ (colorGaussianVec D v₀ (π_Z ω))) :=
    fun ω => Real.sq_sqrt (mul_nonneg (by positivity) (TruthMines.Core.LinearAlgebra.hsNormSq_nonneg _))
  have her_sq_eq : ∀ ω, (er ω) ^ 2 =
      (1 / (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq (u_r ω - Φ (colorGaussianVec D v_r (π_Z ω))) :=
    fun ω => Real.sq_sqrt (mul_nonneg (by positivity) (TruthMines.Core.LinearAlgebra.hsNormSq_nonneg _))
  have hB'₀_int : Integrable B'₀ P :=
    hZ.integrable_comp_of_integrable (integrable_gaussianHalfNormSq D v₀)
  have hB'r_int : Integrable B'r P :=
    hZ.integrable_comp_of_integrable (integrable_gaussianHalfNormSq D v_r)
  have hB'₀B'r_int : Integrable (fun ω => B'₀ ω * B'r ω) P :=
    hZ.integrable_comp_of_integrable (integrable_gaussianHalfNormSq_mul D v₀ v_r)
  have he₀2_int : Integrable (fun ω => (e₀ ω) ^ 2) P := by
    refine ((integrable_const ((2 / (N : ℝ)) * max 0 M_bd)).add (hB'₀_int.const_mul 4)).mono
      (he₀_meas.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    dsimp only [Pi.add_apply]
    have hnn : 0 ≤ (e₀ ω) ^ 2 := sq_nonneg _
    have hB'nn : 0 ≤ B'₀ ω := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity), he₀_sq_eq]
    have hsub := hsNormSq_sub_le_two_mul_add (u₀ ω) (Φ (colorGaussianVec D v₀ (π_Z ω)))
    have hiso : (1 / (N : ℝ)) * (2 * TruthMines.Core.LinearAlgebra.hsNormSq (Φ (colorGaussianVec D v₀ (π_Z ω)))) =
        4 * B'₀ ω := by
      rw [hΦ_iso]; dsimp only [B'₀, gaussianHalfNormSq]; field_simp [ne_of_gt hNr]; ring
    have hm := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
    have h1 : (1 / (N : ℝ)) * (2 * TruthMines.Core.LinearAlgebra.hsNormSq (u₀ ω) +
        2 * TruthMines.Core.LinearAlgebra.hsNormSq (Φ (colorGaussianVec D v₀ (π_Z ω)))) =
        (2 / (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq (u₀ ω) + 4 * B'₀ ω := by
      rw [mul_add, hiso]; ring
    have h2 : (2 / (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq (u₀ ω) ≤ (2 / (N : ℝ)) * max 0 M_bd :=
      mul_le_mul_of_nonneg_left (le_trans (hu₀_bd ω) (le_max_right 0 M_bd)) (by positivity)
    linarith
  have her2_int : Integrable (fun ω => (er ω) ^ 2) P := by
    refine ((integrable_const ((2 / (N : ℝ)) * max 0 M_bd)).add (hB'r_int.const_mul 4)).mono
      (her_meas.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
    dsimp only [Pi.add_apply]
    have hnn : 0 ≤ (er ω) ^ 2 := sq_nonneg _
    have hB'nn : 0 ≤ B'r ω := mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (by positivity), her_sq_eq]
    have hsub := hsNormSq_sub_le_two_mul_add (u_r ω) (Φ (colorGaussianVec D v_r (π_Z ω)))
    have hiso : (1 / (N : ℝ)) * (2 * TruthMines.Core.LinearAlgebra.hsNormSq (Φ (colorGaussianVec D v_r (π_Z ω)))) =
        4 * B'r ω := by
      rw [hΦ_iso]; dsimp only [B'r, gaussianHalfNormSq]; field_simp [ne_of_gt hNr]; ring
    have hm := mul_le_mul_of_nonneg_left hsub (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
    have h1 : (1 / (N : ℝ)) * (2 * TruthMines.Core.LinearAlgebra.hsNormSq (u_r ω) +
        2 * TruthMines.Core.LinearAlgebra.hsNormSq (Φ (colorGaussianVec D v_r (π_Z ω)))) =
        (2 / (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq (u_r ω) + 4 * B'r ω := by
      rw [mul_add, hiso]; ring
    have h2 : (2 / (N : ℝ)) * TruthMines.Core.LinearAlgebra.hsNormSq (u_r ω) ≤ (2 / (N : ℝ)) * max 0 M_bd :=
      mul_le_mul_of_nonneg_left (le_trans (hur_bd ω) (le_max_right 0 M_bd)) (by positivity)
    linarith
  have he₀2_le : (∫ ω, (e₀ ω) ^ 2 ∂P) ≤ ε ^ 2 := by
    simp_rw [he₀_sq_eq]; rwa [integral_const_mul]
  have her2_le : (∫ ω, (er ω) ^ 2 ∂P) ≤ ε ^ 2 := by
    simp_rw [her_sq_eq]; rwa [integral_const_mul]
  have hcomp₀ : ∀ ω,
      (B'₀ ω - B₀ ω ≤ nG₀ ω * e₀ ω) ∧
      (B₀ ω ≤ B'₀ ω + nG₀ ω * e₀ ω + (1 / 2 : ℝ) * (e₀ ω) ^ 2) := by
    intro ω
    rcases scaled_hsNormSq_comparison hN (u₀ ω) (Φ (colorGaussianVec D v₀ (π_Z ω))) with ⟨h1, h2⟩
    have hiso1 : (1 / (2 * (N : ℝ))) *
        TruthMines.Core.LinearAlgebra.hsNormSq (Φ (colorGaussianVec D v₀ (π_Z ω))) = B'₀ ω := by
      rw [hΦ_iso]; dsimp only [B'₀, gaussianHalfNormSq]; field_simp [ne_of_gt hNr]
    have hiso2 : Real.sqrt ((1 / (N : ℝ)) *
        TruthMines.Core.LinearAlgebra.hsNormSq (Φ (colorGaussianVec D v₀ (π_Z ω)))) = nG₀ ω := by
      rw [hΦ_iso]
      have hmul : (1 / (N : ℝ)) * ((N : ℝ) * ∑ a : Fin D, (colorGaussianVec D v₀ (π_Z ω) a) ^ 2) =
          ∑ a : Fin D, (colorGaussianVec D v₀ (π_Z ω) a) ^ 2 := by field_simp [ne_of_gt hNr]
      rw [hmul]
    have he_half : (1 / (2 * (N : ℝ))) *
        TruthMines.Core.LinearAlgebra.hsNormSq (u₀ ω - Φ (colorGaussianVec D v₀ (π_Z ω))) =
        (1 / 2 : ℝ) * (e₀ ω) ^ 2 := by
      rw [he₀_sq_eq]; field_simp [ne_of_gt hNr]
    rw [hiso1, hiso2] at h1 h2
    rw [he_half] at h2
    exact ⟨h1, h2⟩
  have hcompr : ∀ ω,
      (B'r ω - Br ω ≤ nGr ω * er ω) ∧
      (Br ω ≤ B'r ω + nGr ω * er ω + (1 / 2 : ℝ) * (er ω) ^ 2) := by
    intro ω
    rcases scaled_hsNormSq_comparison hN (u_r ω) (Φ (colorGaussianVec D v_r (π_Z ω))) with ⟨h1, h2⟩
    have hiso1 : (1 / (2 * (N : ℝ))) *
        TruthMines.Core.LinearAlgebra.hsNormSq (Φ (colorGaussianVec D v_r (π_Z ω))) = B'r ω := by
      rw [hΦ_iso]; dsimp only [B'r, gaussianHalfNormSq]; field_simp [ne_of_gt hNr]
    have hiso2 : Real.sqrt ((1 / (N : ℝ)) *
        TruthMines.Core.LinearAlgebra.hsNormSq (Φ (colorGaussianVec D v_r (π_Z ω)))) = nGr ω := by
      rw [hΦ_iso]
      have hmul : (1 / (N : ℝ)) * ((N : ℝ) * ∑ a : Fin D, (colorGaussianVec D v_r (π_Z ω) a) ^ 2) =
          ∑ a : Fin D, (colorGaussianVec D v_r (π_Z ω) a) ^ 2 := by field_simp [ne_of_gt hNr]
      rw [hmul]
    have he_half : (1 / (2 * (N : ℝ))) *
        TruthMines.Core.LinearAlgebra.hsNormSq (u_r ω - Φ (colorGaussianVec D v_r (π_Z ω))) =
        (1 / 2 : ℝ) * (er ω) ^ 2 := by
      rw [her_sq_eq]; field_simp [ne_of_gt hNr]
    rw [hiso1, hiso2] at h1 h2
    rw [he_half] at h2
    exact ⟨h1, h2⟩
  have h6_0r_eq : (fun ω => (B'₀ ω * nGr ω) ^ 2) =
      fun ω => (gaussianHalfNormSq D (colorGaussianVec D v₀ (π_Z ω))) ^ 2 *
        (∑ a : Fin D, (colorGaussianVec D v_r (π_Z ω) a) ^ 2) := by
    funext ω
    dsimp only [B'₀, nGr]
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have h6_r0_eq : (fun ω => (B'r ω * nG₀ ω) ^ 2) =
      fun ω => (gaussianHalfNormSq D (colorGaussianVec D v_r (π_Z ω))) ^ 2 *
        (∑ a : Fin D, (colorGaussianVec D v₀ (π_Z ω) a) ^ 2) := by
    funext ω
    dsimp only [B'r, nG₀]
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  have h6_0r_int : Integrable (fun ω => (B'₀ ω * nGr ω) ^ 2) P := by
    rw [h6_0r_eq]
    exact hZ.integrable_comp_of_integrable (integrable_gaussianHalfNormSq_sq_mul_normSq D v₀ v_r)
  have h6_r0_int : Integrable (fun ω => (B'r ω * nG₀ ω) ^ 2) P := by
    rw [h6_r0_eq]
    exact hZ.integrable_comp_of_integrable (integrable_gaussianHalfNormSq_sq_mul_normSq D v_r v₀)
  have h6_0r_bd : (∫ ω, (B'₀ ω * nGr ω) ^ 2 ∂P) ≤ (2 * ((D : ℝ) + 1) ^ 2) ^ 2 := by
    rw [h6_0r_eq, mp_integral_comp hZ
      (g := fun z => (gaussianHalfNormSq D (colorGaussianVec D v₀ z)) ^ 2 *
        (∑ a : Fin D, (colorGaussianVec D v_r z a) ^ 2))
      (((measurable_gaussianHalfNormSq_color D v₀).pow_const 2).mul (measurable_colorNormSq D v_r))]
    refine (integral_gaussianHalfNormSq_sq_mul_normSq_le D hv₀ hvr).trans ?_
    have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    nlinarith [sq_nonneg (D : ℝ)]
  have h6_r0_bd : (∫ ω, (B'r ω * nG₀ ω) ^ 2 ∂P) ≤ (2 * ((D : ℝ) + 1) ^ 2) ^ 2 := by
    rw [h6_r0_eq, mp_integral_comp hZ
      (g := fun z => (gaussianHalfNormSq D (colorGaussianVec D v_r z)) ^ 2 *
        (∑ a : Fin D, (colorGaussianVec D v₀ z a) ^ 2))
      (((measurable_gaussianHalfNormSq_color D v_r).pow_const 2).mul (measurable_colorNormSq D v₀))]
    refine (integral_gaussianHalfNormSq_sq_mul_normSq_le D hvr hv₀).trans ?_
    have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
    nlinarith [sq_nonneg (D : ℝ)]
  rcases integrable_and_integral_mul_le_of_sq_bounds
      (X := fun ω => B'₀ ω * nGr ω) (Y := er)
      (hB'₀_meas.mul hnGr_meas) her_meas
      (fun _ => mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (Real.sqrt_nonneg _))
      (fun _ => Real.sqrt_nonneg _)
      h6_0r_int her2_int (by positivity : (0 : ℝ) < 2 * ((D : ℝ) + 1) ^ 2)
      hε_nn h6_0r_bd her2_le with ⟨hloss1_int, hloss1_le⟩
  rcases integrable_and_integral_mul_le_of_sq_bounds
      (X := fun ω => B'r ω * nG₀ ω) (Y := e₀)
      (hB'r_meas.mul hnG₀_meas) he₀_meas
      (fun _ => mul_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (Real.sqrt_nonneg _))
      (fun _ => Real.sqrt_nonneg _)
      h6_r0_int he₀2_int (by positivity : (0 : ℝ) < 2 * ((D : ℝ) + 1) ^ 2)
      hε_nn h6_r0_bd he₀2_le with ⟨hloss2_int, hloss2_le⟩
  have hprod_ge : (∫ ω, B'₀ ω * B'r ω ∂P) - 4 * ((D : ℝ) + 1) ^ 2 * ε ≤
      ∫ ω, B₀ ω * Br ω ∂P := by
    have hpt : ∀ ω, ((fun ω => B'₀ ω * B'r ω) - (fun ω => (B'₀ ω * nGr ω) * er ω) -
        (fun ω => (B'r ω * nG₀ ω) * e₀ ω)) ω ≤ B₀ ω * Br ω := by
      intro ω
      dsimp only [Pi.sub_apply]
      have h1 := oneSided_prod_ge_sub
        (B₀ := B₀ ω) (Br := Br ω) (B'₀ := B'₀ ω) (B'r := B'r ω)
        (Δ₀ := nG₀ ω * e₀ ω) (Δr := nGr ω * er ω)
        (mul_nonneg (by positivity) (TruthMines.Core.LinearAlgebra.hsNormSq_nonneg _))
        (mul_nonneg (by positivity) (TruthMines.Core.LinearAlgebra.hsNormSq_nonneg _))
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (hcomp₀ ω).1 (hcompr ω).1
      linarith
    have hsub1 := hB'₀B'r_int.sub hloss1_int
    have hmono := integral_mono (hsub1.sub hloss2_int) hB₀Br_int hpt
    have hlhs : (∫ ω, ((fun ω => B'₀ ω * B'r ω) - (fun ω => (B'₀ ω * nGr ω) * er ω) -
        (fun ω => (B'r ω * nG₀ ω) * e₀ ω)) ω ∂P) =
        (∫ ω, B'₀ ω * B'r ω ∂P) - (∫ ω, (B'₀ ω * nGr ω) * er ω ∂P) -
          (∫ ω, (B'r ω * nG₀ ω) * e₀ ω ∂P) := by
      have hs1 := integral_sub hsub1 hloss2_int
      have hs2 := integral_sub hB'₀B'r_int hloss1_int
      exact hs1.trans (congrArg (· - ∫ ω, (B'r ω * nG₀ ω) * e₀ ω ∂P) hs2)
    rw [hlhs] at hmono
    linarith
  have hB'₀_mean_eq : (∫ ω, B'₀ ω ∂P) = ((D : ℝ) / 2) * ∑ i : ι, (v₀ i) ^ 2 := by
    rw [mp_integral_comp hZ (g := fun z => gaussianHalfNormSq D (colorGaussianVec D v₀ z))
      (measurable_gaussianHalfNormSq_color D v₀), integral_gaussianHalfNormSq]
  have hB'r_mean_eq : (∫ ω, B'r ω ∂P) = ((D : ℝ) / 2) * ∑ i : ι, (v_r i) ^ 2 := by
    rw [mp_integral_comp hZ (g := fun z => gaussianHalfNormSq D (colorGaussianVec D v_r z))
      (measurable_gaussianHalfNormSq_color D v_r), integral_gaussianHalfNormSq]
  have hnG₀2_int : Integrable (fun ω => (nG₀ ω) ^ 2) P := by
    have hfn : (fun ω => (nG₀ ω) ^ 2) = fun ω => 2 * B'₀ ω := by
      funext ω; dsimp only [nG₀, B'₀, gaussianHalfNormSq]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; ring
    rw [hfn]; exact hB'₀_int.const_mul 2
  have hnGr2_int : Integrable (fun ω => (nGr ω) ^ 2) P := by
    have hfn : (fun ω => (nGr ω) ^ 2) = fun ω => 2 * B'r ω := by
      funext ω; dsimp only [nGr, B'r, gaussianHalfNormSq]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; ring
    rw [hfn]; exact hB'r_int.const_mul 2
  have hDnn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hnG₀2_bd : (∫ ω, (nG₀ ω) ^ 2 ∂P) ≤ ((D : ℝ) + 1) ^ 2 := by
    have hfn : (fun ω => (nG₀ ω) ^ 2) = fun ω => 2 * B'₀ ω := by
      funext ω; dsimp only [nG₀, B'₀, gaussianHalfNormSq]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; ring
    rw [hfn, integral_const_mul, hB'₀_mean_eq]
    have h1 : 2 * (((D : ℝ) / 2) * ∑ i : ι, (v₀ i) ^ 2) ≤ (D : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hv₀ hDnn
      linarith
    have h2 : (D : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
      have hsq : 0 ≤ (D : ℝ) ^ 2 := sq_nonneg (D : ℝ)
      linarith [show ((D : ℝ) + 1) ^ 2 = (D : ℝ) ^ 2 + 2 * (D : ℝ) + 1 by ring]
    linarith
  have hnGr2_bd : (∫ ω, (nGr ω) ^ 2 ∂P) ≤ ((D : ℝ) + 1) ^ 2 := by
    have hfn : (fun ω => (nGr ω) ^ 2) = fun ω => 2 * B'r ω := by
      funext ω; dsimp only [nGr, B'r, gaussianHalfNormSq]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]; ring
    rw [hfn, integral_const_mul, hB'r_mean_eq]
    have h1 : 2 * (((D : ℝ) / 2) * ∑ i : ι, (v_r i) ^ 2) ≤ (D : ℝ) := by
      have hm := mul_le_mul_of_nonneg_left hvr hDnn
      linarith
    have h2 : (D : ℝ) ≤ ((D : ℝ) + 1) ^ 2 := by
      have hsq : 0 ≤ (D : ℝ) ^ 2 := sq_nonneg (D : ℝ)
      linarith [show ((D : ℝ) + 1) ^ 2 = (D : ℝ) ^ 2 + 2 * (D : ℝ) + 1 by ring]
    linarith
  rcases integrable_and_integral_mul_le_of_sq_bounds
      (X := nG₀) (Y := e₀)
      hnG₀_meas he₀_meas (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
      hnG₀2_int he₀2_int (by positivity : (0 : ℝ) < (D : ℝ) + 1)
      hε_nn hnG₀2_bd he₀2_le with ⟨hge₀_int, hge₀_le⟩
  rcases integrable_and_integral_mul_le_of_sq_bounds
      (X := nGr) (Y := er)
      hnGr_meas her_meas (fun _ => Real.sqrt_nonneg _) (fun _ => Real.sqrt_nonneg _)
      hnGr2_int her2_int (by positivity : (0 : ℝ) < (D : ℝ) + 1)
      hε_nn hnGr2_bd her2_le with ⟨hger_int, hger_le⟩
  have hε2_le_Dε : ε ^ 2 ≤ ((D : ℝ) + 1) * ε := by
    calc
      ε ^ 2 = ε * ε := sq ε
      _ ≤ ((D : ℝ) + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε_nn
  have hmean₀_le : (∫ ω, B₀ ω ∂P) ≤ (∫ ω, B'₀ ω ∂P) + (3 / 2 : ℝ) * ((D : ℝ) + 1) * ε := by
    have hadd1 := hB'₀_int.add hge₀_int
    have hpt : ∀ ω, B₀ ω ≤ ((B'₀ + fun ω => nG₀ ω * e₀ ω) + fun ω => (1 / 2 : ℝ) * (e₀ ω) ^ 2) ω :=
      fun ω => (hcomp₀ ω).2
    have hmono := integral_mono hB₀_int (hadd1.add (he₀2_int.const_mul (1 / 2 : ℝ))) hpt
    have hrhs : (∫ ω, ((B'₀ + fun ω => nG₀ ω * e₀ ω) + fun ω => (1 / 2 : ℝ) * (e₀ ω) ^ 2) ω ∂P) =
        (∫ ω, B'₀ ω ∂P) + (∫ ω, nG₀ ω * e₀ ω ∂P) + (1 / 2 : ℝ) * (∫ ω, (e₀ ω) ^ 2 ∂P) := by
      have ha1 := integral_add hadd1 (he₀2_int.const_mul (1 / 2 : ℝ))
      have ha2 := integral_add hB'₀_int hge₀_int
      have hc := integral_const_mul (1 / 2 : ℝ) (fun ω => (e₀ ω) ^ 2) (μ := P)
      refine ha1.trans ?_
      dsimp only [Pi.add_apply]
      rw [ha2, hc]
    rw [hrhs] at hmono
    linarith
  have hmeanr_le : (∫ ω, Br ω ∂P) ≤ (∫ ω, B'r ω ∂P) + (3 / 2 : ℝ) * ((D : ℝ) + 1) * ε := by
    have hadd1 := hB'r_int.add hger_int
    have hpt : ∀ ω, Br ω ≤ ((B'r + fun ω => nGr ω * er ω) + fun ω => (1 / 2 : ℝ) * (er ω) ^ 2) ω :=
      fun ω => (hcompr ω).2
    have hmono := integral_mono hBr_int (hadd1.add (her2_int.const_mul (1 / 2 : ℝ))) hpt
    have hrhs : (∫ ω, ((B'r + fun ω => nGr ω * er ω) + fun ω => (1 / 2 : ℝ) * (er ω) ^ 2) ω ∂P) =
        (∫ ω, B'r ω ∂P) + (∫ ω, nGr ω * er ω ∂P) + (1 / 2 : ℝ) * (∫ ω, (er ω) ^ 2 ∂P) := by
      have ha1 := integral_add hadd1 (her2_int.const_mul (1 / 2 : ℝ))
      have ha2 := integral_add hB'r_int hger_int
      have hc := integral_const_mul (1 / 2 : ℝ) (fun ω => (er ω) ^ 2) (μ := P)
      refine ha1.trans ?_
      dsimp only [Pi.add_apply]
      rw [ha2, hc]
    rw [hrhs] at hmono
    linarith
  have hBr_mean_nn : 0 ≤ ∫ ω, Br ω ∂P :=
    integral_nonneg fun _ => mul_nonneg (by positivity) (TruthMines.Core.LinearAlgebra.hsNormSq_nonneg _)
  have hB'₀_mean_le : (∫ ω, B'₀ ω ∂P) ≤ (D : ℝ) / 2 := by
    rw [hB'₀_mean_eq]
    have hm := mul_le_mul_of_nonneg_left hv₀ (by positivity : (0 : ℝ) ≤ (D : ℝ) / 2)
    linarith
  have hB'r_mean_le : (∫ ω, B'r ω ∂P) ≤ (D : ℝ) / 2 := by
    rw [hB'r_mean_eq]
    have hm := mul_le_mul_of_nonneg_left hvr (by positivity : (0 : ℝ) ≤ (D : ℝ) / 2)
    linarith
  have hB'₀_mean_nn : 0 ≤ ∫ ω, B'₀ ω ∂P := by
    rw [hB'₀_mean_eq]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hmean_prod_le : (∫ ω, B₀ ω ∂P) * (∫ ω, Br ω ∂P) ≤
      (∫ ω, B'₀ ω ∂P) * (∫ ω, B'r ω ∂P) + 4 * ((D : ℝ) + 1) ^ 2 * ε := by
    set δm : ℝ := (3 / 2 : ℝ) * ((D : ℝ) + 1) * ε
    have hδm_nn : 0 ≤ δm := mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hε_nn
    have hmul := mul_le_mul hmean₀_le hmeanr_le hBr_mean_nn (add_nonneg hB'₀_mean_nn hδm_nn)
    have hexp_mul : ((∫ ω, B'₀ ω ∂P) + δm) * ((∫ ω, B'r ω ∂P) + δm) =
        (∫ ω, B'₀ ω ∂P) * (∫ ω, B'r ω ∂P) + δm * ((∫ ω, B'₀ ω ∂P) + (∫ ω, B'r ω ∂P)) +
          δm * δm := by ring
    have hcross : δm * ((∫ ω, B'₀ ω ∂P) + (∫ ω, B'r ω ∂P)) ≤
        (3 / 2 : ℝ) * (((D : ℝ) + 1) ^ 2 * ε) := by
      calc
        δm * ((∫ ω, B'₀ ω ∂P) + (∫ ω, B'r ω ∂P))
            ≤ δm * (D : ℝ) := mul_le_mul_of_nonneg_left (by linarith) hδm_nn
        _ = (3 / 2 : ℝ) * (((D : ℝ) + 1) * (D : ℝ) * ε) := by dsimp [δm]; ring
        _ ≤ (3 / 2 : ℝ) * (((D : ℝ) + 1) ^ 2 * ε) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              refine mul_le_mul_of_nonneg_right ?_ hε_nn
              have : (D : ℝ) ≤ (D : ℝ) + 1 := by linarith
              calc
                ((D : ℝ) + 1) * (D : ℝ) ≤ ((D : ℝ) + 1) * ((D : ℝ) + 1) :=
                  mul_le_mul_of_nonneg_left this (by linarith)
                _ = ((D : ℝ) + 1) ^ 2 := (sq _).symm
    have hsq_δ : δm * δm ≤ (9 / 4 : ℝ) * (((D : ℝ) + 1) ^ 2 * ε) := by
      have hε2 : ε * ε ≤ 1 * ε := mul_le_mul_of_nonneg_right hε_le hε_nn
      calc
        δm * δm = (9 / 4 : ℝ) * ((D : ℝ) + 1) ^ 2 * (ε * ε) := by dsimp [δm]; ring
        _ ≤ (9 / 4 : ℝ) * ((D : ℝ) + 1) ^ 2 * (1 * ε) :=
              mul_le_mul_of_nonneg_left hε2 (by positivity)
        _ = (9 / 4 : ℝ) * (((D : ℝ) + 1) ^ 2 * ε) := by ring
    have hA_nn : 0 ≤ ((D : ℝ) + 1) ^ 2 * ε := mul_nonneg (sq_nonneg _) hε_nn
    linarith
  have hwick_P : (∫ ω, B'₀ ω * B'r ω ∂P) - (∫ ω, B'₀ ω ∂P) * (∫ ω, B'r ω ∂P) =
      ((D : ℝ) / 2) * (∑ i : ι, v₀ i * v_r i) ^ 2 := by
    have hprod_eq : (∫ ω, B'₀ ω * B'r ω ∂P) =
        ∫ z : ι × Fin D → ℝ,
          gaussianHalfNormSq D (colorGaussianVec D v₀ z) *
            gaussianHalfNormSq D (colorGaussianVec D v_r z) ∂(stdNormalPi (ι × Fin D)) :=
      mp_integral_comp hZ
        (g := fun z => gaussianHalfNormSq D (colorGaussianVec D v₀ z) *
          gaussianHalfNormSq D (colorGaussianVec D v_r z))
        ((measurable_gaussianHalfNormSq_color D v₀).mul
          (measurable_gaussianHalfNormSq_color D v_r))
    rw [hprod_eq, hB'₀_mean_eq, hB'r_mean_eq]
    have hcw := cov_gaussianHalfNormSq_eq_wick D v₀ v_r
    rw [integral_gaussianHalfNormSq, integral_gaussianHalfNormSq] at hcw
    exact hcw
  linarith [hprod_ge, hmean_prod_le, hwick_P]

end TruthMines.YangMills4DPlaquetteCorrelationLength
