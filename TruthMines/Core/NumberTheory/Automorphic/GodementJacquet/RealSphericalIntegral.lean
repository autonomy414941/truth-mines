/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.RealGaussian
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.IwasawaHaar
public import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.SphericalVector

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TruthMines.Core.MeasureTheory.HaarAverage
import TruthMines.Core.NumberTheory.Automorphic.RealWhittaker.RealGLHaarSymmetry

/-!
# The spherical real Godement--Jacquet Gaussian

This is the spherical real case of Humphries, *Archimedean Newform Theory
for GL_n*, Theorem 4.23 and Proposition 8.20. In the positive-Mellin
chamber, the spherical-vector integral is the product of real gamma
factors. Genuine product integrability justifies the compact-picture
matrix coefficient average and Fubini. The last theorem uses the
actual Schwartz Gaussian on matrices. No nonspherical or global
functional equation is asserted.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Matrix Set Topology
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.LinearAlgebra.GeneralLinear
open scoped ENNReal Matrix

namespace TruthMines.Core.NumberTheory.Automorphic.GodementJacquet

theorem upperCoordinate_preserving (n : ℕ) :
    MeasurePreserving (upperCoordinate n) (upperAddMeasure n)
      ((volume : Measure (Columns n)).restrict (positiveColumns n)) := by
  have h := (upperCoordinate_isOpenEmbedding n).measurableEmbedding
  refine ⟨h.measurable,?_⟩
  unfold upperAddMeasure
  rw [h.map_comap, upperCoordinate_range]

/-- Exact Bochner and integrability change from the positive upper subgroup
to ordinary entry Lebesgue, before imposing any particular Gaussian. -/
theorem realPositiveBorel_raw_integrable_iff {n : ℕ}
    (F : positiveBorel n → ℂ) (U : Columns n → ℂ)
    (hF : (fun b => (upperDensity b).toReal • F b) = U ∘ upperCoordinate n) :
    Integrable F (realPositiveBorelHaar n) ↔
      IntegrableOn U (positiveColumns n) volume := by
  rw [realPositiveBorelHaar, integrable_smul_measure (pow_ne_zero _ (by norm_num)) (by simp),
    upperWeightedMeasure,
    integrable_withDensity_iff_integrable_smul' (upperDensity_measurable n)
      (Filter.Eventually.of_forall fun b => ENNReal.ofReal_lt_top), hF]
  exact (upperCoordinate_preserving n).integrable_comp_emb
    (upperCoordinate_isOpenEmbedding n).measurableEmbedding

theorem realPositiveBorel_raw_integral {n : ℕ}
    (F : positiveBorel n → ℂ) (U : Columns n → ℂ)
    (hF : (fun b => (upperDensity b).toReal • F b) = U ∘ upperCoordinate n) :
    (∫ b, F b ∂realPositiveBorelHaar n) =
      (2 : ℝ)^n • (∫ u in positiveColumns n, U u ∂volume) := by
  rw [realPositiveBorelHaar, integral_smul_measure, upperWeightedMeasure,
    integral_withDensity_eq_integral_toReal_smul (upperDensity_measurable n)
      (Filter.Eventually.of_forall fun b => ENNReal.ofReal_lt_top)]
  change ((2 : ℝ≥0∞)^n).toReal • (∫ b, (fun b => (upperDensity b).toReal • F b) b ∂upperAddMeasure n) = _
  rw [hF, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  exact congrArg (fun z : ℂ => (2 : ℝ)^n • z)
    ((upperCoordinate_preserving n).integral_comp
      (upperCoordinate_isOpenEmbedding n).measurableEmbedding U)

theorem realGLHaar_rightCompact_transport (n : ℕ) (F : Gn n ℝ → ℂ)
    (hF : Measurable F) (hK : ∀ (g : Gn n ℝ) (k : orthInGL n), F (g*k.val) = F g) :
    (Integrable F (realGLHaar n) ↔
      Integrable (fun b : positiveBorel n => F b.val) (realPositiveBorelHaar n)) ∧
      (∫ g, F g ∂realGLHaar n) =
        ∫ b : positiveBorel n, F b.val ∂realPositiveBorelHaar n := by
  let e := realFactorHomeomorph n (actualRealFactors_bijective n)
  let μ := realPositiveBorelHaar n
  let ν := realCompactHaar n
  let : IsProbabilityMeasure ν := realCompactHaar_isProbability n
  let : SecondCountableTopology (Gn n ℝ) :=
    TruthMines.Core.NumberTheory.Automorphic.generalLinearGroup_secondCountable n
  let : IsHaarMeasure μ := realPositiveBorelHaar_isHaar n
  let : LocallyCompactSpace (positiveBorel n) :=
    (upperCoordinate_isOpenEmbedding n).locallyCompactSpace
  let : SecondCountableTopology (positiveBorel n) :=
    (upperCoordinate_isOpenEmbedding n).isEmbedding.secondCountableTopology
  have hp : MeasurePreserving e (μ.prod ν) (realGLHaar n) := ⟨e.continuous.measurable,rfl⟩
  have hEq : F ∘ e = fun p : positiveBorel n × orthInGL n => F p.1.val := by
    funext p
    change F (p.1.val * p.2.val⁻¹) = F p.1.val
    exact hK p.1.val p.2⁻¹
  have hM : Measurable (fun b : positiveBorel n => F b.val) := hF.comp measurable_subtype_coe
  have hMp : Measurable (fun p : positiveBorel n × orthInGL n => F p.1.val) :=
    hM.comp measurable_fst
  have hI : (Integrable F (realGLHaar n) ↔ Integrable (fun b : positiveBorel n => F b.val) μ) := by
    rw [← hp.integrable_comp_emb e.isOpenEmbedding.measurableEmbedding, hEq]
    rw [integrable_prod_iff hMp.aestronglyMeasurable]
    constructor
    · intro h
      have hn : Integrable (fun b : positiveBorel n => ‖F b.val‖) μ := by
        simpa [integral_const, measure_univ] using h.2
      exact (integrable_norm_iff hM.aestronglyMeasurable).1 hn
    · intro h
      refine ⟨Filter.Eventually.of_forall fun b => ?_,?_⟩
      · change Integrable (fun _ : orthInGL n => F b.val) ν
        exact integrable_const _
      · simpa [integral_const, measure_univ] using h.norm
  refine ⟨hI,?_⟩
  by_cases hi : Integrable F (realGLHaar n)
  · rw [← hp.integral_comp e.isOpenEmbedding.measurableEmbedding F]
    change (∫ x, (F ∘ e) x ∂μ.prod ν) = _
    rw [hEq]
    have hj := (hp.integrable_comp_emb e.isOpenEmbedding.measurableEmbedding).2 hi
    rw [hEq] at hj
    rw [integral_prod _ hj]
    simp [integral_const, μ]
  · rw [integral_undef hi, integral_undef (fun h => hi (hI.2 h))]

variable {n : ℕ}
local notation "Ix" => Fin n
local notation "GL" => Gn n ℝ

def localGaussianWeight (s : ℂ) (g : GL) : ℂ :=
  matrixGaussian g.val * ((|g.val.det| : ℝ) : ℂ) ^ (s+((n : ℂ)-1)/2)

theorem localGaussianWeight_continuous (s : ℂ) : Continuous (localGaussianWeight (n := n) s) := by
  have hv : Continuous (fun g : GL => g.val) :=
    (TruthMines.Core.NumberTheory.Automorphic.generalLinearGroup_val_isEmbedding (F := ℝ) n).continuous
  exact ((matrixGaussian_continuous n).comp hv).mul
    (continuous_ofReal_cpow_pos hv.matrix_det.abs (fun g => abs_pos.mpr g.det_ne_zero) _)

theorem localGaussianWeight_leftOrth (s : ℂ) (k : orthInGL n) (g : GL) :
    localGaussianWeight s (k.val*g) = localGaussianWeight s g := by
  have hk := (orthInGL_iff n k.val).1 k.property
  simp only [localGaussianWeight, Units.val_mul, matrixGaussian_mul_left _ _ hk,
    abs_det_mul_left_realOrthogonal _ _ hk]

theorem localGaussianWeight_rightOrth (s : ℂ) (g : GL) (k : orthInGL n) :
    localGaussianWeight s (g*k.val) = localGaussianWeight s g := by
  have hk := (orthInGL_iff n k.val).1 k.property
  simp only [localGaussianWeight, Units.val_mul, matrixGaussian_mul_right _ _ hk,
    abs_det_mul_right_realOrthogonal _ _ hk]

def realVectorZeta (a : Ix → ℂ) (s : ℂ) (g : GL) : ℂ :=
  sphericalVector a g * localGaussianWeight s g

theorem realVectorZeta_continuous (a : Ix → ℂ) (s : ℂ) :
    Continuous (realVectorZeta a s) :=
  (sphericalVector_continuous a).mul (localGaussianWeight_continuous s)

theorem realVectorZeta_rightOrth (a : Ix → ℂ) (s : ℂ) (g : GL) (k : orthInGL n) :
    realVectorZeta a s (g*k.val) = realVectorZeta a s g := by
  simp only [realVectorZeta,
    sphericalVector_right_orthogonal a g k.val ((orthInGL_iff n k.val).1 k.property),
    localGaussianWeight_rightOrth]

private theorem finite_real_prod_cpow {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) (z : ℂ) :
    (((∏ i, f i) : ℝ) : ℂ)^z = ∏ i, (f i : ℂ)^z := by
  classical
  have h (s : Finset ι) : (((∏ i ∈ s, f i) : ℝ) : ℂ)^z =
      ∏ i ∈ s, (f i : ℂ)^z := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi hs =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Complex.ofReal_mul]
      rw [Complex.mul_cpow_ofReal_nonneg (hf i) (Finset.prod_nonneg fun j _ => hf j), hs]
  exact h Finset.univ

theorem columnZeta_eq_of_pos (m : ℕ) (z : ℂ) (U : Fin (m+1) → ℝ)
    (h : 0 < U (Fin.last m)) :
    columnZeta m z U = ((U (Fin.last m) : ℂ)^(z-1)) *
      ∏ i : Fin (m+1), realGaussian (U i) := by
  simp only [columnZeta, Fin.prod_univ_castSucc, columnFactor,
    Fin.lastCases_castSucc, Fin.lastCases_last, realTateGaussian]
  rw [Set.indicator_of_mem (show U (Fin.last m) ∈ Set.Ioi (0 : ℝ) from h)]
  ring

theorem upperCoordinateZeta_support {n : ℕ} (z : Fin n → ℂ) :
    Function.support (upperCoordinateZeta z) ⊆ positiveColumns n := by
  intro U hU
  by_contra hn
  change ¬ ∀ j : Fin n, 0 < U j (Fin.last j.val) at hn
  push Not at hn
  obtain ⟨j,hj⟩ := hn
  have hzj : columnZeta j.val (z j) (U j) = 0 := by
    have hj' : U j (Fin.last j.val) ∉ Ioi (0 : ℝ) := not_lt.mpr hj
    simp [columnZeta, Fin.prod_univ_castSucc, columnFactor, realTateGaussian, hj']
  exact hU (Finset.prod_eq_zero (Finset.mem_univ j) hzj)

theorem realVectorZeta_raw_eq {n : ℕ} (a : Fin n → ℂ) (s : ℂ)
    (b : positiveBorel n) :
    (upperDensity b).toReal • realVectorZeta a s b.val =
      upperCoordinateZeta (fun j => s + a j) (upperCoordinate n b) := by
  let U := upperEntries b
  let r : Fin n → ℝ := fun j => U.val j (Fin.last j.val)
  have hr (j : Fin n) : 0 < r j := U.property j
  have hdiag (j : Fin n) : b.val.val j j = r j := rfl
  have hb := (mem_positiveBorel_iff n b.val).1 b.property
  have hSph : sphericalVector a b.val =
      ∏ j : Fin n, (r j : ℂ)^(a j + rootShift j) := by
    have H := sphericalVector_left_upper a b.val 1 hb.1
    simp_rw [mul_one, sphericalVector_one, mul_one, hdiag, abs_of_pos (hr _)] at H
    exact H
  have hDet : |b.val.val.det| = ∏ j, r j := abs_det_upper b
  have hJac : columnJacobian b.val = ∏ j : Fin n, r j ^ (n-j.val) := by
    simp only [columnJacobian_eq_diagPowers, hdiag]
  have hPos : 0 < columnJacobian b.val := columnJacobian_pos b
  have hDens : ((upperDensity b).toReal : ℂ) =
      ∏ j : Fin n, (r j : ℂ)^(-((n-j.val : ℕ) : ℂ)) := by
    unfold upperDensity
    rw [ENNReal.toReal_ofReal (inv_pos.mpr hPos).le, hJac, Complex.ofReal_inv, Complex.ofReal_prod,
      ← Finset.prod_inv_distrib]
    simp_rw [Complex.ofReal_pow, Complex.cpow_neg, Complex.cpow_natCast]
  have hPhi :
      matrixGaussian b.val.val = ∏ j : Fin n, ∏ i : Fin (j.val+1), realGaussian (U.val j i) :=
    matrixGaussian_upper b
  have hTest : (((|b.val.val.det| : ℝ) : ℂ)^(s+((n:ℂ)-1)/2)) =
      ∏ j : Fin n, (r j : ℂ)^(s+((n:ℂ)-1)/2) := by
    rw [hDet, finite_real_prod_cpow r (fun j => (hr j).le)]
  have hRaw : upperCoordinateZeta (fun j => s+a j) (upperCoordinate n b) =
      (∏ j : Fin n, (r j : ℂ)^(s+a j-1)) *
        ∏ j : Fin n, ∏ i : Fin (j.val+1), realGaussian (U.val j i) := by
    change (∏ j : Fin n, columnZeta j.val (s+a j) (U.val j)) = _
    simp_rw [columnZeta_eq_of_pos _ _ _ (U.property _), Finset.prod_mul_distrib]
    rfl
  rw [Complex.real_smul, hDens, realVectorZeta, hSph, localGaussianWeight, hPhi, hTest, hRaw]
  let d : Fin n → ℂ := fun j => (r j : ℂ)^(-((n-j.val : ℕ) : ℂ))
  let t : Fin n → ℂ := fun j => (r j : ℂ)^(s+((n : ℂ)-1)/2)
  let v : Fin n → ℂ := fun j => (r j : ℂ)^(a j + rootShift j)
  let Φ : ℂ := ∏ j : Fin n, ∏ i : Fin (j.val+1), realGaussian (U.val j i)
  change (∏ j, d j) * ((∏ j, v j) * (Φ * ∏ j, t j)) =
    (∏ j : Fin n, (r j : ℂ)^(s+a j-1)) * Φ
  calc
    _ = (∏ j, d j * v j * t j) * Φ := by simp only [Finset.prod_mul_distrib]; ring
    _ = _ := by
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      have hn : (r j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr j).ne'
      dsimp only [d, v, t]
      rw [← Complex.cpow_add _ _ hn, ← Complex.cpow_add _ _ hn]
      congr 1
      rw [Nat.cast_sub (by omega : j.val ≤ n)]
      unfold rootShift
      ring

/-- The absolute and exact spherical-vector zeta evaluation in the actual
real GL group, at the positive-Mellin chamber. -/
theorem realVectorZeta_integrable_and_integral {n : ℕ} (a : Fin n → ℂ) (s : ℂ)
    (hs : ∀ j, 0 < (s + a j).re) :
    Integrable (realVectorZeta a s) (realGLHaar n) ∧
      (∫ g, realVectorZeta a s g ∂realGLHaar n) =
        ∏ j : Fin n, Complex.Gammaℝ (s + a j) := by
  let F := realVectorZeta a s
  let U := upperCoordinateZeta (fun j => s + a j)
  have hRaw : (fun b : positiveBorel n => (upperDensity b).toReal • F b.val) =
      U ∘ upperCoordinate n := funext (realVectorZeta_raw_eq a s)
  have hr := realGLHaar_rightCompact_transport n F
    (realVectorZeta_continuous a s).measurable (realVectorZeta_rightOrth a s)
  have hU : Integrable U volume := upperCoordinateZeta_integrable hs
  have hCut : (positiveColumns n).indicator U = U := by
    funext u
    by_cases hu : u ∈ positiveColumns n
    · rw [Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem hu]
      by_contra hzero
      exact hu (upperCoordinateZeta_support _ (show u ∈ Function.support U from
        fun h => hzero h.symm))
  refine ⟨hr.1.2 ((realPositiveBorel_raw_integrable_iff _ U hRaw).2 hU.integrableOn),?_⟩
  change (∫ g, F g ∂realGLHaar n) = _
  rw [hr.2, realPositiveBorel_raw_integral _ U hRaw,
    ← integral_indicator (isOpen_positiveColumns n).measurableSet, hCut]
  rw [← ENNReal.toReal_ofNat (n := 2), ← ENNReal.toReal_pow, ← integral_smul_measure]
  exact upperCoordinateZeta_integral_normalized hs

/-- The same Schwartz zeta operator acts on the normalized inducing
section by the gamma product, at every actual real invertible matrix. -/
theorem realSphericalZeta_eigen {n : ℕ} (a : Fin n → ℂ) (s : ℂ)
    (hs : ∀ j, 0 < (s + a j).re) (h : Gn n ℝ) :
    let F := fun g => sphericalVector a (h * g) * localGaussianWeight s g
    Integrable F (realGLHaar n) ∧
      (∫ g, F g ∂realGLHaar n) = sphericalVector a h * ∏ j : Fin n, Complex.Gammaℝ (s + a j) := by
  let μ := realGLHaar n
  let : IsHaarMeasure μ := realGLHaar_isHaar n
  let : SecondCountableTopology (Gn n ℝ) :=
    TruthMines.Core.NumberTheory.Automorphic.generalLinearGroup_secondCountable n
  let e := realFactorHomeomorph n (actualRealFactors_bijective n)
  let p := e.symm h
  let b := p.1
  let k := p.2⁻¹
  have hh : h = b.val * k.val := (e.apply_symm_apply h).symm
  have hb := ((mem_positiveBorel_iff n b.val).1 b.property).1
  have hk := (orthInGL_iff n k.val).1 k.property
  have h1 : sphericalVector a k.val = 1 := by
    simpa using sphericalVector_right_orthogonal a 1 k.val hk
  have heq :
      (fun g => sphericalVector a (h*g) * localGaussianWeight s g) =
        fun g => sphericalVector a h * realVectorZeta a s (k.val*g) := by
    funext g
    rw [hh, mul_assoc, sphericalVector_left_upper _ b.val (k.val*g) hb,
      sphericalVector_left_upper _ b.val k.val hb, h1, mul_one]
    rw [realVectorZeta, localGaussianWeight_leftOrth]
    ring
  dsimp only
  rw [heq]
  have hF := realVectorZeta_integrable_and_integral a s hs
  have hg := measurePreserving_mul_left μ k.val
  refine ⟨(hg.integrable_comp_of_integrable hF.1).const_mul _,?_⟩
  rw [integral_const_mul]
  have hEq : (∫ g, realVectorZeta a s (k.val*g) ∂μ) = ∫ g, realVectorZeta a s g ∂μ :=
    hg.integral_comp (MeasurableEquiv.mulLeft k.val).measurableEmbedding _
  rw [hEq, hF.2]


/-- The spherical matrix coefficient is the compact-picture pairing
of the normalized right-spherical section and its dual fixed vector. -/
def realSphericalCoefficient {n : ℕ} (a : Fin n → ℂ) (g : Gn n ℝ) : ℂ :=
  ∫ k : orthInGL n, sphericalVector a (k.val * g) ∂realCompactHaar n

@[simp] theorem realSphericalCoefficient_one {n : ℕ} (a : Fin n → ℂ) :
    realSphericalCoefficient a (1 : Gn n ℝ) = 1 := by
  let : IsProbabilityMeasure (realCompactHaar n) := realCompactHaar_isProbability n
  have h (k : orthInGL n) : sphericalVector a k.val = 1 := by
    simpa using sphericalVector_right_orthogonal a 1 k.val ((orthInGL_iff n k.val).1 k.property)
  simp only [realSphericalCoefficient, mul_one, h, integral_const, probReal_univ, one_smul]

theorem realSphericalCoefficient_rightOrth {n : ℕ} (a : Fin n → ℂ) (g : Gn n ℝ) (k : orthInGL n) :
    realSphericalCoefficient a (g * k.val) = realSphericalCoefficient a g := by
  simp only [realSphericalCoefficient, ← mul_assoc,
    sphericalVector_right_orthogonal _ _ _ ((orthInGL_iff n k.val).1 k.property)]

def realSphericalZetaIntegrand {n : ℕ} (a : Fin n → ℂ) (s : ℂ) (g : Gn n ℝ) : ℂ :=
  realSphericalCoefficient a g * localGaussianWeight s g

theorem realSphericalZeta_group_integral {n : ℕ} (a : Fin n → ℂ) (s : ℂ)
    (hs : ∀ j, 0 < (s + a j).re) :
    Integrable (realSphericalZetaIntegrand a s) (realGLHaar n) ∧
      (∫ g, realSphericalZetaIntegrand a s g ∂realGLHaar n) =
        ∏ j : Fin n, Complex.Gammaℝ (s + a j) := by
  let μ := realGLHaar n
  let ν := realCompactHaar n
  let F := realVectorZeta a s
  let : IsHaarMeasure μ := realGLHaar_isHaar n
  let : IsProbabilityMeasure ν := realCompactHaar_isProbability n
  let : LocallyCompactSpace (Matrix (Fin n) (Fin n) ℝ) :=
    inferInstanceAs (LocallyCompactSpace (Fin n → Fin n → ℝ))
  let : LocallyCompactSpace (Gn n ℝ) := (realGL_chart n).locallyCompactSpace
  let : SecondCountableTopology (Gn n ℝ) :=
    TruthMines.Core.NumberTheory.Automorphic.generalLinearGroup_secondCountable n
  have hF := realVectorZeta_integrable_and_integral a s hs
  have h := TruthMines.Core.HaarAverage.integral_leftSubgroupAverage (orthInGL n) ν μ F
    (realVectorZeta_continuous a s).measurable hF.1
  have havg : (fun g => ∫ k : orthInGL n, F (k.val * g) ∂ν) =
      realSphericalZetaIntegrand a s := by
    funext g
    change (∫ k, sphericalVector a (k.val*g) * localGaussianWeight s (k.val*g) ∂ν) = _
    simp only [localGaussianWeight_leftOrth, integral_mul_const, realSphericalZetaIntegrand,
      realSphericalCoefficient, ν]
  rw [havg] at h
  exact ⟨h.1,h.2.trans hF.2⟩

/-- The real spherical Godement--Jacquet theorem with the actual Schwartz
Gaussian, the classical determinant exponent, and the normalized compact
matrix coefficient; absolute convergence is part of the statement. -/
theorem realSphericalGodementJacquet {n : ℕ} (a : Fin n → ℂ) (s : ℂ)
    (hs : ∀ j, 0 < (s + a j).re) :
    let F := fun g : Gn n ℝ => realSphericalCoefficient a g *
      (realMatrixSchwartzGaussian n g.val * ((|g.val.det| : ℝ) : ℂ) ^ (s + ((n : ℂ)-1)/2))
    Integrable F (realGLHaar n) ∧
      (∫ g, F g ∂realGLHaar n) = ∏ j : Fin n, Complex.Gammaℝ (s + a j) := by
  dsimp only
  simp_rw [realMatrixSchwartzGaussian_apply]
  exact realSphericalZeta_group_integral a s hs

end TruthMines.Core.NumberTheory.Automorphic.GodementJacquet
