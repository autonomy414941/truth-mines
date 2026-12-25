/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.RapidInput

/-! # Contragradient-stable rapidly decreasing input and the actual cuspidal Petersson integral -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open scoped InnerProductSpace ComplexConjugate
open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct

open TruthMines.Core.MeasureTheory.DiscreteQuotient TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Core.NumberTheory.Automorphic.Global


theorem GlobalRapidInput.rapid_decay_dual_fundDomain
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (φ : GlobalRapidInput μ) (N : ℕ) :
    IntegrableOn
      (fun g : normOneGL n K =>
        ‖φ.toFun (Gn.tinv g.val)‖ ^ 2 * (quotientGLHeight g.val) ^ N)
      (exactDomain (rationalNormOneGL n K).range) μ := by
  let ι := normOneInverseTranspose n K
  let D := exactDomain (rationalNormOneGL n K).range
  let F : normOneGL n K → ℝ :=
    fun h => ‖φ.toFun h.val‖ ^ 2 * (quotientGLHeight h.val) ^ N
  have hF_meas : Measurable F :=
    (φ.continuous_on_norm_one.norm.measurable.pow_const 2).mul
      ((measurable_quotientGLHeight_normOne (n := n) (K := K)).pow_const N)
  have hF_inv : ∀ (u : (rationalNormOneGL n K).range) (h : normOneGL n K),
      F (u • h) = F h := by
    intro u h
    obtain ⟨γ, hγ⟩ := u.2
    have huh : (u • h).val = rationalGL n K γ * h.val := by
      change ((u : normOneGL n K) * h).val = _
      rw [Subgroup.coe_mul, ← hγ, rationalNormOneGL_apply_coe]
    dsimp only [F]
    rw [huh, φ.automorphic_left, quotientGLHeight_rationalGL_mul]
  have hcomp : (fun g : normOneGL n K =>
      ‖φ.toFun (Gn.tinv g.val)‖ ^ 2 * (quotientGLHeight g.val) ^ N) = F ∘ ι := by
    funext g
    dsimp only [F, Function.comp_apply]
    have hval : (ι g).val = Gn.tinv g.val := rfl
    rw [hval, quotientGLHeight_tinv]
  rw [hcomp]
  have emb := ι.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have mp := (measurePreserving_normOneInverseTranspose μ).restrict_image_emb emb D
  have hF_img : IntegrableOn F (ι '' D) μ :=
    ((isFundamentalDomain_inverseTranspose_exactDomain μ).integrableOn_iff
      (isFundamentalDomain_exactDomain (rationalNormOneGL n K).range μ) hF_inv).mpr (φ.height_moments N)
  exact (mp.integrable_comp hF_meas.aestronglyMeasurable).mpr hF_img

/-- Contragredient `φ̃(g) = φ((g⁻¹)ᵀ)` of a rapid-decay automorphic form. -/
def GlobalRapidInput.contragredient {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (φ : GlobalRapidInput μ) : GlobalRapidInput μ where
  toFun g := φ.toFun (Gn.tinv g)
  continuous_on_norm_one :=
    φ.continuous_on_norm_one.comp (normOneInverseTranspose n K).continuous
  automorphic_left γ g := by
    rw [map_mul, tinv_rationalGL, φ.automorphic_left]
  height_moments N := φ.rapid_decay_dual_fundDomain N

@[simp] theorem GlobalRapidInput.contragredient_toFun
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (φ : GlobalRapidInput μ) (g : AdelicGL n K) :
    φ.contragredient.toFun g = φ.toFun (Gn.tinv g) := rfl

/-- By AM-GM (`x * y ≤ (x^2 + y^2) / 2`), the product `‖φ₁(g)‖ * ‖φ₂(g)‖ * (quotientGLHeight g)^N`
is integrable on `exactDomain (rationalNormOneGL n K).range` for every `N : ℕ`. -/
theorem GlobalRapidInput.integrableOn_pair_norm_height_pow
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (φ₁ φ₂ : GlobalRapidInput μ) (N : ℕ) :
    IntegrableOn
      (fun g : normOneGL n K =>
        ‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (quotientGLHeight g.val) ^ N)
      (exactDomain (rationalNormOneGL n K).range) μ := by
  have hdom : IntegrableOn
      (fun g : normOneGL n K =>
        (1 / 2 : ℝ) * (‖φ₁.toFun g.val‖ ^ 2 * (quotientGLHeight g.val) ^ N +
          ‖φ₂.toFun g.val‖ ^ 2 * (quotientGLHeight g.val) ^ N))
      (exactDomain (rationalNormOneGL n K).range) μ :=
    ((φ₁.height_moments N).add (φ₂.height_moments N)).const_mul (1 / 2 : ℝ)
  have hmeas : Measurable
      (fun g : normOneGL n K =>
        ‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (quotientGLHeight g.val) ^ N) :=
    ((φ₁.continuous_on_norm_one.norm.measurable).mul
      (φ₂.continuous_on_norm_one.norm.measurable)).mul
      ((measurable_quotientGLHeight_normOne (n := n) (K := K)).pow_const N)
  refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun g => ?_)
  have hnn : 0 ≤ ‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (quotientGLHeight g.val) ^ N :=
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (pow_nonneg (quotientGLHeight_pos g.val).le N)
  rw [Real.norm_of_nonneg hnn]
  have hamgm : 2 * (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) ≤
      ‖φ₁.toFun g.val‖ ^ 2 + ‖φ₂.toFun g.val‖ ^ 2 := by
    nlinarith [sq_nonneg (‖φ₁.toFun g.val‖ - ‖φ₂.toFun g.val‖)]
  have hH_nn : 0 ≤ (quotientGLHeight g.val) ^ N := pow_nonneg (quotientGLHeight_pos g.val).le N
  have hmul := mul_le_mul_of_nonneg_right hamgm hH_nn
  linarith

/-- Global `L²` inner product `⟨φ₁, φ₂⟩_{G¹} = ∫_{GL_n(K) \ G¹} φ₁(g) conj(φ₂(g)) dμ(g)`. -/
def normOneInner {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (φ₁ φ₂ : GlobalRapidInput μ) : ℂ :=
  ∫ g in exactDomain (rationalNormOneGL n K).range,
    φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val) ∂μ

/-- On a diagonal compact quotient test the Petersson form is exactly the
nonnegative integral of its squared modulus on the genuine automorphic quotient. -/
theorem normOneInner_ofQuotientTest {K : Type*} [Field K] [NumberField K] {n : ℕ} (hn : 0 < n) (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
    (F : C(normOneAutomorphicQuotient n K, ℂ)) (hK : HasCompactSupport F) :
    normOneInner (GlobalRapidInput.ofQuotientTest hn μ F hK)
      (GlobalRapidInput.ofQuotientTest hn μ F hK) =
      ((∫ q, ‖F q‖ ^ 2 ∂normOneAutomorphicMeasure n μ : ℝ) : ℂ) := by
  rw [← integral_complex_ofReal (μ := normOneAutomorphicMeasure n μ) (f := fun q => ‖F q‖ ^ 2)]
  change _ = ∫ q, ((‖F q‖ ^ 2 : ℝ) : ℂ) ∂(μ.restrict _).map (inverseCoset (rationalNormOneGL n K).range)
  rw [integral_map (f := fun q : normOneAutomorphicQuotient n K => ((‖F q‖^2 : ℝ) : ℂ)) (measurable_inverseCoset _).aemeasurable
    (Complex.continuous_ofReal.comp (F.continuous.norm.pow 2)).aestronglyMeasurable]
  unfold normOneInner
  simp_rw [GlobalRapidInput.ofQuotientTest_apply,Complex.mul_conj,Complex.normSq_eq_norm_sq]

/-- Contragredient invariance of the global `L²` inner product on `GL_n(K) \ G¹`:
`⟨φ̃₁, φ̃₂⟩_{G¹} = ⟨φ₁, φ₂⟩_{G¹}`. -/
theorem normOneInner_contragredient {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (φ₁ φ₂ : GlobalRapidInput μ) :
    normOneInner φ₁.contragredient φ₂.contragredient = normOneInner φ₁ φ₂ := by
  let θ := normOneInverseTranspose n K
  let D₁ := exactDomain (rationalNormOneGL n K).range
  let f : normOneGL n K → ℂ :=
    fun g => φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)
  have hf_inv : ∀ (u : (rationalNormOneGL n K).range) (x : normOneGL n K),
      f (u • x) = f x := by
    intro u x
    obtain ⟨γ, hγ⟩ := u.2
    have hux : (u • x).val = rationalGL n K γ * x.val := by
      change ((u : normOneGL n K) * x).val = rationalGL n K γ * x.val
      rw [Subgroup.coe_mul, ← hγ, rationalNormOneGL_apply_coe]
    dsimp only [f]
    rw [hux, φ₁.automorphic_left, φ₂.automorphic_left]
  unfold normOneInner
  change (∫ g in D₁, f (θ g) ∂μ) = ∫ g in D₁, f g ∂μ
  rw [← (measurePreserving_normOneInverseTranspose μ).setIntegral_image_emb
    θ.toHomeomorph.measurableEmbedding f D₁]
  exact IsFundamentalDomain.setIntegral_eq
    (isFundamentalDomain_inverseTranspose_exactDomain μ)
    (isFundamentalDomain_exactDomain (rationalNormOneGL n K).range μ) hf_inv

/-- On the repository's genuine cuspidal Hilbert space, the Petersson form has
conjugate-*second* convention in the integral and so the two inputs reverse. -/
theorem normOneInner_ofCusp {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (f h : squareIntegrableCusp μ)
    (hf : HasQuotientHeightMoments μ f.val.val) (hh : HasQuotientHeightMoments μ h.val.val) :
    normOneInner (GlobalRapidInput.ofCusp μ f hf) (GlobalRapidInput.ofCusp μ h hh) =
      ⟪cuspToL2 μ h, cuspToL2 μ f⟫_ℂ := integral_exactDomain_cuspPair μ f h

end TruthMines.Core.NumberTheory.Automorphic.Global
