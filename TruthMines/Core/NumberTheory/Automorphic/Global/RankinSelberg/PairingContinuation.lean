/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.RapidPairing
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.SpectralMeasurability
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.UniformThetaMajorant

/-! # Meromorphic continuation and inverse-character functional equation of the Petersson integral -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct

open TruthMines.Core.MeasureTheory.DiscreteQuotient TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Core.NumberTheory.Automorphic.Global


/-- Entire numerator of the global rank-`n` Rankin–Selberg pairing on `GL_n(K) \ G¹`:
`∫_{exactDomain (rationalNormOneGL n K).range} φ₁(g) conj(φ₂(g)) mirabolicCompletedNum Φ ω g a s dμ(g)`. -/
def globalRankinSelbergNum {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ)
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (ω : CFT.Hecke K) (φ₁ φ₂ : GlobalRapidInput μ) (a : Idele K) (s : ℂ) : ℂ :=
  ∫ g in exactDomain (rationalNormOneGL n K).range,
    (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
      mirabolicCompletedNum Φ ω g.val a s
    ∂μ

theorem integrableOn_globalRankinSelbergNum_integrand
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (ω : CFT.Hecke K) (φ₁ φ₂ : GlobalRapidInput μ) (a : Idele K) (s : ℂ) :
    IntegrableOn
      (fun g : normOneGL n K =>
        (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
          mirabolicCompletedNum Φ ω g.val a s)
      (exactDomain (rationalNormOneGL n K).range) μ := by
  obtain ⟨C, N, hC_nn, hbd⟩ := mirabolicCompletedNum_and_deriv_uniform_ball_bound hΦ a s zero_lt_one
  have hdom : IntegrableOn
      (fun g : normOneGL n K =>
        C * (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (quotientGLHeight g.val) ^ N))
      (exactDomain (rationalNormOneGL n K).range) μ :=
    (φ₁.integrableOn_pair_norm_height_pow φ₂ N).const_mul C
  have hpair_cont : Continuous
      (fun g : normOneGL n K => φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) :=
    φ₁.continuous_on_norm_one.mul (Complex.continuous_conj.comp φ₂.continuous_on_norm_one)
  have hmeas : Measurable
      (fun g : normOneGL n K =>
        (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
          mirabolicCompletedNum Φ ω g.val a s) :=
    hpair_cont.measurable.mul ((measurable_mirabolicCompletedNum_adelicGL hΦ ω a s).comp measurable_subtype_coe)
  refine hdom.mono' hmeas.aestronglyMeasurable (.of_forall fun g => ?_)
  rw [norm_mul, norm_mul, RCLike.norm_conj]
  have hs_mem : s ∈ Metric.ball s 1 := Metric.mem_ball_self zero_lt_one
  have hnum_le : ‖mirabolicCompletedNum Φ ω g.val a s‖ ≤ C * (quotientGLHeight g.val) ^ N := by
    refine le_const_mul_quotientGLHeight_pow_of_rationalGL_le hC_nn g.val fun γ => ?_
    have hinv := congrFun (mirabolicCompletedNum_rationalGL_left Φ ω γ g.val a) s
    have hdet1 : determinantModulus n K (rationalGL n K γ * g.val) = 1 :=
      (rationalNormOneGL n K γ * g).property
    rw [← hinv]
    exact (hbd ω (rationalGL n K γ * g.val) hdet1 s hs_mem).1
  calc (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) * ‖mirabolicCompletedNum Φ ω g.val a s‖
      ≤ (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) * (C * (quotientGLHeight g.val) ^ N) :=
        mul_le_mul_of_nonneg_left hnum_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = C * (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (quotientGLHeight g.val) ^ N) := by ring

/-- `globalRankinSelbergNum Φ ω φ₁ φ₂ a` is differentiable everywhere on `ℂ` with complex derivative
computed under the `GL_n(K) \ G¹` integral. -/
theorem hasDerivAt_globalRankinSelbergNum
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (ω : CFT.Hecke K) (φ₁ φ₂ : GlobalRapidInput μ) (a : Idele K) (s₀ : ℂ) :
    HasDerivAt (globalRankinSelbergNum Φ ω φ₁ φ₂ a)
      (∫ g in exactDomain (rationalNormOneGL n K).range,
        (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
          deriv (mirabolicCompletedNum Φ ω g.val a) s₀
        ∂μ) s₀ := by
  let μ_D := μ.restrict (exactDomain (rationalNormOneGL n K).range)
  obtain ⟨C, N, hC_nn, hbd⟩ := mirabolicCompletedNum_and_deriv_uniform_ball_bound hΦ a s₀ zero_lt_one
  let F : ℂ → normOneGL n K → ℂ := fun s g =>
    (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
      mirabolicCompletedNum Φ ω g.val a s
  let F' : ℂ → normOneGL n K → ℂ := fun s g =>
    (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
      deriv (mirabolicCompletedNum Φ ω g.val a) s
  let bound : normOneGL n K → ℝ := fun g =>
    C * (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (quotientGLHeight g.val) ^ N)
  have hpair_cont : Continuous
      (fun g : normOneGL n K => φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) :=
    φ₁.continuous_on_norm_one.mul (Complex.continuous_conj.comp φ₂.continuous_on_norm_one)
  have hF_meas : ∀ᶠ s : ℂ in 𝓝 s₀, AEStronglyMeasurable (F s) μ_D :=
    .of_forall fun s =>
      (hpair_cont.measurable.mul
        ((measurable_mirabolicCompletedNum_adelicGL hΦ ω a s).comp measurable_subtype_coe)).aestronglyMeasurable
  have hF0_int : Integrable (F s₀) μ_D :=
    integrableOn_globalRankinSelbergNum_integrand hΦ ω φ₁ φ₂ a s₀
  have hF'0_meas : AEStronglyMeasurable (F' s₀) μ_D :=
    (hpair_cont.measurable.mul
      ((measurable_deriv_mirabolicCompletedNum_adelicGL hΦ ω a s₀).comp measurable_subtype_coe)).aestronglyMeasurable
  have hbound_int : Integrable bound μ_D :=
    (φ₁.integrableOn_pair_norm_height_pow φ₂ N).const_mul C
  have hderiv_le : ∀ᵐ g ∂μ_D, ∀ s ∈ Metric.ball s₀ 1, ‖F' s g‖ ≤ bound g := by
    refine .of_forall fun g s hs => ?_
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    have hd_le : ‖deriv (mirabolicCompletedNum Φ ω g.val a) s‖ ≤ C * (quotientGLHeight g.val) ^ N := by
      refine le_const_mul_quotientGLHeight_pow_of_rationalGL_le hC_nn g.val fun γ => ?_
      have hinv := mirabolicCompletedNum_rationalGL_left Φ ω γ g.val a
      have hdet1 : determinantModulus n K (rationalGL n K γ * g.val) = 1 :=
        (rationalNormOneGL n K γ * g).property
      rw [← hinv]
      exact (hbd ω (rationalGL n K γ * g.val) hdet1 s hs).2
    calc (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) *
            ‖deriv (mirabolicCompletedNum Φ ω g.val a) s‖
        ≤ (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖) * (C * (quotientGLHeight g.val) ^ N) :=
          mul_le_mul_of_nonneg_left hd_le
            (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = C * (‖φ₁.toFun g.val‖ * ‖φ₂.toFun g.val‖ * (quotientGLHeight g.val) ^ N) := by ring
  have hhasDeriv : ∀ᵐ g ∂μ_D, ∀ s ∈ Metric.ball s₀ 1,
      HasDerivAt (fun z => F z g) (F' s g) s := by
    refine .of_forall fun g s _ => ?_
    exact ((analyticAt_mirabolicCompletedNum hΦ ω g.val a s).differentiableAt.hasDerivAt).const_mul
      (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val))
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ zero_lt_one) hF_meas hF0_int hF'0_meas
    hderiv_le hbound_int hhasDeriv).2

/-- `globalRankinSelbergNum Φ ω φ₁ φ₂ a` is an entire function of `s ∈ ℂ`. -/
theorem analyticAt_globalRankinSelbergNum
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (ω : CFT.Hecke K) (φ₁ φ₂ : GlobalRapidInput μ) (a : Idele K) (s : ℂ) :
    AnalyticAt ℂ (globalRankinSelbergNum Φ ω φ₁ φ₂ a) s := by
  have hdiff : Differentiable ℂ (globalRankinSelbergNum Φ ω φ₁ φ₂ a) :=
    fun z => (hasDerivAt_globalRankinSelbergNum hΦ ω φ₁ φ₂ a z).differentiableAt
  exact Differentiable.analyticAt hdiff s

/-- Exact phase-free global functional equation of the entire numerator `globalRankinSelbergNum`:
`globalRankinSelbergNum Φ ω φ₁ φ₂ a s =
 globalRankinSelbergNum (vecFourier (Fin n) K Φ) ω⁻¹ φ̃₁ φ̃₂ a⁻¹ (1 - s)` for all `s ∈ ℂ`. -/
theorem globalRankinSelbergNum_functional_equation
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (ω : CFT.Hecke K) (φ₁ φ₂ : GlobalRapidInput μ) (a : Idele K) (s : ℂ) :
    globalRankinSelbergNum Φ ω φ₁ φ₂ a s =
      globalRankinSelbergNum (vecFourier (Fin n) K Φ) ω⁻¹
        φ₁.contragredient φ₂.contragredient a⁻¹ (1 - s) := by
  let θ := normOneInverseTranspose n K
  let D₁ := exactDomain (rationalNormOneGL n K).range
  let H : normOneGL n K → ℂ := fun x =>
    (φ₁.contragredient.toFun x.val * starRingEnd ℂ (φ₂.contragredient.toFun x.val)) *
      mirabolicCompletedNum (vecFourier (Fin n) K Φ) ω⁻¹ x.val a⁻¹ (1 - s)
  have hpt : ∀ g : normOneGL n K,
      (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
        mirabolicCompletedNum Φ ω g.val a s = H (θ g) := by
    intro g
    dsimp only [H, θ]
    rw [GlobalRapidInput.contragredient_toFun,
      GlobalRapidInput.contragredient_toFun,
      normOneInverseTranspose_val, Gn.tinv_tinv,
      mirabolicCompletedNum_functional_equation hΦ ω g.val a s]
  have hH_inv : ∀ (u : (rationalNormOneGL n K).range) (x : normOneGL n K),
      H (u • x) = H x := by
    intro u x
    obtain ⟨γ, hγ⟩ := u.2
    have hux : (u • x).val = rationalGL n K γ * x.val := by
      change ((u : normOneGL n K) * x).val = rationalGL n K γ * x.val
      rw [Subgroup.coe_mul, ← hγ, rationalNormOneGL_apply_coe]
    dsimp only [H]
    rw [hux, φ₁.contragredient.automorphic_left, φ₂.contragredient.automorphic_left,
      mirabolicCompletedNum_rationalGL_left]
  unfold globalRankinSelbergNum
  simp_rw [hpt]
  change (∫ g in D₁, H (θ g) ∂μ) = ∫ g in D₁, H g ∂μ
  rw [← (measurePreserving_normOneInverseTranspose μ).setIntegral_image_emb
    θ.toHomeomorph.measurableEmbedding H D₁]
  exact IsFundamentalDomain.setIntegral_eq
    (isFundamentalDomain_inverseTranspose_exactDomain μ)
    (isFundamentalDomain_exactDomain (rationalNormOneGL n K).range μ) hH_inv

/-- Auxiliary raw quotient `globalRankinSelbergNum / mirabolicDenom` for an auxiliary idele `a`. -/
def globalRankinSelbergRaw {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ)
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (ω : CFT.Hecke K) (φ₁ φ₂ : GlobalRapidInput μ) (a : Idele K) (s : ℂ) : ℂ :=
  globalRankinSelbergNum Φ ω φ₁ φ₂ a s / mirabolicDenom n ω a s

private lemma meromorphicOn_globalRankinSelbergRaw
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (ω : CFT.Hecke K) (φ₁ φ₂ : GlobalRapidInput μ) (a : Idele K) :
    MeromorphicOn (globalRankinSelbergRaw Φ ω φ₁ φ₂ a) Set.univ := by
  have hnum : MeromorphicNFOn (globalRankinSelbergNum Φ ω φ₁ φ₂ a) Set.univ :=
    fun s _ => (analyticAt_globalRankinSelbergNum hΦ ω φ₁ φ₂ a s).meromorphicNFAt
  have hden : MeromorphicNFOn (mirabolicDenom n ω a) Set.univ :=
    fun s _ => (analyticAt_mirabolicDenom n ω a s).meromorphicNFAt
  exact hnum.meromorphicOn.div hden.meromorphicOn

/-- Normal-form meromorphic continuation of the global rank-`n` Rankin–Selberg pairing
`Ψ(Φ, φ₁, φ₂, s)` across all of `ℂ`. -/
def globalRankinSelberg {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ)
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (ω : CFT.Hecke K) (φ₁ φ₂ : GlobalRapidInput μ) : ℂ → ℂ :=
  toMeromorphicNFOn (globalRankinSelbergRaw Φ ω φ₁ φ₂ (mirabolicBaseIdele K)) Set.univ

theorem globalRankinSelberg_meromorphicNFOn
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ)
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (ω : CFT.Hecke K) (φ₁ φ₂ : GlobalRapidInput μ) :
    MeromorphicNFOn (globalRankinSelberg Φ ω φ₁ φ₂) Set.univ :=
  meromorphicNFOn_toMeromorphicNFOn _ Set.univ

/-- On `{s | 1 < s.re}`, `globalRankinSelbergRaw Φ ω φ₁ φ₂ a s` (`|a|_{𝔸_K} ≠ 1`) coincides with
the integral of `φ₁(g) conj(φ₂(g)) mirabolicEisenstein Φ ω g s` over `exactDomain (rationalNormOneGL n K).range`. -/
theorem globalRankinSelbergRaw_eq_integral_of_one_lt_re
    {n : ℕ} {K : Type*} [Field K] [NumberField K] (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (ω : CFT.Hecke K) (φ₁ φ₂ : GlobalRapidInput μ)
    {a : Idele K} (ha : Idele.moduleCharacter a ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    globalRankinSelbergRaw Φ ω φ₁ φ₂ a s =
      ∫ g in exactDomain (rationalNormOneGL n K).range,
        (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
          mirabolicEisenstein Φ ω g.val s
        ∂μ := by
  unfold globalRankinSelbergRaw globalRankinSelbergNum
  rw [← integral_div]
  refine integral_congr_ae (.of_forall fun g => ?_)
  dsimp only
  rw [mul_div_assoc]
  congr 1
  change mirabolicRaw Φ ω g.val a s = mirabolicEisenstein Φ ω g.val s
  rw [mirabolicRaw_eq_zeta hn hΦ ω g.val ha hs,
    mirabolicEisenstein_eq_on_re_gt_one hn hΦ ω g.val hs]

/-- For every auxiliary idele `a` with `|a|_{𝔸_K} ≠ 1` and every `s ∈ ℂ`,
`globalRankinSelberg Φ ω φ₁ φ₂` agrees with `globalRankinSelbergRaw Φ ω φ₁ φ₂ a` on a punctured
neighborhood of `s`. -/
theorem globalRankinSelberg_eventuallyEq_raw
    {n : ℕ} {K : Type*} [Field K] [NumberField K] (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (ω : CFT.Hecke K) (φ₁ φ₂ : GlobalRapidInput μ)
    {a : Idele K} (ha : Idele.moduleCharacter a ≠ 1) (s : ℂ) :
    globalRankinSelberg Φ ω φ₁ φ₂ =ᶠ[𝓝[≠] s] globalRankinSelbergRaw Φ ω φ₁ φ₂ a := by
  let a₀ := mirabolicBaseIdele K
  have ha₀_ne : Idele.moduleCharacter a₀ ≠ 1 :=
    (one_lt_mirabolicBaseIdele_moduleCharacter K).ne'
  have hM_raw0 := meromorphicOn_globalRankinSelbergRaw hΦ ω φ₁ φ₂ a₀
  have hM_rawa := meromorphicOn_globalRankinSelbergRaw hΦ ω φ₁ φ₂ a
  have hM_rs := (globalRankinSelberg_meromorphicNFOn Φ ω φ₁ φ₂).meromorphicOn
  have hev_nf2 : globalRankinSelberg Φ ω φ₁ φ₂ =ᶠ[𝓝[≠] (2 : ℂ)]
      globalRankinSelbergRaw Φ ω φ₁ φ₂ a₀ := by
    have hcod := (toMeromorphicNFOn_eqOn_codiscrete hM_raw0).symm
    have hle : 𝓝[≠] (2 : ℂ) ≤ Filter.codiscreteWithin Set.univ := by
      rw [Filter.codiscreteWithin]
      have hset : (Set.univ \ {(2 : ℂ)} : Set ℂ) = {(2 : ℂ)}ᶜ := by ext y; simp
      rw [← hset]
      exact le_biSup (fun x : ℂ => 𝓝[Set.univ \ {x}] x) (Set.mem_univ (2 : ℂ))
    exact hcod.filter_mono hle
  have hev_a2 : globalRankinSelbergRaw Φ ω φ₁ φ₂ a₀ =ᶠ[𝓝[≠] (2 : ℂ)]
      globalRankinSelbergRaw Φ ω φ₁ φ₂ a := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
    refine eventually_nhdsWithin_of_eventually_nhds
      (Filter.Eventually.mono (hopen.mem_nhds hmem) fun z hz => ?_)
    rw [globalRankinSelbergRaw_eq_integral_of_one_lt_re hn hΦ ω φ₁ φ₂ ha₀_ne hz,
      globalRankinSelbergRaw_eq_integral_of_one_lt_re hn hΦ ω φ₁ φ₂ ha hz]
  exact Thesis.mero_eq_on isPreconnected_univ hM_rs hM_rawa
    (Set.mem_univ (2 : ℂ)) (hev_nf2.trans hev_a2) (Set.mem_univ s)

/-- Analyticity of `globalRankinSelberg Φ ω φ₁ φ₂` on all of `ℂ \ {0, 1}` (including along the
entire critical line `Re(s) = 1/2`). -/
theorem analyticAt_globalRankinSelberg
    {n : ℕ} {K : Type*} [Field K] [NumberField K] (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (ω : CFT.Hecke K) (φ₁ φ₂ : GlobalRapidInput μ)
    {s : ℂ} (hs : ω = 1 → s ≠ 0 ∧ s ≠ 1) :
    AnalyticAt ℂ (globalRankinSelberg Φ ω φ₁ φ₂) s := by
  obtain ⟨a, ha_ne, hden_ne⟩ :=
    exists_mirabolicDenom_ne hn ω s hs
  have han_raw : AnalyticAt ℂ (globalRankinSelbergRaw Φ ω φ₁ φ₂ a) s :=
    (analyticAt_globalRankinSelbergNum hΦ ω φ₁ φ₂ a s).div
      (analyticAt_mirabolicDenom n ω a s) hden_ne
  exact Thesis.mero_analytic
    (globalRankinSelberg_meromorphicNFOn Φ ω φ₁ φ₂ (Set.mem_univ s))
    han_raw (globalRankinSelberg_eventuallyEq_raw hn hΦ ω φ₁ φ₂ ha_ne s)

/-- At every `s ∈ ℂ` where `mirabolicDenom n ω a s ≠ 0` (`|a|_{𝔸_K} ≠ 1`, `s ∉ {0, 1}`),
`globalRankinSelberg Φ ω φ₁ φ₂ s = globalRankinSelbergRaw Φ ω φ₁ φ₂ a s`. -/
theorem globalRankinSelberg_eq_raw_of_denom_ne
    {n : ℕ} {K : Type*} [Field K] [NumberField K] (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (ω : CFT.Hecke K) (φ₁ φ₂ : GlobalRapidInput μ)
    {a : Idele K} (ha : Idele.moduleCharacter a ≠ 1)
    {s : ℂ} (hs : ω = 1 → s ≠ 0 ∧ s ≠ 1)
    (hden : mirabolicDenom n ω a s ≠ 0) :
    globalRankinSelberg Φ ω φ₁ φ₂ s = globalRankinSelbergRaw Φ ω φ₁ φ₂ a s := by
  have han_lhs : ContinuousAt (globalRankinSelberg Φ ω φ₁ φ₂) s :=
    (analyticAt_globalRankinSelberg hn hΦ ω φ₁ φ₂ hs).continuousAt
  have han_rhs : ContinuousAt (globalRankinSelbergRaw Φ ω φ₁ φ₂ a) s :=
    ((analyticAt_globalRankinSelbergNum hΦ ω φ₁ φ₂ a s).div
      (analyticAt_mirabolicDenom n ω a s) hden).continuousAt
  have hev := globalRankinSelberg_eventuallyEq_raw hn hΦ ω φ₁ φ₂ ha s
  have hnhds : Filter.NeBot (𝓝[≠] s) := inferInstance
  exact tendsto_nhds_unique
    (han_lhs.tendsto.mono_left nhdsWithin_le_nhds)
    ((han_rhs.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)

/-- At every `s ∈ ℂ \ {0, 1}` (in particular everywhere on the critical line `Re(s) = 1/2`),
`globalRankinSelberg Φ ω φ₁ φ₂ s` equals the convergent integral
`∫_{exactDomain (rationalNormOneGL n K).range} φ₁(g) conj(φ₂(g)) mirabolicEisenstein Φ ω g s dμ(g)`. -/
theorem globalRankinSelberg_eq_integral_mirabolicEisenstein
    {n : ℕ} {K : Type*} [Field K] [NumberField K] (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (ω : CFT.Hecke K) (φ₁ φ₂ : GlobalRapidInput μ)
    {s : ℂ} (hs : ω = 1 → s ≠ 0 ∧ s ≠ 1) :
    globalRankinSelberg Φ ω φ₁ φ₂ s =
      ∫ g in exactDomain (rationalNormOneGL n K).range,
        (φ₁.toFun g.val * starRingEnd ℂ (φ₂.toFun g.val)) *
          mirabolicEisenstein Φ ω g.val s
        ∂μ := by
  obtain ⟨a, ha_ne, hden_ne⟩ :=
    exists_mirabolicDenom_ne hn ω s hs
  rw [globalRankinSelberg_eq_raw_of_denom_ne hn hΦ ω φ₁ φ₂ ha_ne hs hden_ne]
  unfold globalRankinSelbergRaw globalRankinSelbergNum
  rw [← integral_div]
  refine integral_congr_ae (.of_forall fun g => ?_)
  dsimp only
  rw [mul_div_assoc]
  congr 1
  change mirabolicRaw Φ ω g.val a s = mirabolicEisenstein Φ ω g.val s
  have han_eis : ContinuousAt (mirabolicEisenstein Φ ω g.val) s :=
    (mirabolicEisenstein_analyticAt hn hΦ ω g.val s hs).continuousAt
  have han_raw : ContinuousAt (mirabolicRaw Φ ω g.val a) s :=
    ((analyticAt_mirabolicCompletedNum hΦ ω g.val a s).div
      (analyticAt_mirabolicDenom n ω a s) hden_ne).continuousAt
  have hev := mirabolicEisenstein_eventuallyEq_raw hn hΦ ω g.val ha_ne s
  have hnhds : Filter.NeBot (𝓝[≠] s) := inferInstance
  exact tendsto_nhds_unique
    (han_raw.tendsto.mono_left nhdsWithin_le_nhds)
    ((han_eis.tendsto.mono_left nhdsWithin_le_nhds).congr' hev)

/-- Exact phase-free global functional equation of `globalRankinSelberg` across all of `ℂ`:
`Ψ(Φ, φ₁, φ₂, s) = Ψ(Φ̂, φ̃₁, φ̃₂, 1 - s)`. -/
theorem globalRankinSelberg_functional_equation
    {n : ℕ} {K : Type*} [Field K] [NumberField K] (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (ω : CFT.Hecke K) (φ₁ φ₂ : GlobalRapidInput μ) (s : ℂ) :
    globalRankinSelberg Φ ω φ₁ φ₂ s =
      globalRankinSelberg (vecFourier (Fin n) K Φ) ω⁻¹
        φ₁.contragredient φ₂.contragredient (1 - s) := by
  let a₀ := mirabolicBaseIdele K
  have ha₀_ne : Idele.moduleCharacter a₀ ≠ 1 :=
    (one_lt_mirabolicBaseIdele_moduleCharacter K).ne'
  have ha₀_inv_ne : Idele.moduleCharacter a₀⁻¹ ≠ 1 := by
    rw [map_inv]
    exact inv_ne_one.mpr ha₀_ne
  apply Thesis.Tate.reflect_of_raw_germs (globalRankinSelberg_meromorphicNFOn Φ ω φ₁ φ₂ (Set.mem_univ _))
    (globalRankinSelberg_meromorphicNFOn (vecFourier (Fin n) K Φ) ω⁻¹
      φ₁.contragredient φ₂.contragredient (Set.mem_univ _))
    (globalRankinSelberg_eventuallyEq_raw hn hΦ ω φ₁ φ₂ ha₀_ne s)
    (globalRankinSelberg_eventuallyEq_raw hn (vecFourier_mem hΦ) ω⁻¹
      φ₁.contragredient φ₂.contragredient ha₀_inv_ne (1-s))
  intro z
  unfold globalRankinSelbergRaw
  rw [globalRankinSelbergNum_functional_equation hΦ ω φ₁ φ₂ a₀ z, mirabolicDenom_dual n ω a₀ z]

end TruthMines.Core.NumberTheory.Automorphic.Global
