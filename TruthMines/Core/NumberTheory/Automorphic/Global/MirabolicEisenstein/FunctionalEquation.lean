/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicEisenstein.Continuation
public import TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson.Translated
public import TruthMines.Core.NumberTheory.Automorphic.Global.ConstantTerm
public import TruthMines.Core.NumberTheory.Arith.Thesis.Zeta
public import TruthMines.Core.NumberTheory.Arith.Thesis.Standard
import TruthMines.Core.NumberTheory.Arith.Thesis.LTheory
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Integral.Marginal
import Mathlib.MeasureTheory.Group.LIntegral

/-! # The global functional equation for mirabolic Eisenstein series

Recovered from the number-field mirabolic Eisenstein development. The adelic
determinant modulus and scalar center below are the canonical Core and Mathlib ones. -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct SchwartzMap

namespace TruthMines.Core.NumberTheory.Automorphic
private lemma meromorphicOn_mirabolicRaw {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) (a : Idele K) :
    MeromorphicOn (mirabolicRaw Φ χ g a) Set.univ := by
  have hnum : MeromorphicNFOn (mirabolicCompletedNum Φ χ g a) Set.univ :=
    fun s _ => (analyticAt_mirabolicCompletedNum hΦ χ g a s).meromorphicNFAt
  have hden : MeromorphicNFOn (mirabolicDenom n χ a) Set.univ :=
    fun s _ => (analyticAt_mirabolicDenom n χ a s).meromorphicNFAt
  exact hnum.meromorphicOn.div hden.meromorphicOn

theorem mirabolicRaw_eq_zeta {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) {a : Idele K}
    (ha : Idele.moduleCharacter a ≠ 1) {s : ℂ} (hs : 1 < s.re) :
    mirabolicRaw Φ χ g a s =
      (χ (adelicGLDetIdele g) : ℂ) * (((Global.determinantModulus _ _) g : ℝ) : ℂ) ^ s *
        mirabolicZeta n (mirabolicTheta Φ g) χ s := by
  unfold mirabolicRaw mirabolicCompletedNum
  rw [mirabolicZeta_centered hn hΦ χ g a hs]
  have hden_ne := mirabolicDenom_ne_of_one_lt_re hn χ ha hs
  calc (χ (adelicGLDetIdele g) : ℂ) * (((Global.determinantModulus _ _) g : ℝ) : ℂ) ^ s *
          (mirabolicDenom n χ a s * mirabolicZeta n (mirabolicTheta Φ g) χ s) /
          mirabolicDenom n χ a s
      = mirabolicDenom n χ a s *
          ((χ (adelicGLDetIdele g) : ℂ) * (((Global.determinantModulus _ _) g : ℝ) : ℂ) ^ s *
            mirabolicZeta n (mirabolicTheta Φ g) χ s) /
          mirabolicDenom n χ a s := by ring
    _ = (χ (adelicGLDetIdele g) : ℂ) * (((Global.determinantModulus _ _) g : ℝ) : ℂ) ^ s *
          mirabolicZeta n (mirabolicTheta Φ g) χ s :=
        mul_div_cancel_left₀ _ hden_ne

/-- For every auxiliary idele `a` with `|a|_{𝔸_K} ≠ 1` and every `s ∈ ℂ`,
`mirabolicEisenstein Φ χ g` agrees with `mirabolicRaw Φ χ g a` on a punctured neighborhood
of `s`. -/
theorem mirabolicEisenstein_eventuallyEq_raw {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) {a : Idele K}
    (ha : Idele.moduleCharacter a ≠ 1) (s : ℂ) :
    mirabolicEisenstein Φ χ g =ᶠ[𝓝[≠] s] mirabolicRaw Φ χ g a := by
  let a₀ := mirabolicBaseIdele K
  have ha₀_ne : Idele.moduleCharacter a₀ ≠ 1 :=
    (one_lt_mirabolicBaseIdele_moduleCharacter K).ne'
  have hM_raw0 := meromorphicOn_mirabolicRaw hΦ χ g a₀
  have hM_rawa := meromorphicOn_mirabolicRaw hΦ χ g a
  have hM_eis := (mirabolicEisenstein_meromorphicNFOn Φ χ g).meromorphicOn
  have hev_nf2 : mirabolicEisenstein Φ χ g =ᶠ[𝓝[≠] (2 : ℂ)] mirabolicRaw Φ χ g a₀ := by
    have hcod := (toMeromorphicNFOn_eqOn_codiscrete hM_raw0).symm
    have hle : 𝓝[≠] (2 : ℂ) ≤ Filter.codiscreteWithin Set.univ := by
      rw [Filter.codiscreteWithin]
      have hset : (Set.univ \ {(2 : ℂ)} : Set ℂ) = {(2 : ℂ)}ᶜ := by ext y; simp
      rw [← hset]
      exact le_biSup (fun x : ℂ => 𝓝[Set.univ \ {x}] x) (Set.mem_univ (2 : ℂ))
    exact hcod.filter_mono hle
  have hev_a2 : mirabolicRaw Φ χ g a₀ =ᶠ[𝓝[≠] (2 : ℂ)] mirabolicRaw Φ χ g a := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
    refine eventually_nhdsWithin_of_eventually_nhds
      (Filter.Eventually.mono (hopen.mem_nhds hmem) fun z hz => ?_)
    rw [mirabolicRaw_eq_zeta hn hΦ χ g ha₀_ne hz, mirabolicRaw_eq_zeta hn hΦ χ g ha hz]
  exact Thesis.mero_eq_on isPreconnected_univ hM_eis hM_rawa
    (Set.mem_univ (2 : ℂ)) (hev_nf2.trans hev_a2) (Set.mem_univ s)

/-- Analyticity of `mirabolicEisenstein Φ χ g` at every `s ∈ ℂ` (entire when `χ^n ≠ 1`,
analytic on `ℂ \ {0, 1}` when `χ^n = 1`). -/
theorem mirabolicEisenstein_analyticAt {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) (s : ℂ)
    (hs : χ ^ n = 1 → s ≠ 0 ∧ s ≠ 1) :
    AnalyticAt ℂ (mirabolicEisenstein Φ χ g) s := by
  obtain ⟨a, ha_ne, hden_ne⟩ := exists_mirabolicDenom_ne hn χ s hs
  have han_raw : AnalyticAt ℂ (mirabolicRaw Φ χ g a) s :=
    (analyticAt_mirabolicCompletedNum hΦ χ g a s).div
      (analyticAt_mirabolicDenom n χ a s) hden_ne
  exact Thesis.mero_analytic
    (mirabolicEisenstein_meromorphicNFOn Φ χ g (Set.mem_univ s))
    han_raw (mirabolicEisenstein_eventuallyEq_raw hn hΦ χ g ha_ne s)

/-- On the half-plane `Re(s) > 1`, `mirabolicEisenstein Φ χ g s` coincides with the raw
convergent Mirabolic zeta integral. -/
theorem mirabolicEisenstein_eq_on_re_gt_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) {s : ℂ} (hs : 1 < s.re) :
    mirabolicEisenstein Φ χ g s =
      (χ (adelicGLDetIdele g) : ℂ) * (((Global.determinantModulus _ _) g : ℝ) : ℂ) ^ s *
        mirabolicZeta n (mirabolicTheta Φ g) χ s := by
  let a₀ := mirabolicBaseIdele K
  have ha₀_ne : Idele.moduleCharacter a₀ ≠ 1 :=
    (one_lt_mirabolicBaseIdele_moduleCharacter K).ne'
  have hs_ne : χ ^ n = 1 → s ≠ 0 ∧ s ≠ 1 := by
    intro _
    refine ⟨?_, ?_⟩ <;>
    · intro h
      subst h
      norm_num at hs
  have han_eis : ContinuousAt (mirabolicEisenstein Φ χ g) s :=
    (mirabolicEisenstein_analyticAt hn hΦ χ g s hs_ne).continuousAt
  have han_raw : ContinuousAt (mirabolicRaw Φ χ g a₀) s :=
    ((analyticAt_mirabolicCompletedNum hΦ χ g a₀ s).div
      (analyticAt_mirabolicDenom n χ a₀ s)
      (mirabolicDenom_ne_of_one_lt_re hn χ ha₀_ne hs)).continuousAt
  have hev := mirabolicEisenstein_eventuallyEq_raw hn hΦ χ g ha₀_ne s
  have hnhds : Filter.NeBot (𝓝[≠] s) := inferInstance
  have heq_raw : mirabolicEisenstein Φ χ g s = mirabolicRaw Φ χ g a₀ s :=
    tendsto_nhds_unique (han_eis.tendsto.mono_left nhdsWithin_le_nhds)
      ((han_raw.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm)
  rw [heq_raw, mirabolicRaw_eq_zeta hn hΦ χ g ha₀_ne hs]

private lemma meromorphicNFOn_comp_one_sub {f : ℂ → ℂ} (hf : MeromorphicNFOn f Set.univ) :
    MeromorphicNFOn (fun s : ℂ => f (1 - s)) Set.univ := by
  intro s₀ _
  have hcont : Continuous (fun s : ℂ => 1 - s) := continuous_const.sub continuous_id
  rcases hf (Set.mem_univ (1 - s₀)) with hzero | ⟨m, g, hg_an, hg_ne, hgev⟩
  · left
    exact ((hcont.tendsto s₀).eventually hzero).mono fun s hs => hs
  · right
    let g' (s : ℂ) : ℂ := (-1 : ℂ) ^ m * g (1 - s)
    have hg'_an : AnalyticAt ℂ g' s₀ :=
      analyticAt_const.mul (hg_an.comp (analyticAt_const.sub analyticAt_id))
    have hg'_ne : g' s₀ ≠ 0 :=
      mul_ne_zero (zpow_ne_zero m (by norm_num)) hg_ne
    refine ⟨m, g', hg'_an, hg'_ne, ?_⟩
    refine ((hcont.tendsto s₀).eventually hgev).mono fun s hs => ?_
    change f (1 - s) = (s - s₀) ^ m * ((-1 : ℂ) ^ m * g (1 - s))
    have hs' : f (1 - s) = ((1 - s) - (1 - s₀)) ^ m * g (1 - s) := hs
    have hsub : (1 - s) - (1 - s₀) = (-1 : ℂ) * (s - s₀) := by ring
    rw [hs', hsub, mul_zpow]
    ring

/-- Global functional equation of the rank-`n` Mirabolic Eisenstein series across all of `ℂ`:
`E(g; Φ, χ, s) = E((g⁻¹)ᵀ; Φ̂, χ⁻¹, 1 - s)`. -/
theorem mirabolicEisenstein_functional_equation {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) (s : ℂ) :
    mirabolicEisenstein Φ χ g s =
      mirabolicEisenstein (vecFourier (Fin n) K Φ) χ⁻¹ (glContragredient g) (1 - s) := by
  let a₀ := mirabolicBaseIdele K
  have ha₀_ne : Idele.moduleCharacter a₀ ≠ 1 :=
    (one_lt_mirabolicBaseIdele_moduleCharacter K).ne'
  have ha₀_inv_ne : Idele.moduleCharacter a₀⁻¹ ≠ 1 := by
    rw [map_inv]
    exact inv_ne_one.mpr ha₀_ne
  have hraw_fe : ∀ z : ℂ, mirabolicRaw Φ χ g a₀ z =
      mirabolicRaw (vecFourier (Fin n) K Φ) χ⁻¹ (glContragredient g) a₀⁻¹ (1 - z) := by
    intro z
    unfold mirabolicRaw
    rw [mirabolicCompletedNum_functional_equation hΦ χ g a₀ z,
      mirabolicDenom_dual n χ a₀ z]
  have hev_lhs := mirabolicEisenstein_eventuallyEq_raw hn hΦ χ g ha₀_ne 2
  have hev_rhs_at := mirabolicEisenstein_eventuallyEq_raw hn (vecFourier_mem hΦ)
    χ⁻¹ (glContragredient g) ha₀_inv_ne (-1 : ℂ)
  have hev_rhs : (fun z : ℂ =>
      mirabolicEisenstein (vecFourier (Fin n) K Φ) χ⁻¹ (glContragredient g) (1 - z)) =ᶠ[𝓝[≠] (2 : ℂ)]
      fun z => mirabolicRaw (vecFourier (Fin n) K Φ) χ⁻¹ (glContragredient g) a₀⁻¹ (1 - z) := by
    have htend : Tendsto (fun z : ℂ => 1 - z) (𝓝[≠] (2 : ℂ)) (𝓝[≠] (-1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hc : Continuous (fun z : ℂ => 1 - z) := continuous_const.sub continuous_id
        have hval : (1 : ℂ) - 2 = -1 := by norm_num
        simpa [hval] using hc.tendsto (2 : ℂ) |>.mono_left nhdsWithin_le_nhds
      · refine eventually_nhdsWithin_iff.mpr (.of_forall fun z hz => ?_)
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz ⊢
        intro h1
        apply hz
        linear_combination -h1
    exact htend.eventually hev_rhs_at
  have hev_eq : mirabolicEisenstein Φ χ g =ᶠ[𝓝[≠] (2 : ℂ)]
      fun z => mirabolicEisenstein (vecFourier (Fin n) K Φ) χ⁻¹ (glContragredient g) (1 - z) := by
    refine (hev_lhs.trans (.of_forall hraw_fe)).trans hev_rhs.symm
  have hfe_fun := Thesis.meroNF_ext (mirabolicEisenstein_meromorphicNFOn Φ χ g)
    (meromorphicNFOn_comp_one_sub
      (mirabolicEisenstein_meromorphicNFOn (vecFourier (Fin n) K Φ) χ⁻¹ (glContragredient g)))
    hev_eq
  exact congrFun hfe_fun s
/-- Left `GL_n(K)`-invariance of the entire Mirabolic Eisenstein numerator `mirabolicCompletedNum`. -/
theorem mirabolicCompletedNum_rationalGL_left {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (χ : CFT.Hecke K)
    (γ : Matrix.GeneralLinearGroup (Fin n) K) (g : AdelicGL n K) (a : Idele K) :
    mirabolicCompletedNum Φ χ (rationalGL n K γ * g) a = mirabolicCompletedNum Φ χ g a := by
  funext z
  have hdet_id : adelicGLDetIdele (rationalGL n K γ * g) =
      Idele.diag (Matrix.GeneralLinearGroup.det γ) * adelicGLDetIdele g := by
    simp only [map_mul, adelicGLDetIdele_rationalGL]
  have hchi : (χ (adelicGLDetIdele (rationalGL n K γ * g)) : ℂ) =
      (χ (adelicGLDetIdele g) : ℂ) := by
    rw [hdet_id, map_mul χ, CFT.Hecke.apply_diag, Submonoid.coe_mul, OneMemClass.coe_one, one_mul]
  have hmod : (Global.determinantModulus _ _) (rationalGL n K γ * g) = (Global.determinantModulus _ _) g := by
    simp only [map_mul, Global.determinantModulus_rational, one_mul]
  have hth : mirabolicTheta Φ (rationalGL n K γ * g) = mirabolicTheta Φ g :=
    funext (mirabolicTheta_rationalGL_left Φ γ g)
  unfold mirabolicCompletedNum
  rw [hchi, hmod, hth]

/-- Left `GL_n(K)`-invariance of the global rank-`n` Mirabolic Eisenstein series across `ℂ`. -/
theorem mirabolicEisenstein_rationalGL_left {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (χ : CFT.Hecke K)
    (γ : Matrix.GeneralLinearGroup (Fin n) K) (g : AdelicGL n K) (s : ℂ) :
    mirabolicEisenstein Φ χ (rationalGL n K γ * g) s = mirabolicEisenstein Φ χ g s := by
  have hraw : mirabolicRaw Φ χ (rationalGL n K γ * g) (mirabolicBaseIdele K) =
      mirabolicRaw Φ χ g (mirabolicBaseIdele K) := by
    funext z
    have hdet_id : adelicGLDetIdele (rationalGL n K γ * g) =
        Idele.diag (Matrix.GeneralLinearGroup.det γ) * adelicGLDetIdele g := by
      simp only [map_mul, adelicGLDetIdele_rationalGL]
    have hchi : (χ (adelicGLDetIdele (rationalGL n K γ * g)) : ℂ) =
        (χ (adelicGLDetIdele g) : ℂ) := by
      rw [hdet_id, map_mul χ, CFT.Hecke.apply_diag, Submonoid.coe_mul, OneMemClass.coe_one, one_mul]
    have hmod : (Global.determinantModulus _ _) (rationalGL n K γ * g) = (Global.determinantModulus _ _) g := by
      simp only [map_mul, Global.determinantModulus_rational, one_mul]
    have hth : mirabolicTheta Φ (rationalGL n K γ * g) = mirabolicTheta Φ g :=
      funext (mirabolicTheta_rationalGL_left Φ γ g)
    unfold mirabolicRaw mirabolicCompletedNum
    rw [hchi, hmod, hth]
  unfold mirabolicEisenstein
  rw [hraw]

/-- Strict `Z_n(𝔸_K)`-invariance of `mirabolicEisenstein Φ χ` across all of `ℂ`. -/
theorem mirabolicEisenstein_scalarAdelicGL {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (c : Idele K) (g : AdelicGL n K) (s : ℂ) :
    mirabolicEisenstein Φ χ (scalarAdelicGL n c * g) s = mirabolicEisenstein Φ χ g s := by
  have hev : mirabolicEisenstein Φ χ (scalarAdelicGL n c * g) =ᶠ[𝓝[≠] (2 : ℂ)]
      mirabolicEisenstein Φ χ g := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
    refine eventually_nhdsWithin_of_eventually_nhds
      (Filter.Eventually.mono (hopen.mem_nhds hmem) fun z hz => ?_)
    rw [mirabolicEisenstein_eq_on_re_gt_one hn hΦ χ (scalarAdelicGL n c * g) hz,
      mirabolicEisenstein_eq_on_re_gt_one hn hΦ χ g hz]
    have hdet_id : adelicGLDetIdele (scalarAdelicGL n c * g) = c ^ n * adelicGLDetIdele g := by
      rw [map_mul, adelicGLDetIdele_scalarAdelicGL]
    have hchi : (χ (adelicGLDetIdele (scalarAdelicGL n c * g)) : ℂ) =
        (((χ ^ n) c : _) : ℂ) * (χ (adelicGLDetIdele g) : ℂ) := by
      rw [hdet_id, map_mul χ, map_pow χ, CFT.Hecke.pow_apply, Submonoid.coe_mul]
    have hc_pos : 0 < Idele.moduleCharacter c := Idele.moduleCharacter_pos c
    have hg_pos : 0 < Global.determinantModulus n K g := Global.determinantModulus_pos g
    have hmod_cpow : (((Global.determinantModulus _ _) (scalarAdelicGL n c * g) : ℝ) : ℂ) ^ z =
        ((Idele.moduleCharacter c : ℝ) : ℂ) ^ ((n : ℂ) * z) *
          (((Global.determinantModulus _ _) g : ℝ) : ℂ) ^ z := by
      rw [map_mul, adelicGLDetMod_scalarAdelicGL, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (pow_pos hc_pos n).le hg_pos.le]
      congr 1
      symm
      simpa [Real.rpow_natCast] using
        Complex.cpow_mul_ofReal_nonneg hc_pos.le (n : ℝ) z
    have hper := periodic_mirabolicTwist (mirabolicTheta_periodic Φ g) n χ z
    have hsh_val := (Idele.Periodic.shift hper c).2
    have hzeta : mirabolicZeta n (mirabolicTheta Φ (scalarAdelicGL n c * g)) χ z =
        (((χ ^ n).zetaTwist ((n : ℂ) * z)) c)⁻¹ *
          mirabolicZeta n (mirabolicTheta Φ g) χ z := by
      unfold mirabolicZeta Thesis.Tate.zeta
      have hpt : Thesis.Tate.twist (mirabolicTheta Φ (scalarAdelicGL n c * g))
          (χ ^ n) ((n : ℂ) * z) =
          fun t => (((χ ^ n).zetaTwist ((n : ℂ) * z)) c)⁻¹ *
            Thesis.Tate.twist (mirabolicTheta Φ g) (χ ^ n) ((n : ℂ) * z) (c * t) := by
        funext t
        unfold Thesis.Tate.twist
        rw [mirabolicTheta_scalarAdelicGL, map_mul ((χ ^ n).zetaTwist ((n : ℂ) * z))]
        have hne : ((χ ^ n).zetaTwist ((n : ℂ) * z)) c ≠ 0 := by
          rw [← norm_ne_zero_iff, CFT.Hecke.norm_zetaTwist]
          exact (Real.rpow_pos_of_pos hc_pos _).ne'
        field_simp [hne]
      rw [hpt, integral_const_mul, hsh_val]
    rw [hchi, hmod_cpow, hzeta, CFT.Hecke.zetaTwist_apply]
    have hne1 : (((χ ^ n) c : _) : ℂ) ≠ 0 := by
      rw [← norm_ne_zero_iff, CFT.Hecke.norm_coe_apply]
      exact one_ne_zero
    have hne2 : ((Idele.moduleCharacter c : ℝ) : ℂ) ^ ((n : ℂ) * z) ≠ 0 := by
      rw [← norm_ne_zero_iff, Complex.norm_cpow_eq_rpow_re_of_pos hc_pos]
      exact (Real.rpow_pos_of_pos hc_pos _).ne'
    field_simp [hne1, hne2]
  exact congrFun (Thesis.meroNF_ext
    (mirabolicEisenstein_meromorphicNFOn Φ χ (scalarAdelicGL n c * g))
    (mirabolicEisenstein_meromorphicNFOn Φ χ g) hev) s


end TruthMines.Core.NumberTheory.Automorphic
