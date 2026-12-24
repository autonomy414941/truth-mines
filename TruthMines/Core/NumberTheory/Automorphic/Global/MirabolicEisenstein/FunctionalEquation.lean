/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.MirabolicEisenstein.Continuation

/-! # The global functional equation for mirabolic Eisenstein series -/

@[expose] public section

noncomputable section

set_option autoImplicit false

open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct SchwartzMap

namespace TruthMines.Core.NumberTheory.Automorphic.Global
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
      (((Global.determinantModulus _ _) g : ℝ) : ℂ) ^ s *
        mirabolicZeta n (mirabolicTheta Φ g) χ s := by
  rw [mirabolicRaw_factor, Thesis.Tate.rawWeight_eq χ n (mirabolicTheta_periodic Φ g)
    (s := s) (integrable_mirabolicTheta_twist hn hΦ χ g hs)
    (Thesis.Tate.denomWeight_ne hn χ ha hs)]
  rfl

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
  rw [mirabolicEisenstein_eq_nf]
  apply Thesis.Tate.normalized_eq_raw_of_rightHalfPlane (meromorphicOn_mirabolicRaw hΦ χ g a₀)
    (meromorphicOn_mirabolicRaw hΦ χ g a) _ s
  intro z hz
  rw [mirabolicRaw_eq_zeta hn hΦ χ g ha₀_ne hz, mirabolicRaw_eq_zeta hn hΦ χ g ha hz]

/-- Analyticity of `mirabolicEisenstein Φ χ g` at every `s ∈ ℂ` (entire when `χ ≠ 1`,
analytic on `ℂ \ {0, 1}` when `χ = 1`). -/
theorem mirabolicEisenstein_analyticAt {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) (s : ℂ)
    (hs : χ = 1 → s ≠ 0 ∧ s ≠ 1) :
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
      (((Global.determinantModulus _ _) g : ℝ) : ℂ) ^ s *
        mirabolicZeta n (mirabolicTheta Φ g) χ s := by
  let a₀ := mirabolicBaseIdele K
  have ha₀_ne : Idele.moduleCharacter a₀ ≠ 1 :=
    (one_lt_mirabolicBaseIdele_moduleCharacter K).ne'
  have hs_ne : χ = 1 → s ≠ 0 ∧ s ≠ 1 := by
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

/-- Global functional equation of the rank-`n` Mirabolic Eisenstein series across all of `ℂ`:
`E(g; Φ, χ, s) = E((g⁻¹)ᵀ; Φ̂, χ⁻¹, 1 - s)`. -/
theorem mirabolicEisenstein_functional_equation {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (g : AdelicGL n K) (s : ℂ) :
    mirabolicEisenstein Φ χ g s =
      mirabolicEisenstein (vecFourier (Fin n) K Φ) χ⁻¹ (Gn.tinv g) (1 - s) := by
  let a₀ := mirabolicBaseIdele K
  have ha₀_ne : Idele.moduleCharacter a₀ ≠ 1 :=
    (one_lt_mirabolicBaseIdele_moduleCharacter K).ne'
  have ha₀_inv_ne : Idele.moduleCharacter a₀⁻¹ ≠ 1 := by
    rw [map_inv]
    exact inv_ne_one.mpr ha₀_ne
  apply Thesis.Tate.reflect_of_raw_germs (mirabolicEisenstein_meromorphicNFOn Φ χ g (Set.mem_univ _))
    (mirabolicEisenstein_meromorphicNFOn (vecFourier (Fin n) K Φ) χ⁻¹ (Gn.tinv g) (Set.mem_univ _))
    (mirabolicEisenstein_eventuallyEq_raw hn hΦ χ g ha₀_ne s)
    (mirabolicEisenstein_eventuallyEq_raw hn (vecFourier_mem hΦ) χ⁻¹ (Gn.tinv g) ha₀_inv_ne (1-s))
  intro z
  unfold mirabolicRaw
  rw [mirabolicCompletedNum_functional_equation hΦ χ g a₀ z, mirabolicDenom_dual n χ a₀ z]

/-- Left `GL_n(K)`-invariance of the entire Mirabolic Eisenstein numerator `mirabolicCompletedNum`. -/
theorem mirabolicCompletedNum_rationalGL_left {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (χ : CFT.Hecke K)
    (γ : Matrix.GeneralLinearGroup (Fin n) K) (g : AdelicGL n K) (a : Idele K) :
    mirabolicCompletedNum Φ χ (rationalGL n K γ * g) a = mirabolicCompletedNum Φ χ g a := by
  funext z
  have hmod : (Global.determinantModulus _ _) (rationalGL n K γ * g) = (Global.determinantModulus _ _) g := by
    simp only [map_mul, Global.determinantModulus_rational, one_mul]
  have hth : mirabolicTheta Φ (rationalGL n K γ * g) = mirabolicTheta Φ g :=
    funext (mirabolicTheta_rationalGL_left Φ γ g)
  unfold mirabolicCompletedNum
  rw [hmod, hth]

/-- Left `GL_n(K)`-invariance of the global rank-`n` Mirabolic Eisenstein series across `ℂ`. -/
theorem mirabolicEisenstein_rationalGL_left {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (χ : CFT.Hecke K)
    (γ : Matrix.GeneralLinearGroup (Fin n) K) (g : AdelicGL n K) (s : ℂ) :
    mirabolicEisenstein Φ χ (rationalGL n K γ * g) s = mirabolicEisenstein Φ χ g s := by
  have hraw : mirabolicRaw Φ χ (rationalGL n K γ * g) (mirabolicBaseIdele K) =
      mirabolicRaw Φ χ g (mirabolicBaseIdele K) := by
    funext z
    unfold mirabolicRaw
    rw [mirabolicCompletedNum_rationalGL_left]
  simp only [mirabolicEisenstein_eq_nf]
  rw [hraw]

/-- Central-character transformation law for the analytically continued series. -/
theorem mirabolicEisenstein_scalarAdelicGL {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (χ : CFT.Hecke K) (c : Idele K) (g : AdelicGL n K) (s : ℂ) :
    mirabolicEisenstein Φ χ (scalarAdelicGL n c * g) s = (χ c : ℂ)⁻¹ * mirabolicEisenstein Φ χ g s := by
  have hev : mirabolicEisenstein Φ χ (scalarAdelicGL n c * g) =ᶠ[𝓝[≠] (2 : ℂ)]
      (fun z => (χ c : ℂ)⁻¹ * mirabolicEisenstein Φ χ g z) := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have hmem : (2 : ℂ) ∈ {z : ℂ | 1 < z.re} := by norm_num
    refine eventually_nhdsWithin_of_eventually_nhds
      (Filter.Eventually.mono (hopen.mem_nhds hmem) fun z hz => ?_)
    change mirabolicEisenstein _ _ _ z = (χ c : ℂ)⁻¹ * mirabolicEisenstein _ _ _ z
    rw [mirabolicEisenstein_eq_on_re_gt_one hn hΦ χ (scalarAdelicGL n c * g) hz,
      mirabolicEisenstein_eq_on_re_gt_one hn hΦ χ g hz]
    have hc_pos : 0 < Idele.moduleCharacter c := Idele.moduleCharacter_pos c
    have hg_pos : 0 < Global.determinantModulus n K g := Global.determinantModulus_pos g
    have hmod_cpow : (((Global.determinantModulus _ _) (scalarAdelicGL n c * g) : ℝ) : ℂ) ^ z =
        ((Idele.moduleCharacter c : ℝ) : ℂ) ^ ((n : ℂ) * z) *
          (((Global.determinantModulus _ _) g : ℝ) : ℂ) ^ z := by
      rw [map_mul, show determinantModulus n K (scalarAdelicGL n c) = _ from determinantModulus_scalar n c, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg (pow_pos hc_pos n).le hg_pos.le]
      congr 1
      symm
      simpa [Real.rpow_natCast] using
        Complex.cpow_mul_ofReal_nonneg hc_pos.le (n : ℝ) z
    have hper := periodic_mirabolicTwist (mirabolicTheta_periodic Φ g) n χ z
    have hsh_val := (Idele.Periodic.shift hper c).2
    have hzeta : mirabolicZeta n (mirabolicTheta Φ (scalarAdelicGL n c * g)) χ z =
        ((χ.zetaTwist ((n : ℂ) * z)) c)⁻¹ *
          mirabolicZeta n (mirabolicTheta Φ g) χ z := by
      unfold mirabolicZeta Thesis.Tate.zeta
      have hpt : Thesis.Tate.twist (mirabolicTheta Φ (scalarAdelicGL n c * g))
          χ ((n : ℂ) * z) =
          fun t => ((χ.zetaTwist ((n : ℂ) * z)) c)⁻¹ *
            Thesis.Tate.twist (mirabolicTheta Φ g) χ ((n : ℂ) * z) (c * t) := by
        funext t
        unfold Thesis.Tate.twist
        rw [mirabolicTheta_scalarAdelicGL, map_mul (χ.zetaTwist ((n : ℂ) * z))]
        have hne : (χ.zetaTwist ((n : ℂ) * z)) c ≠ 0 := by
          rw [← norm_ne_zero_iff, CFT.Hecke.norm_zetaTwist]
          exact (Real.rpow_pos_of_pos hc_pos _).ne'
        field_simp [hne]
      rw [hpt, integral_const_mul, hsh_val]
    rw [hmod_cpow, hzeta, CFT.Hecke.zetaTwist_apply]
    have hne1 : ((χ c : _) : ℂ) ≠ 0 := by
      rw [← norm_ne_zero_iff, CFT.Hecke.norm_coe_apply]
      exact one_ne_zero
    have hne2 : ((Idele.moduleCharacter c : ℝ) : ℂ) ^ ((n : ℂ) * z) ≠ 0 := by
      rw [← norm_ne_zero_iff, Complex.norm_cpow_eq_rpow_re_of_pos hc_pos]
      exact (Real.rpow_pos_of_pos hc_pos _).ne'
    field_simp [hne1, hne2]
  exact congrFun (Thesis.meroNF_ext
    (mirabolicEisenstein_meromorphicNFOn Φ χ (scalarAdelicGL n c * g))
    (fun y hy => (mirabolicEisenstein_meromorphicNFOn Φ χ g hy).smul_const (s := (χ c : ℂ)⁻¹)) hev) s


/-- Imaginary displacement of the *normalized* rank-n spectral parameter for an
idèle norm character `t ↦ |t|^(iτ)`. -/
def mirabolicUnitaryShift (n : ℕ) (τ : ℝ) : ℂ := ((τ : ℂ) * Complex.I) / (n : ℂ)

@[simp] private lemma mirabolicUnitaryShift_neg (n : ℕ) (τ : ℝ) :
    mirabolicUnitaryShift n (-τ) = -mirabolicUnitaryShift n τ  := by
  unfold mirabolicUnitaryShift
  push_cast
  ring

@[simp] private lemma mirabolicUnitaryShift_re (n : ℕ) (τ : ℝ) :
    (mirabolicUnitaryShift n τ).re = 0 := by
  simp [mirabolicUnitaryShift, Complex.div_re, Complex.mul_re]

/-- The Jacquet–Shalika series for the generally infinite-order unitary idèle-class character
`ω(t)|t|^(iτ)`. This does not purport to cover arbitrary characters of the norm-one class group. -/
def mirabolicEisensteinUnitaryTwist {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin n → Adele K) → ℂ) (ω : CFT.Hecke K) (τ : ℝ) (g : AdelicGL n K) (s : ℂ) : ℂ :=
  ((determinantModulus n K g : ℝ) : ℂ) ^ (-mirabolicUnitaryShift n τ) *
    mirabolicEisenstein Φ ω g (s + mirabolicUnitaryShift n τ)

/-- In the convergence half-plane this is the actual Mellin integral, with exponent
`ns+iτ` and the *unchanged* matrix factor `|det g|^s`. -/
theorem mirabolicEisensteinUnitaryTwist_eq_integral {n : ℕ} {K : Type*}
    [Field K] [NumberField K] (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ}
    (hΦ : Φ ∈ SchwartzBruhat (Fin n) K) (ω : CFT.Hecke K) (τ : ℝ) (g : AdelicGL n K)
    {s : ℂ} (hs : 1 < s.re) :
    mirabolicEisensteinUnitaryTwist Φ ω τ g s = ((determinantModulus n K g : ℝ) : ℂ)^s *
      Thesis.Tate.zeta (mirabolicTheta Φ g) ω ((n : ℂ)*s + (τ : ℂ)*Complex.I) := by
  have hn' : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD : ((determinantModulus n K g : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (determinantModulus_pos g).ne'
  have hRe : 1 < (s + mirabolicUnitaryShift n τ).re := by
    simpa only [Complex.add_re, mirabolicUnitaryShift_re, add_zero] using hs
  have hz : (n : ℂ)*(s + mirabolicUnitaryShift n τ) = n*s + (τ:ℂ)*Complex.I := by
    unfold mirabolicUnitaryShift
    field_simp
  rw [mirabolicEisensteinUnitaryTwist, mirabolicEisenstein_eq_on_re_gt_one hn hΦ ω g hRe,
    mirabolicZeta, hz, ← mul_assoc, ← Complex.cpow_add _ _ hD]
  ring_nf

/-- The only possible poles of the split-unitary twist are the translates of zero and
one for a trivial finite-order part. Otherwise it is analytic everywhere. -/
theorem mirabolicEisensteinUnitaryTwist_analyticAt {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (ω : CFT.Hecke K) (τ : ℝ) (g : AdelicGL n K) (s : ℂ)
    (hs : ω = 1 → s ≠ -mirabolicUnitaryShift n τ ∧ s ≠ 1 - mirabolicUnitaryShift n τ) :
    AnalyticAt ℂ (mirabolicEisensteinUnitaryTwist Φ ω τ g) s := by
  have h : ω = 1 → s + mirabolicUnitaryShift n τ ≠ 0 ∧ s + mirabolicUnitaryShift n τ ≠ 1 := by
    intro hω
    exact ⟨fun he => (hs hω).1 (by linear_combination he),
      fun he => (hs hω).2 (by linear_combination he)⟩
  let j : ℂ → ℂ := fun z => z + mirabolicUnitaryShift n τ
  have hj : AnalyticAt ℂ j s := analyticAt_id.add analyticAt_const
  have he : AnalyticAt ℂ (mirabolicEisenstein Φ ω g) (j s) :=
    mirabolicEisenstein_analyticAt hn hΦ ω g _ h
  exact analyticAt_const.mul (he.comp hj)

/-- Functional equation for finite-order characters with arbitrary real unitary norm twist. -/
theorem mirabolicEisensteinUnitaryTwist_fe {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (ω : CFT.Hecke K) (τ : ℝ) (g : AdelicGL n K) (s : ℂ) :
    mirabolicEisensteinUnitaryTwist Φ ω τ g s =
      mirabolicEisensteinUnitaryTwist (vecFourier (Fin n) K Φ) ω⁻¹ (-τ) (Gn.tinv g) (1-s) := by
  simp only [mirabolicEisensteinUnitaryTwist, determinantModulus_tinv, mirabolicUnitaryShift_neg, neg_neg]
  rw [mirabolicEisenstein_functional_equation hn hΦ ω g,
    mirabolicReal_cpow_eq_exp (determinantModulus_pos g),
    mirabolicReal_cpow_eq_exp (inv_pos.mpr (determinantModulus_pos g)), Real.log_inv, Complex.ofReal_neg]
  congr 2 <;> ring

/-- The rank-one unnormalized integrand comparison, independent of the auxiliary idele
or regularity of the test. Both scalar normalization theorems use this same identity. -/
theorem mirabolicRaw_rankOne_eq_tate {K : Type*} [Field K] [NumberField K]
    (Φ : (Fin 1 → Adele K) → ℂ) (χ : CFT.Hecke K) (a : Idele K) :
    mirabolicRaw Φ χ 1 a = Thesis.Tate.raw (mirabolicTheta Φ 1) χ a := by
  funext z
  simp [mirabolicRaw, mirabolicCompletedNum, mirabolicZeta, mirabolicCentered, Thesis.Tate.centeredWeight, mirabolicDenom,
      Thesis.Tate.raw, Thesis.Tate.centered, Thesis.Tate.denom]

/-- In rank one and at the identity the normalized continuation is exactly the existing
scalar Tate continuation.  In particular the Haar normalization is not an independent one. -/
theorem mirabolicEisenstein_rankOne_eq_tate {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin 1 → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin 1) K) (χ : CFT.Hecke K) :
    mirabolicEisenstein Φ χ 1 = Thesis.Tate.completed (mirabolicTheta Φ 1) χ := by
  let a : Idele K := (Thesis.Tate.exists_mc_ne K).choose
  have ha : Idele.moduleCharacter a ≠ 1 := (Thesis.Tate.exists_mc_ne K).choose_spec
  have hraw := mirabolicRaw_rankOne_eq_tate Φ χ a
  have hm := meromorphicOn_mirabolicRaw hΦ χ (1 : AdelicGL 1 K) a
  rw [hraw] at hm
  apply Thesis.meroNF_ext (mirabolicEisenstein_meromorphicNFOn Φ χ 1)
    (Thesis.Tate.completed_nf _ _)
  have h := mirabolicEisenstein_eventuallyEq_raw (by decide : 1 ≤ 1) hΦ χ 1 ha 2
  rw [hraw] at h
  exact h.trans (hm.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ _)).symm

end TruthMines.Core.NumberTheory.Automorphic.Global
