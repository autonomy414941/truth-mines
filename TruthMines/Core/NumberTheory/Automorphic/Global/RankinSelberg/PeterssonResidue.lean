/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.PairingContinuation
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.SimplePoleCriterion

/-! # The pole of the diagonal cuspidal Petersson integral and removable orthogonal pairs -/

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

theorem globalRankinSelbergNum_at_one
    {n : ℕ} {K : Type*} [Field K] [NumberField K]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (φ₁ φ₂ : GlobalRapidInput μ) :
    globalRankinSelbergNum Φ 1 φ₁ φ₂ (mirabolicBaseIdele K) 1 =
      (1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) *
        ((Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)) : ℂ) *
        vecFourier (Fin n) K Φ 0 * normOneInner φ₁ φ₂ := by
  unfold globalRankinSelbergNum normOneInner
  simp_rw [mirabolicCompletedNum_one_at_one hΦ,
    mul_comm (_ * _) (_ * _ * vecFourier (Fin n) K Φ 0)]
  rw [integral_const_mul]

/-- Exact `s = 1` residue limit for `globalRankinSelberg Φ 1 φ₁ φ₂`:
`lim_{s → 1, s ≠ 1} (s - 1) Ψ(Φ, φ₁, φ₂, s) =
 (μ(ideleShell a₀) / n) · Φ̂(0) · ⟨φ₁, φ₂⟩_{G¹}`. -/
theorem globalRankinSelberg_residue_tendsto_at_one
    {n : ℕ} {K : Type*} [Field K] [NumberField K] (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (φ₁ φ₂ : GlobalRapidInput μ) :
    Tendsto (fun s : ℂ => (s - 1) * globalRankinSelberg Φ 1 φ₁ φ₂ s) (𝓝[≠] (1 : ℂ))
      (𝓝 ((((Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)) / (n : ℝ) : ℝ) : ℂ) *
        vecFourier (Fin n) K Φ 0 * normOneInner φ₁ φ₂)) := by
  let a₀ := mirabolicBaseIdele K
  have ha₀_ne : Idele.moduleCharacter a₀ ≠ 1 :=
    (one_lt_mirabolicBaseIdele_moduleCharacter K).ne'
  obtain ⟨hden1, hden_deriv⟩ := hasDerivAt_mirabolicDenom_one_at_one (K := K) n
  have h1_sub_ne : (1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) ≠ 0 := by
    have hlt : (Real.exp 1 ^ n)⁻¹ < (1 : ℝ) :=
      inv_lt_one_of_one_lt₀ (one_lt_pow₀ (Real.one_lt_exp_iff.mpr zero_lt_one) (by omega))
    intro h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, ← Complex.ofReal_inv, Complex.ofReal_re,
      Complex.zero_re] at hre
    linarith
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hderiv_ne : (1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) * (n : ℂ) ≠ 0 :=
    mul_ne_zero h1_sub_ne hn_ne
  have hlim := tendsto_residue_of_quotient_germ
    (analyticAt_globalRankinSelbergNum hΦ 1 φ₁ φ₂ a₀ 1).continuousAt
    hden_deriv hden1 hderiv_ne
    (globalRankinSelberg_eventuallyEq_raw hn hΦ 1 φ₁ φ₂ ha₀_ne 1)
  change Tendsto _ _ _
  convert hlim using 2
  unfold a₀
  rw [globalRankinSelbergNum_at_one hΦ, Complex.ofReal_div, Complex.ofReal_natCast]
  generalize he : (1 - ((Real.exp 1 ^ n : ℝ) : ℂ)⁻¹) = c at h1_sub_ne ⊢
  field_simp [h1_sub_ne, hn_ne]


/-- A true cuspidal Petersson residue, with an explicit moment assumption on the two
cuspidal inputs. The pairing convention is conjugate in the first Hilbert argument. -/
theorem cuspPair_residue_at_one {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (f h : squareIntegrableCusp μ) (hf : HasQuotientHeightMoments μ f.val.val)
    (hh : HasQuotientHeightMoments μ h.val.val) :
    Tendsto (fun s : ℂ => (s-1)*globalRankinSelberg Φ 1
      (GlobalRapidInput.ofCusp μ f hf) (GlobalRapidInput.ofCusp μ h hh) s) (𝓝[≠] 1)
      (𝓝 ((((Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)) / n : ℝ) : ℂ) *
        vecFourier (Fin n) K Φ 0 * ⟪cuspToL2 μ h, cuspToL2 μ f⟫_ℂ)) := by
  simpa only [normOneInner_ofCusp] using globalRankinSelberg_residue_tendsto_at_one hn hΦ
    (GlobalRapidInput.ofCusp μ f hf) (GlobalRapidInput.ofCusp μ h hh)

/-- Precise pole criterion for an arbitrary Schwartz–Bruhat test and any two actual
cuspidal vectors with height moments. Off-diagonal vectors in the same irreducible
representation can be orthogonal; equivalence by itself does not imply this pole. -/
theorem cuspPair_simplePole_iff {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (f h : squareIntegrableCusp μ) (hf : HasQuotientHeightMoments μ f.val.val)
    (hh : HasQuotientHeightMoments μ h.val.val) :
    meromorphicOrderAt (globalRankinSelberg Φ 1
      (GlobalRapidInput.ofCusp μ f hf) (GlobalRapidInput.ofCusp μ h hh)) 1 = (-1 : ℤ) ↔
      vecFourier (Fin n) K Φ 0 ≠ 0 ∧ ⟪cuspToL2 μ h, cuspToL2 μ f⟫_ℂ ≠ 0 := by
  let C : ℂ := (((Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)) / n : ℝ) : ℂ)
  have hC : C ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    apply div_ne_zero _ (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn))
    exact (ideleShell_measure_pos_and_lt_top (one_lt_mirabolicBaseIdele_moduleCharacter K)).2.2.ne'
  let J := globalRankinSelberg Φ 1 (GlobalRapidInput.ofCusp μ f hf) (GlobalRapidInput.ofCusp μ h hh)
  have hNF : MeromorphicNFAt J 1 := globalRankinSelberg_meromorphicNFOn _ 1 _ _ (Set.mem_univ _)
  have hlim : Tendsto (fun s : ℂ => (s-1)*J s) (𝓝[≠] 1)
      (𝓝 (C * vecFourier (Fin n) K Φ 0 * ⟪cuspToL2 μ h, cuspToL2 μ f⟫_ℂ)) :=
    cuspPair_residue_at_one hn hΦ f h hf hh
  constructor
  · intro hp
    have hc : C * vecFourier (Fin n) K Φ 0 * ⟪cuspToL2 μ h, cuspToL2 μ f⟫_ℂ ≠ 0 := by
      intro hz
      rw [hz] at hlim
      have hnonneg := hNF.meromorphicOrderAt_nonneg_iff_analyticAt.mpr
        (analyticAt_of_zero_residue hNF hlim)
      change meromorphicOrderAt J 1 = (-1 : ℤ) at hp
      rw [hp] at hnonneg
      exact (by decide : ¬ (0 : ℤ) ≤ -1) (WithTop.coe_le_coe.mp hnonneg)
    exact ⟨fun hz => hc (by rw [hz,mul_zero,zero_mul]), fun hz => hc (by rw [hz,mul_zero])⟩
  · rintro ⟨hv, hi⟩
    exact order_eq_neg_one_of_nonzero_residue hNF.meromorphicAt (mul_ne_zero (mul_ne_zero hC hv) hi) hlim

/-- The sharp classical criterion in its ordinary, pointwise rapidly decreasing
form: a pole is present exactly when neither the test nor the actual Petersson
pairing annihilates its residue. No weighted integral estimates are assumed. -/
theorem cuspPair_simplePole_iff_of_pointwise_decay {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (f h : squareIntegrableCusp μ)
    (fL1 : IntegrableOn (fun g : normOneGL n K => f.val.val g.val)
      (exactDomain (rationalNormOneGL n K).range) μ)
    (hL1 : IntegrableOn (fun g : normOneGL n K => h.val.val g.val)
      (exactDomain (rationalNormOneGL n K).range) μ)
    (df : ∀ N : ℕ, ∃ C : ℝ, ∀ g : normOneGL n K, ‖f.val.val g.val‖ * (quotientGLHeight g.val)^N ≤ C)
    (dh : ∀ N : ℕ, ∃ C : ℝ, ∀ g : normOneGL n K, ‖h.val.val g.val‖ * (quotientGLHeight g.val)^N ≤ C) :
    meromorphicOrderAt (globalRankinSelberg Φ 1 (GlobalRapidInput.ofPointwiseRapidCusp μ f fL1 df)
      (GlobalRapidInput.ofPointwiseRapidCusp μ h hL1 dh)) 1 = (-1 : ℤ) ↔
      vecFourier (Fin n) K Φ 0 ≠ 0 ∧ ⟪cuspToL2 μ h, cuspToL2 μ f⟫_ℂ ≠ 0 :=
  cuspPair_simplePole_iff hn hΦ f h _ _

/-- On a compact genuine quotient *every* pair of square-integrable cusp forms
is covered, with no auxiliary height moments or pointwise rapid-decay hypotheses. -/
theorem cuspPair_simplePole_iff_of_compact_quotient {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure]
    [CompactSpace (normOneAutomorphicQuotient n K)]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (f h : squareIntegrableCusp μ) :
    meromorphicOrderAt (globalRankinSelberg Φ 1 (GlobalRapidInput.ofCompactQuotientCusp μ f)
      (GlobalRapidInput.ofCompactQuotientCusp μ h)) 1 = (-1 : ℤ) ↔
      vecFourier (Fin n) K Φ 0 ≠ 0 ∧ ⟪cuspToL2 μ h, cuspToL2 μ f⟫_ℂ ≠ 0 :=
  cuspPair_simplePole_iff hn hΦ f h _ _

/-- In particular, for a genuine nonzero Petersson vector with all canonical height
moments, the diagonal mirabolic Rankin--Selberg integral has a simple pole at one. -/
theorem cuspPair_self_simplePole {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure]
    (f : squareIntegrableCusp μ) (hm : HasQuotientHeightMoments μ f.val.val)
    (hne : cuspToL2 μ f ≠ 0) :
    meromorphicOrderAt (globalRankinSelberg (standardVectorTest n K).eval 1
      (GlobalRapidInput.ofCusp μ f hm) (GlobalRapidInput.ofCusp μ f hm)) 1 = (-1 : ℤ) := by
  apply (cuspPair_simplePole_iff hn (standardVectorTest_mem_schwartzBruhat n K) f f hm hm).mpr
  exact ⟨by rw [vecFourier_standardVectorTest_zero]; exact one_ne_zero, inner_self_ne_zero.mpr hne⟩

/-- An actual nonzero cusp form, rather than a nonzero chosen quotient representative,
suffices when the split-central character is fixed. Its modulus need not be trivial. -/
theorem cuspPair_self_simplePole_of_central_character {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure]
    (f : squareIntegrableCusp μ) (hm : HasQuotientHeightMoments μ f.val.val)
    (hf : f ≠ 0) (ω : ℝ → ℂ)
    (hω : ∀ g t, f.val.val (g * splitCenter (K := K) n t) = ω t * f.val.val g) :
    meromorphicOrderAt (globalRankinSelberg (standardVectorTest n K).eval 1
      (GlobalRapidInput.ofCusp μ f hm) (GlobalRapidInput.ofCusp μ f hm)) 1 = (-1 : ℤ) := by
  apply cuspPair_self_simplePole hn f hm
  intro hz
  apply hf
  apply cuspToL2_faithful_on_central_character μ (by omega) ω f 0 hω
  · intro g t
    change (0 : ℂ) = ω t * 0
    simp
  · simpa only [map_zero] using hz

/-- Global orthogonality implies entirety on all of `ℂ`: whenever `⟨φ₁, φ₂⟩_{G¹} = 0`, both the
`s = 1` residue and (via `globalRankinSelberg_functional_equation` + `normOneInner_contragredient`)
the `s = 0` residue vanish, so `globalRankinSelberg Φ 1 φ₁ φ₂` is analytic at every `s ∈ ℂ`. -/
theorem entire_globalRankinSelberg_of_inner_zero
    {n : ℕ} {K : Type*} [Field K] [NumberField K] (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure]
    (φ₁ φ₂ : GlobalRapidInput μ)
    (hinner : normOneInner φ₁ φ₂ = 0) (s : ℂ) :
    AnalyticAt ℂ (globalRankinSelberg Φ 1 φ₁ φ₂) s := by
  have han1_for : ∀ {Ψ : (Fin n → Adele K) → ℂ} (hΨ : Ψ ∈ SchwartzBruhat (Fin n) K)
      (ψ₁ ψ₂ : GlobalRapidInput μ),
      normOneInner ψ₁ ψ₂ = 0 → AnalyticAt ℂ (globalRankinSelberg Ψ 1 ψ₁ ψ₂) 1 := by
    intro Ψ hΨ ψ₁ ψ₂ h0
    have htend := globalRankinSelberg_residue_tendsto_at_one hn hΨ ψ₁ ψ₂
    rw [h0, mul_zero] at htend
    exact analyticAt_of_zero_residue
      (globalRankinSelberg_meromorphicNFOn Ψ 1 ψ₁ ψ₂ (Set.mem_univ 1)) htend
  by_cases hs1 : s = 1
  · subst hs1
    exact han1_for hΦ φ₁ φ₂ hinner
  · by_cases hs0 : s = 0
    · subst hs0
      have hfe : globalRankinSelberg Φ 1 φ₁ φ₂ =
          fun z : ℂ => globalRankinSelberg (vecFourier (Fin n) K Φ) 1
            φ₁.contragredient φ₂.contragredient (1 - z) :=
        funext fun z => by simpa only [inv_one] using globalRankinSelberg_functional_equation hn hΦ 1 φ₁ φ₂ z
      rw [hfe]
      have hinner_cg : normOneInner φ₁.contragredient φ₂.contragredient = 0 := by
        rw [normOneInner_contragredient, hinner]
      have han_dual := han1_for (vecFourier_mem hΦ)
        φ₁.contragredient φ₂.contragredient hinner_cg
      have h10 : (1 : ℂ) - 0 = 1 := by norm_num
      rw [← h10] at han_dual
      exact han_dual.comp (analyticAt_const.sub analyticAt_id)
    · exact analyticAt_globalRankinSelberg hn hΦ 1 φ₁ φ₂ (fun _ => ⟨hs0,hs1⟩)

/-- When the two genuine Petersson vectors are orthogonal the pairing integral is entire,
not merely regular at one. -/
theorem cuspPair_entire_of_orthogonal {n : ℕ} {K : Type*} [Field K] [NumberField K]
    (hn : 1 ≤ n) {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure]
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    (f h : squareIntegrableCusp μ) (hf : HasQuotientHeightMoments μ f.val.val)
    (hh : HasQuotientHeightMoments μ h.val.val) (ho : ⟪cuspToL2 μ h, cuspToL2 μ f⟫_ℂ = 0)
    (s : ℂ) : AnalyticAt ℂ (globalRankinSelberg Φ 1
      (GlobalRapidInput.ofCusp μ f hf) (GlobalRapidInput.ofCusp μ h hh)) s := by
  apply entire_globalRankinSelberg_of_inner_zero hn hΦ _ _ _ s
  rwa [normOneInner_ofCusp]

end TruthMines.Core.NumberTheory.Automorphic.Global
