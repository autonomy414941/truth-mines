/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.PairingContinuation
public import TruthMines.Core.Analysis.Meromorphic.SimplePoleCriterion
import Mathlib.Topology.UrysohnsLemma

/-! # Both residues of the global integral and removable orthogonal pairs -/

@[expose] public section
noncomputable section
set_option autoImplicit false

open TruthMines.Core.Analysis.Meromorphic
open scoped InnerProductSpace ComplexConjugate
open Filter Topology MeasureTheory MeasureTheory.Measure Set Matrix NumberField
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical BigOperators NNReal ENNReal Pointwise RestrictedProduct

open TruthMines.Core.MeasureTheory.DiscreteQuotient TruthMines.Core.MeasureTheory.InverseCoset

namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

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


/-- The residue at the opposite boundary point. Its minus sign is the derivative
of the functional-equation involution, and the original test is evaluated at zero. -/
theorem globalRankinSelberg_residue_tendsto_at_zero
    {n : ℕ} {K : Type*} [Field K] [NumberField K] (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (f h : GlobalRapidInput μ) :
    Tendsto (fun s : ℂ => s * globalRankinSelberg Φ 1 f h s) (𝓝[≠] (0 : ℂ))
      (𝓝 (-((((Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)) / n : ℝ) : ℂ) *
        Φ 0 * normOneInner f h))) := by
  have hsub : Tendsto (fun s : ℂ => 1-s) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (1 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hc : Continuous (fun z : ℂ => 1-z) := continuous_const.sub continuous_id
      simpa only [sub_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · exact eventually_nhdsWithin_iff.mpr (.of_forall fun z hz => by simpa using hz)
  have hl := ((globalRankinSelberg_residue_tendsto_at_one hn (vecFourier_mem hΦ)
    f.contragredient h.contragredient).comp hsub).neg
  rw [vecFourier_inversion hΦ,normOneInner_contragredient] at hl
  simp only [neg_zero] at hl
  refine hl.congr' (.of_forall fun z => ?_)
  simp only [Function.comp_apply]
  rw [globalRankinSelberg_functional_equation hn hΦ 1 f h z,inv_one]
  ring

private theorem residueConstant_ne (K : Type*) [Field K] [NumberField K] {n : ℕ} (hn : 1 ≤ n) :
    ((((Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)) / n : ℝ) : ℂ)) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (div_ne_zero
    (ideleShell_measure_pos_and_lt_top (one_lt_mirabolicBaseIdele_moduleCharacter K)).2.2.ne'
    (by exact_mod_cast (Nat.one_le_iff_ne_zero.mp hn)))

/-- Sharp pole detection at both boundary points for rapidly decreasing automorphic
inputs. At one the Fourier transform of the test occurs, whereas at zero it is
the test itself. This is a statement about the actual meromorphic pairing. -/
theorem globalRankinSelberg_simplePoles_iff
    {n : ℕ} {K : Type*} [Field K] [NumberField K] (hn : 1 ≤ n)
    {Φ : (Fin n → Adele K) → ℂ} (hΦ : Φ ∈ SchwartzBruhat (Fin n) K)
    {μ : Measure (normOneGL n K)} [μ.IsHaarMeasure] (f h : GlobalRapidInput μ) :
    (meromorphicOrderAt (globalRankinSelberg Φ 1 f h) 1 = (-1 : ℤ) ↔
      vecFourier (Fin n) K Φ 0 ≠ 0 ∧ normOneInner f h ≠ 0) ∧
    (meromorphicOrderAt (globalRankinSelberg Φ 1 f h) 0 = (-1 : ℤ) ↔
      Φ 0 ≠ 0 ∧ normOneInner f h ≠ 0) := by
  have h₁ := globalRankinSelberg_residue_tendsto_at_one hn hΦ f h
  have h₀ := globalRankinSelberg_residue_tendsto_at_zero hn hΦ f h
  have h₀' := order_eq_neg_one_iff_residue_ne_zero
    (globalRankinSelberg_meromorphicNFOn Φ 1 f h (Set.mem_univ (0 : ℂ)))
    (by simpa only [sub_zero] using h₀)
  have h₁' := order_eq_neg_one_iff_residue_ne_zero
    (globalRankinSelberg_meromorphicNFOn Φ 1 f h (Set.mem_univ (1 : ℂ))) h₁
  simp only [mul_ne_zero_iff] at h₁'
  simp only [neg_ne_zero,mul_ne_zero_iff] at h₀'
  have simplifyC (a b : Prop) :
      ((((((Idele.classSlice K).real (ideleShell (mirabolicBaseIdele K)) / n : ℝ) : ℂ) ≠ 0) ∧ a) ∧ b) ↔ a ∧ b :=
    ⟨fun h => ⟨h.1.2,h.2⟩, fun h => ⟨⟨residueConstant_ne K hn,h.1⟩,h.2⟩⟩
  exact ⟨h₁'.trans (simplifyC _ _), h₀'.trans (simplifyC _ _)⟩

/-- Every positive rank and number field admit a genuine nonzero analytic input.
The quotient is not assumed compact, and the witness is not asserted cuspidal. -/
private theorem exists_globalRapidInput_nondegenerate (hn : 0 < n) (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure] :
    ∃ f : GlobalRapidInput μ, f.toFun 1 = 1 ∧ normOneInner f f ≠ 0 := by
  let q := inverseCoset (rationalNormOneGL n K).range (1 : normOneGL n K)
  obtain ⟨F,h1,_,hK,_⟩ := exists_continuous_one_zero_of_isCompact
    (s := {q}) (t := ∅) isCompact_singleton isClosed_empty (disjoint_empty _)
  let G : C(normOneAutomorphicQuotient n K, ℂ) := ⟨fun x => (F x : ℂ),Complex.continuous_ofReal.comp F.continuous⟩
  have hs : HasCompactSupport G := HasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) hK (by simp)
  have hG : G q = 1 := by change (F q : ℂ) = 1; simp [h1 (mem_singleton q)]
  refine ⟨GlobalRapidInput.ofQuotientTest hn μ G hs,?_,?_⟩
  · change (GlobalRapidInput.ofQuotientTest hn μ G hs).toFun (1 : normOneGL n K).val = 1
    rw [GlobalRapidInput.ofQuotientTest_apply]
    exact hG
  · rw [normOneInner_ofQuotientTest,Complex.ofReal_ne_zero]
    apply ne_of_gt
    have hk2 : HasCompactSupport (fun x : normOneAutomorphicQuotient n K => ‖G x‖ ^ 2) :=
      HasCompactSupport.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) hs (by simp)
    have hq2 : ‖G q‖ ^ 2 ≠ 0 := by rw [hG]; norm_num
    exact Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (μ := normOneAutomorphicMeasure n μ) (f := fun x => ‖G x‖ ^ 2)
      (G.continuous.norm.pow 2) hk2 (fun x => sq_nonneg _) hq2

/-- Nonvacuity at every positive rank over every number field, without any
finite-volume, compact-quotient or cuspidality assumption. A genuine compactly
supported quotient test gives a pole for the standard Schwartz–Bruhat test at one
and for its Fourier transform at zero. These two assertions are linked by the
functional equation; this does not construct a cuspidal representation. -/
theorem exists_globalRankinSelberg_simple_poles (hn : 1 ≤ n) (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure] :
    ∃ f : GlobalRapidInput μ, f.toFun 1 = 1 ∧
      meromorphicOrderAt (globalRankinSelberg (standardVectorTest n K).eval 1 f f) 1 = (-1 : ℤ) ∧
      meromorphicOrderAt (globalRankinSelberg (vecFourier (Fin n) K (standardVectorTest n K).eval)
        1 f f) 0 = (-1 : ℤ) := by
  obtain ⟨f,hf,hi⟩ := exists_globalRapidInput_nondegenerate hn μ
  have hΦ := standardVectorTest_mem_schwartzBruhat n K
  have htest : vecFourier (Fin n) K (standardVectorTest n K).eval 0 ≠ 0 := by
    rw [vecFourier_standardVectorTest_zero]; exact one_ne_zero
  exact ⟨f,hf,(globalRankinSelberg_simplePoles_iff hn hΦ f f).1.mpr ⟨htest,hi⟩,
    (globalRankinSelberg_simplePoles_iff hn (vecFourier_mem hΦ) f f).2.mpr ⟨htest,hi⟩⟩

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
  simpa only [normOneInner_ofCusp] using (globalRankinSelberg_simplePoles_iff hn hΦ
    (GlobalRapidInput.ofCusp μ f hf) (GlobalRapidInput.ofCusp μ h hh)).1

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
  by_cases hs1 : s = 1
  · subst s
    apply analyticAt_of_zero_residue (globalRankinSelberg_meromorphicNFOn Φ 1 φ₁ φ₂ (Set.mem_univ _))
    simpa only [hinner,mul_zero] using globalRankinSelberg_residue_tendsto_at_one hn hΦ φ₁ φ₂
  by_cases hs0 : s = 0
  · subst s
    apply analyticAt_of_zero_residue (globalRankinSelberg_meromorphicNFOn Φ 1 φ₁ φ₂ (Set.mem_univ _))
    simpa only [sub_zero,hinner,mul_zero,neg_zero] using globalRankinSelberg_residue_tendsto_at_zero hn hΦ φ₁ φ₂
  exact analyticAt_globalRankinSelberg hn hΦ 1 φ₁ φ₂ (fun _ => ⟨hs0,hs1⟩)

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
