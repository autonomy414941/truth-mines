/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CompactRowEulerData
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.ExceptionalMellin
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.CuspidalCompactMirabolicTests
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.IntrinsicWhittakerEuler

/-! # Meromorphic continuation of the genuine equal-rank partial L-function

Jacquet--Shalika, *On Euler products and the classification of
automorphic representations II*, Proposition 3.6, pp. 802--804,
for the integral and residue setup; Remark 3.8, p. 804, for global meromorphy.
The actual Eulerian integral with compact mirabolic tests supplies
an entire numerator and an exceptional Mellin factor nonzero at one.
No unproved analytic continuation of the partial Euler product enters
the assumptions.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 240000
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.RankinSelberg
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open scoped Classical ENNReal BoundedContinuousFunction Matrix Matrix.Norms.Operator
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "G₁" => normOneGL (n+1) K
local notation "G" => AdelicGL (n+1) K
local notation "σ" => (((n+1)+(n+1)*(n+1)+1 : ℕ):ℝ)
variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)
local notation "B₁" => boundedConstituent χ₁ μ S₁
local notation "B₂" => boundedConstituent χ₂ μ S₂
local notation "π₁" => cuspidalSummandAction μ χ₁ S₁ hS₁
local notation "π₂" => cuspidalSummandAction μ χ₂ S₂ hS₂
variable {F : Finset (FinPlace K)}
local notation "I" => {v : FinPlace K//v∉F}
variable (μC : Measure (GeneralLinearGroup (Fin (n+1)) ℂ)) [μC.IsHaarMeasure]
variable (a b : FinPlace K→SatakeParameter (n+1))
/-- The actual partial Rankin--Selberg meromorphic continuation.
Its values in the guaranteed conservative half-plane
`Re s > 2σ+1`, where `σ=N+N²+1` and `N=n+1` is the rank, are
fixed (this is not the natural abscissa of convergence). Additionally,
all real points except the possible 0 and 1 singularities are regular. -/
structure IntrinsicPartialRS (F : Finset (FinPlace K))
    (a b : FinPlace K→SatakeParameter (n+1)) where
  value : ℂ→ℂ
  nf : MeromorphicNFOn value univ
  agrees : ∀ s,2*σ+1<s.re→value s=partialRankinSelbergL F a (fun v=>(b v).reciprocal) s
  regularReal : ∀ r : ℝ,r ≠ 0 → r ≠ 1 → AnalyticAt ℂ value (r:ℂ)

private theorem partialL_analyticAt
    (ha : ∀ v : I,IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₁) π₁ v.val (a v.val))
    (hb : ∀ v : I,IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₂) π₂ v.val (b v.val))
    (s : ℂ) (hs : 2*σ+1<s.re) :
    AnalyticAt ℂ (partialRankinSelbergL F a (fun v=>(b v).reciprocal)) s := by
  have hu₁ := closedAction_unitary (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁ hS₁
    (cuspHilbertAction_unitary μ (Nat.succ_pos n) χ₁)
  have hu₂ := closedAction_unitary (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂ hS₂
    (cuspHilbertAction_unitary μ (Nat.succ_pos n) χ₂)
  apply partialRankinSelbergL_analyticAt F a (fun v=>(b v).reciprocal) (σ₀:=σ) (τ₀:=σ)
  · intro v hv z hz
    simpa only [Real.rpow_natCast] using (ha ⟨v,hv⟩).eigenvalue_growth hu₁ hz
  · intro v hv z hz
    rw [←(hb ⟨v,hv⟩).conj_eq_reciprocal hu₂] at hz
    change z∈((b v).eigenvalues.map (Units.map (starRingEnd ℂ).toMonoidHom)) at hz
    obtain ⟨z₀,hz₀,rfl⟩ := Multiset.mem_map.mp hz
    change ‖star (z₀:ℂ)‖≤_
    rw [norm_star]
    simpa only [Real.rpow_natCast] using (hb ⟨v,hv⟩).eigenvalue_growth hu₂ hz₀
  · linarith

private theorem normalContinuation_of_identity (threshold : ℝ)
    (L E : ℂ→ℂ) (C : ℂ) (hC : C≠0) (hE : ∀ s,AnalyticAt ℂ E s) (hE1 : E 1≠0)
    (P : ℂ→ℂ) (hP : MeromorphicOn P univ)
    (hLa : ∀ s,threshold<s.re→AnalyticAt ℂ L s)
    (hEq : ∀ s,threshold<s.re→P s=C*(E s*L s)) :
    ∃ M : ℂ→ℂ,MeromorphicNFOn M univ ∧
      (∀ s,threshold<s.re→M s=L s) ∧
      (∀ s,M=ᶠ[𝓝[≠] s] fun z=>P z/(C*E z)) := by
  let Q (s : ℂ) := P s/(C*E s)
  have hQ : MeromorphicOn Q univ := hP.div
    (fun s _=>(analyticAt_const.mul (hE s)).meromorphicAt)
  let M := toMeromorphicNFOn Q univ
  have hM : MeromorphicNFOn M univ := meromorphicNFOn_toMeromorphicNFOn _ _
  refine ⟨M,hM,?_,fun s=>hQ.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ s)⟩
  intro s hs
  have hEn : ∀ᶠ z in 𝓝[≠] s,E z≠0 := by
    have h := (show AnalyticOnNhd ℂ E univ from fun z _=>hE z).preimage_zero_mem_codiscrete hE1
    exact (nhdsNE_le_codiscrete s) h
  have hright : ∀ᶠ z in 𝓝[≠] s,threshold<z.re := eventually_nhdsWithin_of_eventually_nhds
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs)
  have hQL : Q=ᶠ[𝓝[≠] s] L := by
    filter_upwards [hEn,hright] with z hz hz'
    unfold Q
    rw [hEq z hz',←mul_assoc,mul_div_cancel_left₀ _ (mul_ne_zero hC hz)]
  have hML := (hQ.toMeromorphicNFOn_eq_self_on_nhdsNE (mem_univ s)).trans hQL
  exact (((hM (mem_univ s)).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    (hLa s hs).meromorphicNFAt).mp hML).eq_of_nhds

private theorem commonContinuation {T : Type*}
    (threshold : ℝ) (L E : ℂ→ℂ) (C : ℂ) (hC : C≠0)
    (hE : ∀ s,AnalyticAt ℂ E s) (hEr : ∀ r : ℝ,E (r:ℂ)≠0)
    (P : T→ℂ→ℂ) (ok : T→Prop) (t : T) (ht : ok t)
    (hP : ∀ u,MeromorphicOn (P u) univ)
    (hLa : ∀ s,threshold<s.re→AnalyticAt ℂ L s)
    (hEq : ∀ u,ok u→∀ s,threshold<s.re→P u s=C*(E s*L s))
    (good : ℝ→Prop)
    (hGood : ∀ r,good r→∃ u,ok u ∧ AnalyticAt ℂ (P u) (r:ℂ)) :
    ∃ M : ℂ→ℂ,MeromorphicNFOn M univ ∧
      (∀ s,threshold<s.re→M s=L s) ∧
      (∀ s,M=ᶠ[𝓝[≠] s] fun z=>P t z/(C*E z)) ∧
      ∀ r,good r→AnalyticAt ℂ M (r:ℂ) := by
  have hE1 : E 1≠0 := by simpa using hEr 1
  have hCont (u : T) (hu : ok u) :=
    normalContinuation_of_identity threshold L E C hC hE hE1 (P u) (hP u) hLa (hEq u hu)
  obtain ⟨M,hM,hML,hg⟩ := hCont t ht
  refine ⟨M,hM,hML,hg,fun r hr=>?_⟩
  obtain ⟨u,hu,hPa⟩ := hGood r hr
  obtain ⟨N,hN,hNL,hNg⟩ := hCont u hu
  let z : ℂ := ((threshold+1:ℝ):ℂ)
  have hz : threshold<z.re := by simp [z]
  have heq : M=ᶠ[𝓝[≠] z] N := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hz)] with s hs
    rw [hML s hs,hNL s hs]
  rw [Thesis.meroNF_ext hM hN heq]
  have hQa := hPa.div (analyticAt_const.mul (hE _)) (mul_ne_zero hC (hEr r))
  exact hQa.congr (((hN (mem_univ (r:ℂ))).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
    hQa.meromorphicNFAt).mp (hNg _)).symm

/-- The normalized meromorphic continuation of the genuine partial
Euler product, analytic at every real point outside the two
possible trivial-character singularities. -/
theorem CompactRowEulerData.exists_meromorphic_partialL
    (ω : CFT.Hecke K)
    (J : CompactRowEulerData μ μC χ₁ χ₂ S₁ S₂ hS₁ hS₂ F a b ω)
    (ha : ∀ v : I,IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₁) π₁ v.val (a v.val))
    (hb : ∀ v : I,IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₂) π₂ v.val (b v.val))
    (t : Idele K) (ht : Idele.moduleCharacter t≠1) :
    ∃ M : ℂ→ℂ,MeromorphicNFOn M univ ∧
      (∀ s,2*σ+1<s.re→M s=partialRankinSelbergL F a (fun v=>(b v).reciprocal) s) ∧
      (∀ s,M=ᶠ[𝓝[≠] s] fun z=>J.family.globalRaw μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ ω t z/
        ((J.scale.toReal:ℂ)*J.family.exceptionalMellin μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ μC z)) ∧
      (∀ s,AnalyticAt ℂ (J.family.exceptionalMellin μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ μC) s) ∧
      J.family.exceptionalMellin μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ μC 1≠0 ∧
      (∀ r : ℝ,(ω = 1 → r ≠ 0 ∧ r ≠ 1) → AnalyticAt ℂ M (r:ℂ)) := by
  let E := J.family.exceptionalMellin μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ μC
  let P (u : Idele K) := J.family.globalRaw μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ ω u
  let L := partialRankinSelbergL F a (fun v=>(b v).reciprocal)
  choose φ hφc hφ₁ hφ₂ using J.common_test
  obtain ⟨hE,hEp⟩ := J.family.exceptionalMellin_analytic_positive μ χ₁ χ₂ S₁ S₂ hS₁ hS₂
    μC J.dx_good φ hφ₁ hφ₂ hφc J.f_normalized J.g_normalized
  have hEr (r : ℝ) : E (r:ℂ)≠0 := by
    obtain ⟨x,hx,he⟩ := hEp r
    change J.family.exceptionalMellin μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ μC (r:ℂ)≠0
    rw [he]
    exact Complex.ofReal_ne_zero.mpr hx.ne'
  have hC0 : (J.scale.toReal:ℂ)≠0 :=
    Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨J.scale_ne_zero,J.scale_finite.ne⟩)
  have hP (u : Idele K) : MeromorphicOn (P u) univ := by
    have hNum : MeromorphicOn (J.family.globalNum μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ ω u) univ :=
      fun s _=>(J.family.analyticAt_globalNum μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ ω u s).meromorphicAt
    exact hNum.div (fun s _=>(analyticAt_mirabolicDenom (n+1) ω u s).meromorphicAt)
  have hGood (r : ℝ) (hr : ω = 1 → r ≠ 0 ∧ r ≠ 1) :
      ∃ u : Idele K,Idele.moduleCharacter u≠1 ∧ AnalyticAt ℂ (P u) (r:ℂ) := by
    obtain ⟨u,hu,hdr⟩ := exists_mirabolicDenom_ne (n:=n+1) (by omega) ω (r:ℂ)
      (fun h=>⟨by exact_mod_cast ((hr h).1),by exact_mod_cast ((hr h).2)⟩)
    exact ⟨u,hu,(J.family.analyticAt_globalNum μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ ω u _).div
      (analyticAt_mirabolicDenom (n+1) ω u _) hdr⟩
  obtain ⟨M,hM,hML,hg,hReal⟩ := commonContinuation (2*σ+1) L E (J.scale.toReal:ℂ)
    hC0 hE hEr P (fun u=>Idele.moduleCharacter u≠1) t ht hP
    (partialL_analyticAt μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ a b ha hb)
    (fun u hu s hs=>by simpa only [Complex.real_smul] using J.identity u hu s hs)
    (fun r=>ω = 1 → r ≠ 0 ∧ r ≠ 1) hGood
  exact ⟨M,hM,hML,hg,hE,by simpa using hEr 1,hReal⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
end
