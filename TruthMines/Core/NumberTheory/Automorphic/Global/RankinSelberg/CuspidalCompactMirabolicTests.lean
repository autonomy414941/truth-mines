/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.RapidMirabolicSystem

/-! # Simultaneous rapid cuspidal Whittaker tests for Rankin–Selberg

This realizes a genuine pair of Petersson cuspidal constituents with
intrinsic spherical Whittaker factors at all good finite places and
common compact mirabolic tests at every exceptional place. The
construction preserves rapid decay and the full Archimedean smooth
action in each height norm.

Classical ingredients: Jacquet–Shalika, *On Euler Products and the
Classification of Automorphic Forms II*, §1(1.2) (p. 780), the
Archimedean row-Fourier construction (pp. 787–788), and the choice of
global and local tests in the proof of Proposition 3.6 (pp. 802–804).
This module does not assert the pole or analytic continuation of
the partial Euler product.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.MeasureTheory.DiscreteQuotient TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.NumberTheory.Automorphic.Spherical
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.Whittaker.Spherical
open scoped Classical ENNReal BoundedContinuousFunction Matrix Matrix.Norms.Operator
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)

set_option maxHeartbeats 600000 in
/-- Any actual rapid representative gives all the existing quotient
height moments. This is the bridge to the already adopted global
Rankin–Selberg continuation and unfolding interfaces. -/
theorem IsRapidBoundedCusp.hasQuotientHeightMoments
    (χ : Multiplicative ℝ→*Circle) (S : ClosedSubmodule ℂ (cuspHilbert μ))
    (f : boundedConstituent χ μ S) (hf : IsRapidBoundedCusp μ χ S f) :
    HasQuotientHeightMoments μ f.val.val := by
  apply hasQuotientHeightMoments_of_pointwise_decay μ _ (f.val.val.continuous.comp continuous_subtype_val)
  · let F := boundedCuspToSquareCusp μ f.val
    have hL := MemLp.integrable (by norm_num) F.property
    change Integrable (descentCusp F.val) ((μ.restrict (exactDomain (rationalNormOneGL (n+1) K).range)).map
      (inverseCoset (rationalNormOneGL (n+1) K).range)) at hL
    have hI := (integrable_map_measure (continuous_descentCusp F.val).aestronglyMeasurable
      (measurable_inverseCoset (rationalNormOneGL (n+1) K).range).aemeasurable).mp hL
    have he : (fun g : normOneGL (n+1) K=>F.val.val g.val)=
        (fun g : normOneGL (n+1) K=>f.val.val g.val) := by
      funext g
      rfl
    simpa only [IntegrableOn,Function.comp_def,descentCusp_inverseCoset,he] using hI
  · intro N
    obtain ⟨C,hC,hbound⟩ := hf (((n+1)*(n+1))*N)
    refine ⟨C,fun g=>?_⟩
    have hb := hbound g
    rw [norm_weightedCuspEval] at hb
    calc
      _ ≤ ‖f.val.val g.val‖ * (multiplicativeQuotientHeight g.val^((n+1)*(n+1)))^N :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (quotientGLHeight_pos g.val).le
          (quotientGLHeight_le_multiplicative _) _) (norm_nonneg _)
      _ = _ * ‖f.val.val g.val‖ := by rw [←pow_mul,mul_comm]
      _ ≤ C := hb

set_option maxHeartbeats 1900000 in
/-- Simultaneous actual cuspidal Whittaker realization of compact
exceptional tests, with intrinsic unramified factors, arbitrary
additional finite exclusions, and the same vectors smooth and rapid
in all weighted graph norms. The pair consists of genuine bounded
representatives of the specified irreducible Petersson constituents. -/
theorem cuspidalConstituents_exists_compact_mirabolic_tests_on_cofinal
    (hχ₁ : Continuous fun t : ℝ=>χ₁ (Multiplicative.ofAdd t))
    (hχ₂ : Continuous fun t : ℝ=>χ₂ (Multiplicative.ofAdd t))
    (hmin₁ : ∀ A : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) A→A≤S₁→A≠⊥→A=S₁)
    (hmin₂ : ∀ A : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) A→A≤S₂→A≠⊥→A=S₂)
    (hS₁₀ : S₁≠⊥) (hS₂₀ : S₂≠⊥) (F₀ : Finset (FinPlace K)) :
    ∃ F₁ : Finset (FinPlace K),F₀⊆F₁ ∧
      ∀ F : Finset (FinPlace K),F₁⊆F →
      ∃ (α β : (v : {v : FinPlace K // v∉F})→Fin (n+1)→ℂˣ)
        (U V : (v : {v : FinPlace K // v∉F})→FinitePlaceGL (n+1) v.val→ℂ),
        (∀ v,IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₁)
            (cuspidalSummandAction μ χ₁ S₁ hS₁) v.val (SatakeParameter.ofInducingValues (α v)) ∧
          IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₂)
            (cuspidalSummandAction μ χ₂ S₂ hS₂) v.val (SatakeParameter.ofInducingValues (β v)) ∧
          IsConductorZero v.val (StandardCharacter.standardGenericCharacter (n:=n+1) v.val) ∧
          (Place.fin v.val).dx (Place.fin v.val).subring=1 ∧
          U v 1=1 ∧ V v 1=1 ∧
          IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (U v) ∧
          IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (V v) ∧
          HasMinusculeEigenvalues v.val (α v) (U v) ∧ HasMinusculeEigenvalues v.val (β v) (V v)) ∧
        ∃ f : boundedConstituent χ₁ μ S₁,∃ g : boundedConstituent χ₂ μ S₂,
          IsArchRapidSmooth μ χ₁ S₁ hS₁ f ∧ IsArchRapidSmooth μ χ₂ S₂ hS₂ g ∧
          HasQuotientHeightMoments μ f.val.val ∧ HasQuotientHeightMoments μ g.val.val ∧
          CompactMirabolicSystem μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ {v | v∉F} U V
            (eulerExceptionalBlock F:Set (Place K)) f g := by
  obtain ⟨A,hA,α₀,U₀,hU₀,f,hfr,hf,hf₁⟩ :=
    exists_rapidBoundedConstituent_normalizedFactors μ χ₁ S₁ hS₁ hχ₁ hmin₁ hS₁₀
  obtain ⟨B,hB,β₀,V₀,hV₀,g,hgr,hg,hg₁⟩ :=
    exists_rapidBoundedConstituent_normalizedFactors μ χ₂ S₂ hS₂ hχ₂ hmin₂ hS₂₀
  have hgood : ∀ᶠ v : FinPlace K in cofinite,
      v∈A ∧ v∈B ∧ v∉F₀ ∧ (Place.fin v).dx (Place.fin v).subring=1 := by
    filter_upwards [hA,hB,F₀.eventually_cofinite_notMem,
      Place.eventually_iff_fin.mp (Place.eventually_dx_subring (K:=K))]
      with v ha hb hv hd
    exact ⟨ha,hb,hv,hd⟩
  let hbad := eventually_cofinite.mp hgood
  let F₁ := hbad.toFinset
  have hF₀ : F₀⊆F₁ := fun v hv=>hbad.mem_toFinset.mpr fun h=>h.2.2.1 hv
  refine ⟨F₁,hF₀,?_⟩
  intro F hFF
  let I := {v : FinPlace K // v∉F}
  have hF (v : I) : v.val∈A ∧ v.val∈B ∧ v.val∉F₀ ∧
      (Place.fin v.val).dx (Place.fin v.val).subring=1 := by
    by_contra hn
    exact v.property (hFF (hbad.mem_toFinset.mpr hn))
  let iA (v : I) : A := ⟨v.val,(hF v).1⟩
  let iB (v : I) : B := ⟨v.val,(hF v).2.1⟩
  let α (v : I) := α₀ (iA v)
  let β (v : I) := β₀ (iB v)
  let U (v : I) := U₀ (iA v)
  let V (v : I) := V₀ (iB v)
  have hf' : f∈whittakerFactorClosed μ χ₁ S₁ {v | v∉F} U := by
    apply (mem_whittakerFactorClosed_iff μ χ₁ S₁ _ U f).mpr
    intro v a ha x
    exact (mem_whittakerFactorClosed_iff μ χ₁ S₁ A U₀ f).mp hf (iA v) a ha x
  have hg' : g∈whittakerFactorClosed μ χ₂ S₂ {v | v∉F} V := by
    apply (mem_whittakerFactorClosed_iff μ χ₂ S₂ _ V g).mpr
    intro v a ha x
    exact (mem_whittakerFactorClosed_iff μ χ₂ S₂ B V₀ g).mp hg (iB v) a ha x
  have hsys : CompactMirabolicSystem μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ {v | v∉F} U V ∅ f g :=
    ⟨hf₁,hg₁,hf',hg',(fun _ hv=>(Set.notMem_empty _ hv).elim),
      fun _ hv=>(Set.notMem_empty _ hv).elim⟩
  obtain ⟨y,z,hsyz,hy,hz⟩ := exists_compactMirabolicSystem_all μ χ₁ χ₂ S₁ S₂ hS₁ hS₂
    {v | v∉F} U V F (fun _ hv hn=>hn hv) f g hsys hfr hgr
  refine ⟨α,β,U,V,fun v=>?_,y,z,hy,hz,
    IsRapidBoundedCusp.hasQuotientHeightMoments μ χ₁ S₁ y (IsArchRapidSmooth.rapid μ χ₁ S₁ hS₁ hy),
    IsRapidBoundedCusp.hasQuotientHeightMoments μ χ₂ S₂ z (IsArchRapidSmooth.rapid μ χ₂ S₂ hS₂ hz),hsyz⟩
  exact ⟨(hU₀ (iA v)).1,(hV₀ (iB v)).1,(hU₀ (iA v)).2.1,(hF v).2.2.2,
    (hU₀ (iA v)).2.2.1,(hV₀ (iB v)).2.2.1,(hU₀ (iA v)).2.2.2.1,
    (hV₀ (iB v)).2.2.2.1,(hU₀ (iA v)).2.2.2.2,(hV₀ (iB v)).2.2.2.2⟩

set_option maxHeartbeats 500000 in
/-- The existential common finite exception set follows from the
cofinal result, choosing its first admissible set. -/
theorem cuspidalConstituents_exists_compact_mirabolic_tests
    (hχ₁ : Continuous fun t : ℝ=>χ₁ (Multiplicative.ofAdd t))
    (hχ₂ : Continuous fun t : ℝ=>χ₂ (Multiplicative.ofAdd t))
    (hmin₁ : ∀ A : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) A→A≤S₁→A≠⊥→A=S₁)
    (hmin₂ : ∀ A : ClosedSubmodule ℂ (cuspHilbert μ),
      IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) A→A≤S₂→A≠⊥→A=S₂)
    (hS₁₀ : S₁≠⊥) (hS₂₀ : S₂≠⊥) (F₀ : Finset (FinPlace K)) :
    ∃ F : Finset (FinPlace K),F₀⊆F ∧
      ∃ (α β : (v : {v : FinPlace K // v∉F})→Fin (n+1)→ℂˣ)
        (U V : (v : {v : FinPlace K // v∉F})→FinitePlaceGL (n+1) v.val→ℂ),
        (∀ v,IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₁)
            (cuspidalSummandAction μ χ₁ S₁ hS₁) v.val (SatakeParameter.ofInducingValues (α v)) ∧
          IsAdelicSatakeParameter (K:=K) (n:=n) (E:=S₂)
            (cuspidalSummandAction μ χ₂ S₂ hS₂) v.val (SatakeParameter.ofInducingValues (β v)) ∧
          IsConductorZero v.val (StandardCharacter.standardGenericCharacter (n:=n+1) v.val) ∧
          (Place.fin v.val).dx (Place.fin v.val).subring=1 ∧
          U v 1=1 ∧ V v 1=1 ∧
          IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (U v) ∧
          IsSphericalWhittaker v.val (StandardCharacter.standardGenericCharacter v.val) (V v) ∧
          HasMinusculeEigenvalues v.val (α v) (U v) ∧ HasMinusculeEigenvalues v.val (β v) (V v)) ∧
        ∃ f : boundedConstituent χ₁ μ S₁,∃ g : boundedConstituent χ₂ μ S₂,
          IsArchRapidSmooth μ χ₁ S₁ hS₁ f ∧ IsArchRapidSmooth μ χ₂ S₂ hS₂ g ∧
          HasQuotientHeightMoments μ f.val.val ∧ HasQuotientHeightMoments μ g.val.val ∧
          CompactMirabolicSystem μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ {v | v∉F} U V
            (eulerExceptionalBlock F:Set (Place K)) f g := by
  obtain ⟨F,hF,h⟩ := cuspidalConstituents_exists_compact_mirabolic_tests_on_cofinal
    μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ hχ₁ hχ₂ hmin₁ hmin₂ hS₁₀ hS₂₀ F₀
  exact ⟨F,hF,h F (Finset.Subset.refl _)⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
end
