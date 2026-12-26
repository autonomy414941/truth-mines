/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.CuspConvolution
public import TruthMines.Core.NumberTheory.Automorphic.Global.Reduction.SiegelIntersection
public import TruthMines.Core.NumberTheory.Arith.Thesis.Unfold

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Set MeasureTheory MeasureTheory.Measure NumberField Topology Filter
open scoped Classical BigOperators ENNReal Pointwise
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global
open TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.CompactOpenWeil

namespace TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent

variable {K : Type*} [Field K] [NumberField K] {n : ℕ} (b : Fin n→ℕ) (hb : Monotone b)

local instance (r : Pattern n) : SecondCountableTopology (r.grp (Adele K)) :=
  (homeomorphCoords r K).secondCountableTopology

theorem blockRationalDomain_subset_compact :
    ∃ C : Set ((Pattern.full n).grp (Adele K)),IsCompact C ∧ blockRationalDomain b hb⊆C := by
  obtain ⟨CV,hCV,hv⟩ := fundamentalDomain_subset_compact (K:=K) (Pattern.ofLT b)
  obtain ⟨CW,hCW,hw⟩ := fundamentalDomain_subset_compact (K:=K) (internalPattern b)
  let e := blockRadicalHomeomorph (R:=Adele K) b hb
  exact ⟨e '' (CV×ˢCW),(hCV.prod hCW).image e.continuous,image_mono (prod_mono hv hw)⟩

/-- The true N-integral of the convolution kernel against a cusp function
equals the integral of its maximal-parabolic-corrected periodization,
on the radical-compatible exact rational fundamental domain. -/
theorem cusp_unipotent_unfold_corrected
    {φ : AdelicGL n K→ℂ} (hφ : IsCuspidalAutomorphicFunction φ)
    (hproper : IsProperParabolicBlockFn b)
    {F : (Pattern.full n).grp (Adele K)→ℂ} (hF : Continuous F) (hs : HasCompactSupport F)
    (g : AdelicGL n K) :
    (∫ u,F u*φ (u.val*g) ∂adelicHaar (Pattern.full n) K) =
      ∫ u in blockRationalDomain b hb,
        (unipotentPeriod (Pattern.full n) F u-radicalPeriodAverage b hb F u)*φ (u.val*g)
        ∂adelicHaar (Pattern.full n) K := by
  let N := (Pattern.full n).grp (Adele K)
  let μ := adelicHaar (Pattern.full n) K
  let D := blockRationalDomain (K:=K) b hb
  let J (u : N) := F u*φ (u.val*g)
  have hφc : Continuous (fun u : N=>φ (u.val*g)) :=
    hφ.continuous.comp (continuous_subtype_val.mul continuous_const)
  have hJ : Integrable J μ := (hF.mul hφc).integrable_of_hasCompactSupport hs.mul_right
  have hper := Thesis.unfold_periodize (blockRationalDomain_fundamental (K:=K) b hb)
    (Equiv.refl (rationalSubgroup (Pattern.full n) K)) hJ
  have hpoint (u : N) :
      (∑' γ : rationalSubgroup (Pattern.full n) K,J (γ.val*u)) =
        unipotentPeriod (Pattern.full n) F u*φ (u.val*g) := by
    rw [unipotentPeriod,←tsum_mul_right]
    apply tsum_congr
    intro γ
    obtain ⟨γ₀,hγ₀⟩ := γ.property
    have hγ : γ.val.val=rationalGL n K γ₀.val :=
      (congrArg Subtype.val hγ₀).symm
    change F (γ.val*u)*φ ((γ.val.val*u.val)*g)=_
    rw [hγ,mul_assoc,hφ.left_invariant]
  have hEq : (∫ u in D,unipotentPeriod (Pattern.full n) F u*φ (u.val*g) ∂μ)=∫ u,J u ∂μ := by
    have he := hper.2.1
    change (∫ u in D,∑' γ : rationalSubgroup (Pattern.full n) K,J (γ.val*u) ∂μ)=_ at he
    simp_rw [hpoint] at he
    exact he
  obtain ⟨C,hC,hsub⟩ := blockRationalDomain_subset_compact (K:=K) b hb
  have hA := continuous_radicalPeriodAverage b hb hF hs
  have hP := continuous_unipotentPeriod (Pattern.full n) hF hs
  have hiA : IntegrableOn (fun u : N=>radicalPeriodAverage b hb F u*φ (u.val*g)) D μ :=
    ((hA.mul hφc).continuousOn.integrableOn_compact hC).mono_set hsub
  have hiP : IntegrableOn (fun u : N=>unipotentPeriod (Pattern.full n) F u*φ (u.val*g)) D μ :=
    ((hP.mul hφc).continuousOn.integrableOn_compact hC).mono_set hsub
  have hzero := integral_mul_cusp_vanish b hb hφ hproper g (radicalPeriodAverage b hb F)
    (radicalPeriodAverage_invariant b hb F) hA
  change (∫ u,J u ∂μ)=∫ u in D, (unipotentPeriod (Pattern.full n) F u-radicalPeriodAverage b hb F u)*φ (u.val*g) ∂μ
  simp only [sub_mul]
  rw [integral_sub hiP hiA,hzero,sub_zero,hEq]

end TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent

namespace TruthMines.Core.NumberTheory.Automorphic.Global.Reduction

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- Uniform finite overlap controls a genuine counting-fiber quotient integral. -/
private theorem lintegral_le_overlap
    (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
    {C : Set (normOneGL n K)} (hC : IsCompact C)
    (L : Finset ((rationalNormOneGL n K).range))
    (hL : ∀ δ : (rationalNormOneGL n K).range,∀ g∈C,δ.val*g∈C → δ∈L)
    (f : normOneAutomorphicQuotient n K→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ g in C,f (inverseCoset (rationalNormOneGL n K).range g) ∂μ) ≤
      (L.card:ℝ≥0∞)*∫⁻ q,f q ∂normOneAutomorphicMeasure n μ := by
  let H := (rationalNormOneGL n K).range
  let π := inverseCoset H
  let F : normOneGL n K→ℝ≥0∞ := C.indicator (f ∘ π)
  have hF : Measurable F := (hf.comp (measurable_inverseCoset H)).indicator hC.measurableSet
  have hFbound (q : normOneAutomorphicQuotient n K) :
      leftAverage H Measure.count F q ≤ (L.card:ℝ≥0∞)*f q := by
    obtain ⟨g,rfl⟩ := inverseCoset_surj H q
    rw [leftAverage_projection (H:=H) Measure.count hF,lintegral_count]
    by_cases hExists : ∃ u : H,u.val*g∈C
    · obtain ⟨u₀,hu₀⟩ := hExists
      rw [←(Equiv.mulRight u₀).tsum_eq (fun u : H=>F (u.val*g))]
      change (∑' δ : H,F ((δ*u₀).val*g))≤_
      have hz (δ : H) (hδ : δ∉L) : F ((δ*u₀).val*g)=0 := by
        apply indicator_of_notMem
        intro hδC
        exact hδ (hL δ (u₀.val*g) hu₀ (by
          simpa only [←mul_assoc,Subgroup.coe_mul] using hδC))
      rw [tsum_eq_sum hz]
      calc
        _ ≤ ∑ _δ ∈ L,f (π g) := Finset.sum_le_sum fun δ _=>by
          change F ((δ*u₀).val*g)≤f (π g)
          by_cases hδ : (δ*u₀).val*g∈C
          · change C.indicator (f ∘ π) ((δ*u₀).val*g)≤f (π g)
            rw [indicator_of_mem hδ]
            change f (inverseCoset H ((δ*u₀).val*g))≤f (inverseCoset H g)
            rw [inverseCoset_subgroup_mul H (δ*u₀)]
          · change C.indicator (f ∘ π) ((δ*u₀).val*g)≤f (π g)
            rw [indicator_of_notMem hδ];exact bot_le
        _ = _ := by simp [nsmul_eq_mul,π]
    · have hz (u : H) : F (u.val*g)=0 := indicator_of_notMem (fun h=>hExists ⟨u,h⟩) _
      simp_rw [hz,tsum_zero]
      exact bot_le
  calc
    _ = ∫⁻ g,F g ∂μ := (lintegral_indicator hC.measurableSet (f ∘ π)).symm
    _ = ∫⁻ q,leftAverage H Measure.count F q ∂normOneAutomorphicMeasure n μ :=
      (normOneAutomorphicMeasure_Weil n μ hF).symm
    _ ≤ ∫⁻ q,(L.card:ℝ≥0∞)*f q ∂normOneAutomorphicMeasure n μ :=
      lintegral_mono hFbound
    _ = _ := lintegral_const_mul _ hf

/-- For compact subsets the overlap is finite by actual lattice discreteness. -/
theorem compact_lintegral_multiplicity
    (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
    {C : Set (normOneGL n K)} (hC : IsCompact C) :
    ∃ M : ℕ,∀ f : normOneAutomorphicQuotient n K→ℝ≥0∞,Measurable f →
      (∫⁻ g in C,f (inverseCoset (rationalNormOneGL n K).range g) ∂μ) ≤
        (M:ℝ≥0∞)*∫⁻ q,f q ∂normOneAutomorphicMeasure n μ := by
  let H := (rationalNormOneGL n K).range
  let R : Set H := (Subtype.val : H→normOneGL n K) ⁻¹' (C*C⁻¹)
  have hRc : IsCompact R :=
    (H.isClosed_of_discreteTopology).isClosedEmbedding_subtypeVal.isCompact_preimage (hC.mul hC.inv)
  let hR := hRc.finite_of_discrete
  let L := hR.toFinset
  refine ⟨L.card,fun f hf=>lintegral_le_overlap μ hC L ?_ f hf⟩
  intro δ g hg hδg
  apply hR.mem_toFinset.mpr
  change δ.val∈C*C⁻¹
  exact ⟨δ.val*g,hδg,g⁻¹,by simpa using hg,by simp [mul_assoc]⟩

/-- Finite rational Siegel intersections give a uniform multiplicity bound
for the true counting-fiber quotient measure, independent of a particular
compact slice inside the fixed Siegel set. -/
theorem siegel_lintegral_multiplicity
    (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
    {U : Set ((Pattern.full n).grp (Adele K))} {T : Set (Fin n→Idele K)} (c : ℝ)
    (hU : IsCompact U) (hT : IsCompact T) :
    ∃ M : ℕ,∀ {C : Set (normOneGL n K)},IsCompact C →
      (∀ g∈C,g.val∈siegelSet U T c) →
      ∀ f : normOneAutomorphicQuotient n K→ℝ≥0∞,Measurable f →
      (∫⁻ g in C,f (inverseCoset (rationalNormOneGL n K).range g) ∂μ) ≤
        (M:ℝ≥0∞)*∫⁻ q,f q ∂normOneAutomorphicMeasure n μ := by
  let S := siegelSet U T c
  let H := (rationalNormOneGL n K).range
  let R₀ := {γ : GeneralLinearGroup (Fin n) K | ∃ g∈S,rationalGL n K γ*g∈S}
  let j (γ : GeneralLinearGroup (Fin n) K) : H := ⟨rationalNormOneGL n K γ,⟨γ,rfl⟩⟩
  let R := j '' R₀
  have hR : R.Finite := (finite_siegelSet_intersections U T c hU hT).image j
  let L := hR.toFinset
  refine ⟨L.card,?_⟩
  intro C hC hCS f hf
  apply lintegral_le_overlap μ hC L _ f hf
  intro δ g hg hδg
  apply hR.mem_toFinset.mpr
  obtain ⟨γ,hγ⟩ := δ.property
  refine ⟨γ,⟨g.val,hCS g hg,?_⟩,Subtype.ext hγ⟩
  have he : rationalGL n K γ = δ.val.val := congrArg Subtype.val hγ
  rw [he]
  exact hCS _ hδg

end TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
end
end
