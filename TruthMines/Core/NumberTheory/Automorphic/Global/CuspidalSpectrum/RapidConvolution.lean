/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalSpectrum.RapidSmoothing

@[expose] public section
noncomputable section
set_option autoImplicit false
open Matrix Set MeasureTheory MeasureTheory.Measure NumberField Topology Filter
open scoped Classical BigOperators ENNReal Pointwise
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Global.Reduction
open TruthMines.Core.NumberTheory.Automorphic.PatternUnipotent
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.DiscreteQuotient
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

set_option maxHeartbeats 1000000 in
/-- True rapid decay of the smoothed cuspidal representative in the
intrinsic quotient matrix height. The constant is independent of the
square-integrable cuspidal vector. -/
theorem cuspConvolution_rapid_bound (hr : 0<r) (μ : Measure (normOneGL (r+1) K))
    [μ.IsHaarMeasure] (T : RestrictedGLTest (r+1) K) (m : ℕ) :
    ∃ C≥0,∀ φ : squareIntegrableCusp μ,∀ g : normOneGL (r+1) K,
      ‖cuspConvolution μ T φ.val.val g.val‖*quotientGLHeight g.val^m ≤
        C*∫ z,‖descentCusp φ.val z‖ ∂normOneAutomorphicMeasure (r+1) μ := by
  obtain ⟨U,V,c,hU,hV,hcov⟩ := exists_siegelSet_cover (K:=K) r
  obtain ⟨B,hB,hheight⟩ := siegelCoordinates_quotientHeight U V hU hV c
  let l := (r+1)^3
  obtain ⟨E,hE,hrapid⟩ := cuspConvolution_rapid_on_siegel hr μ T hU hV c (l*m)
  refine ⟨E*B^m,mul_nonneg hE (pow_nonneg (zero_le_one.trans hB) _),?_⟩
  intro φ g
  obtain ⟨γ,hγ⟩ := hcov g
  let g' := rationalNormOneGL (r+1) K γ*g
  change g'.val∈siegelSet U V c at hγ
  obtain ⟨u,hu,q,hq,s,hs,hch,k,hk,hg⟩ := hγ
  let q' : normOneTorus (r+1) K := ⟨q,by
    change (∏ i,Idele.moduleCharacter (q i))=1
    simp [hq.2]⟩
  have hL : Integrable (descentCusp φ.val) (normOneAutomorphicMeasure (r+1) μ) :=
    MemLp.integrable (by norm_num) φ.property
  let A := ∫ z,‖descentCusp φ.val z‖ ∂normOneAutomorphicMeasure (r+1) μ
  have hA : 0≤A := integral_nonneg (fun _=>norm_nonneg _)
  have h' := hrapid φ g' u hu q' hq.1 s hs hch k hk hg
  rw [←ofReal_integral_norm_eq_lintegral_enorm hL] at h'
  change ‖cuspConvolution μ T φ.val.val g'.val‖ₑ≤
    ENNReal.ofReal E*ENNReal.ofReal A*ENNReal.ofReal ((chamberBeta s^(l*m))⁻¹) at h'
  have hfin : ENNReal.ofReal E*ENNReal.ofReal A*ENNReal.ofReal ((chamberBeta s^(l*m))⁻¹)≠⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top
  have hβ := chamberBeta_pos s
  have hnorm : ‖cuspConvolution μ T φ.val.val g'.val‖≤E*A*(chamberBeta s^(l*m))⁻¹ := by
    have hh := ENNReal.toReal_mono hfin h'
    simpa only [ENNReal.toReal_mul,toReal_enorm,ENNReal.toReal_ofReal hE,ENNReal.toReal_ofReal hA,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hβ.le _))] using hh
  have hheight' : quotientGLHeight g'.val≤B*chamberBeta s^l := by
    rw [hg]
    exact hheight u hu q hq.1 s hs hch k hk
  have hinv : cuspConvolution μ T φ.val.val g'.val=cuspConvolution μ T φ.val.val g.val :=
    (cuspConvolution_cuspidal μ T φ.val.property).left_invariant γ g.val
  have hheightInv : quotientGLHeight g'.val=quotientGLHeight g.val :=
    quotientGLHeight_rationalGL_mul γ _
  rw [←hinv,←hheightInv]
  calc
    _ ≤ E*A*(chamberBeta s^(l*m))⁻¹*((B*chamberBeta s^l)^m) :=
      mul_le_mul hnorm (pow_le_pow_left₀ (quotientGLHeight_pos _).le hheight' _)
        (pow_nonneg (quotientGLHeight_pos _).le _)
        (mul_nonneg (mul_nonneg hE hA) (inv_nonneg.mpr (pow_nonneg hβ.le _)))
    _ = _ := by
      change E*A*(chamberBeta s^(l*m))⁻¹*(B*chamberBeta s^l)^m=E*B^m*A
      rw [mul_pow,←pow_mul]
      field_simp [hβ.ne']

/-- The true smoothed function is again a square-integrable cuspidal
representative, with no extra growth or moment hypothesis. -/
theorem cuspConvolution_squareIntegrable (hr : 0<r) (μ : Measure (normOneGL (r+1) K))
    [μ.IsHaarMeasure] (T : RestrictedGLTest (r+1) K) (φ : squareIntegrableCusp μ) :
    (⟨cuspConvolution μ T φ.val.val,cuspConvolution_cuspidal μ T φ.val.property⟩ :
      cuspidalFunctionSubmodule (r+1) K)∈squareIntegrableCusp μ := by
  let F : cuspidalFunctionSubmodule (r+1) K := ⟨cuspConvolution μ T φ.val.val,
    cuspConvolution_cuspidal μ T φ.val.property⟩
  obtain ⟨C,hC,hb⟩ := cuspConvolution_rapid_bound hr μ T 0
  change MemLp (descentCusp F) 2 (normOneAutomorphicMeasure (r+1) μ)
  apply MemLp.of_bound (continuous_descentCusp F).aestronglyMeasurable
    (C*∫ z,‖descentCusp φ.val z‖ ∂normOneAutomorphicMeasure (r+1) μ)
  filter_upwards [] with q
  obtain ⟨g,rfl⟩ := inverseCoset_surj (rationalNormOneGL (r+1) K).range q
  rw [descentCusp_inverseCoset]
  have h := hb φ g
  simpa only [pow_zero,mul_one] using h

/-- In every positive rank, genuine compact smooth right convolution of
a square-integrable cusp function automatically has *all* the intrinsic
Petersson height moments used by the global Rankin--Selberg integrals.
Rank one uses the known compact norm-one idele class quotient. -/
theorem cuspConvolution_hasQuotientHeightMoments {n : ℕ} (hn : 0<n)
    (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]
    (T : RestrictedGLTest n K) (φ : squareIntegrableCusp μ) :
    HasQuotientHeightMoments μ (cuspConvolution μ T φ.val.val) := by
  cases n with
  | zero => omega
  | succ r =>
    let F : cuspidalFunctionSubmodule (r+1) K := ⟨cuspConvolution μ T φ.val.val,
      cuspConvolution_cuspidal μ T φ.val.property⟩
    by_cases hr : r=0
    · subst r
      letI : CompactSpace (normOneAutomorphicQuotient (0+1) K) :=
        compactSpace_normOneAutomorphicQuotient_one K
      have hc := continuous_descentCusp F
      have hcont : Continuous (fun q=>‖descentCusp F q‖^2) := hc.norm.pow 2
      have hL : Integrable (fun q=>‖descentCusp F q‖^2) (normOneAutomorphicMeasure 1 μ) := by
        simpa only [IntegrableOn,Measure.restrict_univ] using
          hcont.continuousOn.integrableOn_compact (isCompact_univ : IsCompact
            (univ : Set (normOneAutomorphicQuotient 1 K)))
      exact hasQuotientHeightMoments_of_supportedLift μ F.val
        (F.property.continuous.comp continuous_subtype_val)
        (descentCusp F) hc (descentCusp_inverseCoset F) hL isCompact_univ (fun _ _=>Set.mem_univ _)
    · have hr' : 0<r := Nat.pos_of_ne_zero hr
      have hF2 := cuspConvolution_squareIntegrable hr' μ T φ
      change MemLp (descentCusp F) 2 (normOneAutomorphicMeasure (r+1) μ) at hF2
      have hF1 := MemLp.integrable (by norm_num) hF2
      let H := (rationalNormOneGL (r+1) K).range
      change Integrable (descentCusp F) ((μ.restrict (exactDomain H)).map (inverseCoset H)) at hF1
      have hG := (integrable_map_measure (continuous_descentCusp F).aestronglyMeasurable
        (measurable_inverseCoset H).aemeasurable).mp hF1
      have hI : IntegrableOn (fun g : normOneGL (r+1) K=>F.val g.val) (exactDomain H) μ := by
        simpa only [IntegrableOn,Function.comp_def,H,descentCusp_inverseCoset] using hG
      apply hasQuotientHeightMoments_of_pointwise_decay μ F.val
        (F.property.continuous.comp continuous_subtype_val) hI
      intro m
      obtain ⟨C,_,hb⟩ := cuspConvolution_rapid_bound hr' μ T m
      exact ⟨C*∫ z,‖descentCusp φ.val z‖ ∂normOneAutomorphicMeasure (r+1) μ,hb φ⟩

end TruthMines.Core.NumberTheory.Automorphic.Global

end
end
