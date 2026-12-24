module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerTestFunctions
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.Integral
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.CompactCutoff
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Separated Schwartz tests determine genuine tempered distributions

Smooth compact cutoffs in the full Schwartz topology and convolution
with a product of normalized smooth bumps give the tensor-testing
principle. Distribution/integral interchange uses the finite weighted
Schwartz jets, not a fictitious norm on the entire test space.
-/

@[expose] public section

set_option autoImplicit false

open scoped SchwartzMap Topology ContDiff Convolution
open Filter Set MeasureTheory ContinuousLinearMap

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman

open Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.WeightedJet
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.CompactCutoff
open scoped TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.WeightedJet

section CompactConvolution

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasureSpace G] [BorelSpace G]
  [Measure.IsAddHaarMeasure (volume : Measure G)]

private def compactConvolution (f g : 𝓢(G,ℂ))
    (hf : HasCompactSupport (f : G → ℂ)) (hg : HasCompactSupport (g : G → ℂ)) :
    𝓢(G,ℂ) :=
  (hf.convolution (L := ContinuousLinearMap.mul ℝ ℂ) (μ := volume) hg).toSchwartzMap
    (hg.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℂ)
      (f.continuous.integrable_of_hasCompactSupport hf).locallyIntegrable g.smooth')

variable {f g : 𝓢(G,ℂ)}

private theorem compactConvolution_apply
    (hf : HasCompactSupport (f : G → ℂ)) (hg : HasCompactSupport (g : G → ℂ))
    (x : G) :
    compactConvolution  f g hf hg x = ∫ y, f y * g (x-y) ∂volume := rfl

private theorem compactConvolution_apply_flip
    (hf : HasCompactSupport (f : G → ℂ)) (hg : HasCompactSupport (g : G → ℂ))
    (x : G) :
    compactConvolution  f g hf hg x = ∫ y, g y * f (x-y) ∂volume := by
  change ((f : G → ℂ) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] (g : G → ℂ)) x = _
  rw [← convolution_flip]
  apply integral_congr_ae
  filter_upwards with y
  exact mul_comm _ _

private theorem translate_weightedJet_integrable (f g : 𝓢(G,ℂ))
    (hf : HasCompactSupport (f : G → ℂ)) (k n : ℕ) :
    Integrable (fun y => weightedJet k n
      (f y • g.compSubConstCLM ℂ y)) := by
  have hc : Continuous (fun y => weightedJet k n
      (f y • g.compSubConstCLM ℂ y)) :=
    (continuous_weightedJet k n).comp
      (f.continuous.smul (translation_parameter_continuous g))
  let V := fun y => weightedJet k n (f y • g.compSubConstCLM ℂ y)
  have hs : HasCompactSupport V := by
    refine HasCompactSupport.of_support_subset_isCompact hf ?_
    intro y hy
    apply subset_closure
    rw [Function.mem_support] at hy ⊢
    intro e
    apply hy
    change weightedJet k n (f y • g.compSubConstCLM ℂ y) = 0
    rw [e, zero_smul]
    exact (weightedJetLinearMap k n).map_zero
  have hd : Continuous (fun y => dist (V y) 0) :=
    hc.dist continuous_const
  have hds : HasCompactSupport (fun y => dist (V y) 0) := by
    refine HasCompactSupport.of_support_subset_isCompact hs ?_
    intro y hy
    apply subset_closure
    intro h
    apply hy
    change dist (V y) 0 = 0
    rw [h, dist_self]
  have hi := hd.integrable_of_hasCompactSupport (μ := volume) hds
  refine ⟨hc.aestronglyMeasurable, ?_⟩
  change HasFiniteIntegral V volume
  have hi' := hi.hasFiniteIntegral
  rw [hasFiniteIntegral_iff_norm] at hi'
  change (∫⁻ y, ENNReal.ofReal ‖dist (V y) 0‖ ∂volume) < ⊤ at hi'
  simp_rw [Real.norm_of_nonneg dist_nonneg] at hi'
  change (∫⁻ y, ‖V y‖ₑ ∂volume) < ⊤
  convert hi' using 2
  ext y
  rw [← ofReal_norm, ← dist_zero_right]

private theorem pair_compactConvolution (T : 𝓢(G,ℂ) →L[ℂ] ℂ)
    (hf : HasCompactSupport (f : G → ℂ)) (hg : HasCompactSupport (g : G → ℂ)) :
    Integrable (fun y => f y * T (g.compSubConstCLM ℂ y)) ∧
      (∫ y, f y * T (g.compSubConstCLM ℂ y) ∂volume) =
        T (compactConvolution  f g hf hg) := by
  simpa only [map_smul, smul_eq_mul] using
    distribution_integrable_integral_of_jets T
      (fun y => f y • g.compSubConstCLM ℂ y)
      (translate_weightedJet_integrable f g hf)
      (compactConvolution  f g hf hg)
      (fun x => compactConvolution_apply hf hg x)

private theorem pair_compactConvolution_flip
    (T : 𝓢(G,ℂ) →L[ℂ] ℂ)
    (hf : HasCompactSupport (f : G → ℂ)) (hg : HasCompactSupport (g : G → ℂ)) :
    Integrable (fun y => g y * T (f.compSubConstCLM ℂ y)) ∧
      (∫ y, g y * T (f.compSubConstCLM ℂ y) ∂volume) =
        T (compactConvolution  f g hf hg) := by
  simpa only [map_smul, smul_eq_mul] using
    distribution_integrable_integral_of_jets T
      (fun y => g y • f.compSubConstCLM ℂ y)
      (translate_weightedJet_integrable g f hg)
      (compactConvolution  f g hf hg)
      (fun x => compactConvolution_apply_flip hf hg x)

end CompactConvolution

section Bumps

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  [FiniteDimensional ℝ G] [HasContDiffBump G]
  [MeasureSpace G] [BorelSpace G]
  [Measure.IsAddHaarMeasure (volume : Measure G)]

private def smallBump (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0 : G) :=
  ⟨ε/2, ε, by positivity, by linarith⟩

private theorem bump_compact (ε : ℝ) (hε : 0 < ε) :
    HasCompactSupport (fun x : G => ((smallBump ε hε).normed volume x : ℂ)) := by
  apply HasCompactSupport.of_support_subset_isCompact
    ((smallBump ε hε).hasCompactSupport_normed (μ := volume))
  intro x hx
  apply subset_closure
  simpa [Function.mem_support, Complex.ofReal_eq_zero] using hx

private def bumpTest (ε : ℝ) (hε : 0 < ε) : 𝓢(G,ℂ) :=
  (bump_compact ε hε).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp (smallBump ε hε).contDiff_normed)

private theorem bumpTest_apply (ε : ℝ) (hε : 0 < ε) (x : G) :
    bumpTest ε hε x = ((smallBump ε hε).normed volume x : ℂ) := rfl

private theorem bumpTest_compact (ε : ℝ) (hε : 0 < ε) :
    HasCompactSupport (bumpTest ε hε : G → ℂ) := bump_compact ε hε

private theorem bumpTest_integral (ε : ℝ) (hε : 0 < ε) :
    ∫ x : G, bumpTest ε hε x = 1 := by
  change (∫ x : G, ((smallBump ε hε).normed volume x : ℂ)) = 1
  rw [integral_complex_ofReal, ContDiffBump.integral_normed, Complex.ofReal_one]

private theorem bumpTest_norm_integral (ε : ℝ) (hε : 0 < ε) :
    ∫ x : G, ‖bumpTest ε hε x‖ = 1 := by
  change (∫ x : G, ‖((smallBump ε hε).normed volume x : ℂ)‖) = 1
  calc
    _ = ∫ x : G, (smallBump ε hε).normed volume x := by
      apply integral_congr_ae
      filter_upwards with x
      rw [Complex.norm_real, Real.norm_of_nonneg ((smallBump ε hε).nonneg_normed (μ:=volume) x)]
    _ = 1 := (smallBump ε hε).integral_normed

private theorem bumpTest_norm_lt (ε : ℝ) (hε : 0 < ε) (x : G)
    (hx : bumpTest ε hε x ≠ 0) : ‖x‖ < ε := by
  have h : x ∈ Function.support ((smallBump ε hε).normed volume) := by
    simpa [Function.mem_support, bumpTest_apply] using hx
  rw [ContDiffBump.support_normed_eq] at h
  simpa [smallBump, Metric.mem_ball, dist_zero_right] using h

end Bumps

section Tensor

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [HasContDiffBump E] [HasContDiffBump F] [HasContDiffBump (E × F)]
  [MeasureSpace E] [BorelSpace E]
  [MeasureSpace F] [BorelSpace F]
  [Measure.IsAddHaarMeasure (volume : Measure E)]
  [Measure.IsAddHaarMeasure (volume : Measure F)]

private theorem outerTest_compact {f : 𝓢(E,ℂ)} {g : 𝓢(F,ℂ)}
    (hf : HasCompactSupport (f:E→ℂ)) (hg : HasCompactSupport (g:F→ℂ)) :
    HasCompactSupport (outerTest f g : E × F → ℂ) := by
  apply HasCompactSupport.of_support_subset_isCompact (hf.prod hg)
  intro x hx
  change f x.1 * g x.2 ≠ 0 at hx
  have h := hx
  exact ⟨subset_closure (left_ne_zero_of_mul h), subset_closure (right_ne_zero_of_mul h)⟩

/-- The standard tensor testing principle for *full* Schwartz spaces.
No joint test has been replaced by a finite tensor in the input. -/
theorem separated_tests_determine (T : 𝓢(E × F,ℂ) →L[ℂ] ℂ)
    (hT : ∀ f : 𝓢(E,ℂ), ∀ g : 𝓢(F,ℂ), T (outerTest f g) = 0) :
    ∀ f : 𝓢(E × F,ℂ), T f = 0 := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (E × F)) := by
    change Measure.IsAddHaarMeasure (Measure.prod (volume : Measure E) (volume : Measure F))
    infer_instance
  have hcompact (f : 𝓢(E × F,ℂ)) (hf : HasCompactSupport (f : E × F → ℂ)) :
      T f = 0 := by
    by_contra hn
    let δ := ‖T f‖ / 2
    have hδ : 0 < δ := by
      dsimp [δ]
      exact half_pos (norm_pos_iff.mpr hn)
    have hc : Continuous (fun y : E × F => T (f.compSubConstCLM ℂ y)) :=
      T.continuous.comp (translation_parameter_continuous f)
    have ht : Tendsto (fun y : E × F => T f - T (f.compSubConstCLM ℂ y))
        (𝓝 0) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x:=T f)).sub (hc.tendsto (0 : E × F))
    obtain ⟨ε, hε, hsmall⟩ := Metric.tendsto_nhds_nhds.mp ht δ hδ
    let gE : 𝓢(E,ℂ) := bumpTest ε hε
    let gF : 𝓢(F,ℂ) := bumpTest ε hε
    let g := outerTest gE gF
    have hg : HasCompactSupport (g : E × F → ℂ) :=
      outerTest_compact (bumpTest_compact ε hε) (bumpTest_compact ε hε)
    have hgi : ∫ x, g x = 1 := by
      change ∫ x, gE x.1 * gF x.2 ∂(volume.prod volume) = (1:ℂ)
      rw [integral_prod_mul, bumpTest_integral, bumpTest_integral, one_mul]
    have hgn : ∫ x, ‖g x‖ = 1 := by
      change ∫ x, ‖gE x.1 * gF x.2‖ ∂(volume.prod volume) = (1:ℝ)
      simp_rw [norm_mul]
      rw [integral_prod_mul (fun x : E => ‖gE x‖) (fun x : F => ‖gF x‖)]
      dsimp [gE,gF]
      rw [bumpTest_norm_integral, bumpTest_norm_integral, one_mul]
    have hgs (x : E × F) (hx : g x ≠ 0) : ‖x‖ < ε := by
      change gE x.1 * gF x.2 ≠ 0 at hx
      exact max_lt (bumpTest_norm_lt ε hε x.1 (left_ne_zero_of_mul hx))
        (bumpTest_norm_lt ε hε x.2 (right_ne_zero_of_mul hx))
    have htranslate (y : E × F) : T (g.compSubConstCLM ℂ y) = 0 := by
      have he : g.compSubConstCLM ℂ y =
          outerTest (gE.compSubConstCLM ℂ y.1) (gF.compSubConstCLM ℂ y.2) := by
        ext x
        rfl
      rw [he, hT]
    obtain ⟨hI, hconv⟩ := pair_compactConvolution T hf hg
    have hzero : T (compactConvolution f g hf hg) = 0 := by
      rw [← hconv]
      simp [htranslate]
    obtain ⟨hI', hconv'⟩ := pair_compactConvolution_flip T hf hg
    have hi : Integrable (fun y => g y * T f) :=
      (g.continuous.integrable_of_hasCompactSupport hg).mul_const _
    have hsub : Integrable (fun y => g y * (T f - T (f.compSubConstCLM ℂ y))) := by
      have hh := hi.sub hI'
      convert hh using 1
      ext y
      exact mul_sub ..
    have hnorm : ‖T f‖ ≤ δ := calc
      _ = ‖∫ y, g y * T f‖ := by rw [integral_mul_const, hgi, one_mul]
      _ = ‖∫ y, g y * (T f - T (f.compSubConstCLM ℂ y))‖ := by
        simp only [mul_sub, integral_sub hi hI', hconv', hzero, sub_zero]
      _ ≤ ∫ y, ‖g y * (T f - T (f.compSubConstCLM ℂ y))‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ y, ‖g y‖ * δ := by
        apply integral_mono hsub.norm ((g.continuous.integrable_of_hasCompactSupport hg).norm.mul_const _)
        intro y
        change ‖g y * (T f - T (f.compSubConstCLM ℂ y))‖ ≤ ‖g y‖ * δ
        rw [norm_mul]
        by_cases hy : g y = 0
        · simp [hy]
        · apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          have hs := hsmall (by simpa [dist_zero_right] using hgs y hy)
          simpa [dist_zero_right] using hs.le
      _ = δ := by rw [integral_mul_const, hgn, one_mul]
    dsimp [δ] at hnorm
    linarith [norm_pos_iff.mpr hn]
  intro f
  let b : ContDiffBump (0 : E × F) := ⟨1, 2, by norm_num, by norm_num⟩
  let c : E × F → ℂ := fun x => (b x : ℂ)
  have hcs : HasCompactSupport c := by
    apply HasCompactSupport.of_support_subset_isCompact b.hasCompactSupport
    intro x hx
    apply subset_closure
    simpa [c, Function.mem_support] using hx
  have hcd : ContDiff ℝ ∞ c := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hc0 : c 0 = 1 := by
    simp [c, b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num : (0:ℝ) ≤ 1))]
  have ht := T.continuous.tendsto f |>.comp
    ((dilationSchwartzCutoff_tendsto c hcs hcd hc0 f).mono_left
      (show 𝓝[≠] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds))
  have hz : ∀ᶠ t : ℝ in 𝓝[≠] (0:ℝ), T (dilationSchwartzCutoff c hcs hcd f t) = 0 := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hcompact _ (compactSupport_dilationSchwartzCutoff c hcs hcd f ht)
  exact tendsto_nhds_unique ht ((tendsto_const_nhds (x:=(0:ℂ))).congr' (hz.mono fun _ h => h.symm))

end Tensor

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
