import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeTestedTransportProbe
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap FourierTransform LineDeriv BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open OSWActualTemporalBoundary OSWForwardTubeCompactTransportTest OSWForwardTubeTestedTransport
open OSWForwardTubeAnalyticPairing

namespace OSWForwardTubeFourierTransport

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume:Measure E).IsAddHaarMeasure]

/-- The cutoff grows in the direction opposite to the physical time
lift. Normalize against the actual transform, with its factor 2π. -/
def transportMultiplier (d : E) : E→L[ℝ]ℂ :=
  (-(2*Real.pi):ℝ) • (Complex.ofRealCLM.comp ((innerSL ℝ).flip d))

@[simp] theorem transportMultiplier_apply (d p : E) :
    transportMultiplier d p=((-(2*Real.pi*inner ℝ p d):ℝ):ℂ) := by
  simp [transportMultiplier]
  exact real_inner_comm p d

theorem ambientGradient_fourier_transport (d : E) (q : 𝓢(E,ℂ)) :
    ambientGradient d (𝓕 q)=I • 𝓕 (exponentialVariation q (transportMultiplier d)) := by
  have he : ambientGradient d (𝓕 q)=∂_{d} (𝓕 q) := rfl
  rw [he,SchwartzMap.lineDerivOp_fourier_eq,←FourierTransform.fourier_smul]
  apply congrArg (fun f : 𝓢(E,ℂ)=>𝓕 f)
  ext p
  have hm : (fun w : E=>inner ℝ w d).HasTemperateGrowth := ((innerSL ℝ).flip d).hasTemperateGrowth
  rw [smul_apply,smul_apply,SchwartzMap.smulLeftCLM_apply_apply hm,exponentialVariation_apply,
    transportMultiplier_apply]
  push_cast
  simp only [Complex.real_smul,smul_eq_mul]
  ring

theorem rayTestedLinear_continuous {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (G : WickGapChart k E) (v : Fin k→ℝ) (hv : ∀ i,0<v i) {t : ℝ} (ht : 0<t) :
    Continuous (rayTestedLinear K G v hv t) := by
  obtain ⟨b,hb,hb₀,hj⟩ := rayTestedLinear_locally_bounded K G v hv ht
  let J := rayTestedLinear K G v hv t
  apply continuous_of_continuousAt_zero J
  rw [ContinuousAt,J.map_zero,tendsto_zero_iff_norm_tendsto_zero]
  have h := hj.self_of_nhds
  have hb' : Tendsto b (𝓝 0) (𝓝 0) := by simpa only [hb₀] using hb.tendsto 0
  exact squeeze_zero (fun _=>norm_nonneg _) h hb'

/-- The same absolute analytic regulator obeys exact Fourier
transport against every compact packet. The regulator moves
against the multiplication sign dictated by the true spectrum. -/
theorem rayTestedLinear_fourierTransport {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (G : WickGapChart k E) (v : Fin k→ℝ) (hv : ∀ i,0<v i)
    (q : 𝓢(E,ℂ)) (hq : HasCompactSupport (q:E→ℂ)) {s t : ℝ} (hs : 0<s) (ht : 0<t) :
    rayTestedLinear K G v hv s (𝓕 (compactExp q hq (transportMultiplier (G.lift v)) s)) =
      rayTestedLinear K G v hv t (𝓕 (compactExp q hq (transportMultiplier (G.lift v)) t)) := by
  let J := rayTestedLinear K G v hv
  let m := transportMultiplier (G.lift v)
  let R (r : ℝ) := J r (𝓕 (compactExp q hq m r))
  have hD (r : ℝ) (hr : 0<r) : HasDerivAt R 0 r := by
    let g (h : ℝ) := 𝓕 (compactExp q hq m (r+h))
    let g' := 𝓕 (exponentialVariation (compactExp q hq m r) m)
    have hrem : Tendsto (fun h : ℝ=>(h:ℂ)⁻¹ • (g h-g 0-(h:ℂ) • g')) (𝓝 0) (𝓝 0) := by
      let F : 𝓢(E,ℂ)→L[ℂ]𝓢(E,ℂ) := SchwartzMap.fourierTransformCLM ℂ
      have h := (F.continuous.tendsto 0).comp (compactExp_difference_quotient q hq m r)
      simpa only [F,g,g',Function.comp_def,ContinuousLinearMap.map_zero,map_smul,map_sub,
        SchwartzMap.fourierTransformCLM_apply,add_zero] using h
    have h0 := rayTestedLinear_hasDerivAt K G v hv hr (g 0)
    have h1 := (rayTestedLinear_hasDerivAt K G v hv hr g').continuousAt
    have h := moving_pair_hasDerivAt J g g' h0 h1 (rayTestedLinear_locally_bounded K G v hv hr) hrem
    have hg : (fun z=>J z (g (z-r)))=R := by
      funext z
      simp [R,g,show r+(z-r)=z by ring]
    have he : I*J r (ambientGradient (G.lift v) (g 0))+J r g'=0 := by
      simp only [g,add_zero,ambientGradient_fourier_transport,m,g',map_smul,smul_eq_mul]
      rw [←mul_assoc,Complex.I_mul_I,neg_one_mul,neg_add_cancel]
    rwa [hg,he] at h
  exact isOpen_Ioi.is_const_of_deriv_eq_zero (convex_Ioi (0:ℝ)).isPreconnected
    (fun r hr=>(hD r hr).differentiableAt.differentiableWithinAt)
    (fun r hr=>by simpa using (hD r hr).deriv) hs ht

#print axioms ambientGradient_fourier_transport
#print axioms rayTestedLinear_fourierTransport
end OSWForwardTubeFourierTransport
