import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeActualTemporalTransportProbe
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWPointJetsComplex OSWActualTemporalBoundary BorchersSchwartzProbe
open OSWForwardTubeActualKernel OSWForwardTubePolarMargin OSWForwardTubeBoundarySupport
open OSWForwardTubeRayGeometry OSWForwardTubeRayBoundary OSWForwardTubeRaySchwartz
open OSWForwardTubeJointMomentum OSWForwardTubeFullRay OSWForwardTubeAnalyticPairing
open OSWForwardTubeMaskedExponential OSWForwardTubeTestedTransport OSWForwardTubeFourierTransport
open OSWForwardTubeActualTemporalTransport OSWForwardTubeLocality

namespace OSWForwardTubeTemporalMatching

variable {k : ℕ}

private theorem flatRegulator_continuous {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    (e : Fin k→ℝ) (he : ∀ i,0<e i) :
    Continuous (flatRegulator K k e) := by
  have hCoord (i : Fin (k+1)) (j : Fin 4) :
      Continuous (fun x : Flat (k+1)=>(flat (k+1)).symm x i j) :=
    (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin 4=>ℝ) j).continuous.comp
      ((continuous_apply i).comp (flat (k+1)).symm.continuous)
  have htime : Continuous (fun x : Flat (k+1)=>
      fun i : Fin k => (e i:ℂ)-I*timeGaps ((flat (k+1)).symm x) i) := by
    apply continuous_pi
    intro i
    exact continuous_const.sub (continuous_const.mul
      (Complex.continuous_ofReal.comp ((hCoord i.succ 0).sub (hCoord i.castSucc 0))))
  have hspace : Continuous (fun x : Flat (k+1)=>spaceGaps ((flat (k+1)).symm x)) := by
    apply continuous_pi
    intro i
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3=>ℝ)).symm.continuous.comp
    exact continuous_pi fun j=>(hCoord i.succ j.succ).sub (hCoord i.castSucc j.succ)
  have hmaps (x : Flat (k+1)) : ((fun i=>(e i:ℂ)-I*timeGaps ((flat (k+1)).symm x) i),
      spaceGaps ((flat (k+1)).symm x)) ∈ positiveProductTube k×ˢ(univ : Set (Fin k→SpatialGap)) := by
    refine ⟨fun i=>?_,mem_univ _⟩
    simpa [timeGaps,Complex.sub_re,Complex.mul_re] using he i
  exact (K.joint_cont k).comp_continuous (htime.prodMk hspace) hmaps

theorem forwardLaplace_temporal_testing {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W) (v : Fin k→ℝ) (hv : ∀ i,0<v i)
    (f : 𝓢(Flat (k+1),ℂ)) {t : ℝ} (ht : 0<t) :
    (∫ x,forwardLaplace ((flatBoundary W k).comp (SchwartzMap.fourierTransformCLM ℂ))
      (rayPoint (k+1) x (positiveTimeDirection v) t)*f x) =
      ∫ x,flatRegulator K k (fun i=>t*v i) x*f x := by
  let y := positiveTimeDirection v
  let G := flatWickGapChart k
  let J : 𝓢(Flat (k+1),ℂ)→L[ℂ]ℂ :=
    ⟨rayTestedLinear K G v hv t,rayTestedLinear_continuous K G v hv ht⟩
  let T := (flatBoundary W k).comp (SchwartzMap.fourierTransformCLM ℂ)
  have hy := positiveTimeDirection_forward hv
  have hS := joint_suffix_forward_spectrum hW hInv k
  obtain ⟨M,a,b,ha,_,hM⟩ := exists_uniform_rayMask hy
  let χ : 𝓢(Flat (k+1),ℂ) := maskedExponential M.smoothGrowth (realDamping (rayPair (k+1) y) t)
    (mul_pos ht ha) (t*b) (fun p hp=>by
      rw [realDamping_apply,ofReal_re]
      have H := mul_le_mul_of_nonneg_left (hM p hp) ht.le
      linarith [show t*(a*‖p‖-b)=t*a*‖p‖-t*b by ring])
  let L := T.comp (SchwartzMap.smulLeftCLM ℂ (χ:Flat (k+1)→ℂ))
  let P := J.comp (SchwartzMap.fourierTransformCLM ℂ)
  have hχ (q : 𝓢(Flat (k+1),ℂ)) :
      raySpectralTest M y ha hM q t=SchwartzMap.smulLeftCLM ℂ (χ:Flat (k+1)→ℂ) q := by
    ext p
    rw [raySpectralTest_apply M y ha hM q ht,SchwartzMap.smulLeftCLM_apply_apply χ.hasTemperateGrowth]
    simp only [smul_eq_mul,χ,maskedExponential_apply]
    ring
  have hLP (q : 𝓢(Flat (k+1),ℂ)) (hq : HasCompactSupport (q:Flat (k+1)→ℂ)) : L q=P q := by
    change T (SchwartzMap.smulLeftCLM ℂ (χ:Flat (k+1)→ℂ) q)=J (𝓕 q)
    rw [←hχ]
    have he := forwardLaplace_ray_testing T hS M hy ha hM (𝓕 q) ht
    rw [FourierTransform.fourierInv_fourier_eq] at he
    exact he.symm.trans ((forwardLaplace_temporal_compact_frequency hW hInv v hv q hq ht).trans
      (flatRay_testedLinear_apply K v hv ht (𝓕 q)).symm)
  have hZero : Distribution.IsVanishingOn (fun q : 𝓢(Flat (k+1),ℂ)=>(L-P) q) univ :=
    vanishing_from_compact_tests (L-P) (fun q hq _=>by rw [sub_apply,hLP q hq,sub_self])
  have hAll (q : 𝓢(Flat (k+1),ℂ)) : L q=P q :=
    sub_eq_zero.mp (hZero q (subset_univ _))
  have hF := hAll (𝓕⁻ f)
  change T (SchwartzMap.smulLeftCLM ℂ (χ:Flat (k+1)→ℂ) (𝓕⁻ f))=J (𝓕 (𝓕⁻ f)) at hF
  rw [forwardLaplace_ray_testing T hS M hy ha hM f ht,hχ,hF,FourierTransform.fourier_fourierInv_eq]
  exact flatRay_testedLinear_apply K v hv ht f

/-- Equality of continuous representatives on the true absolute slots. -/
private theorem continuous_eq_of_compact_testing {g h : Flat (k+1)→ℂ}
    (hg : Continuous g) (hh : Continuous h)
    (he : ∀ q : 𝓢(Flat (k+1),ℂ), HasCompactSupport (q:Flat (k+1)→ℂ) →
      (∫ x,g x*q x)=∫ x,h x*q x) : g=h := by
  have loc : LocallyIntegrableOn (fun x=>g x-h x) univ (volume:Measure (Flat (k+1))) :=
    (hg.sub hh).continuousOn.locallyIntegrableOn MeasurableSet.univ
  have hae := isOpen_univ.ae_eq_zero_of_integral_contDiff_smul_eq_zero loc
    (fun q hq hc hs=>by
      let c : Flat (k+1)→ℂ := Complex.ofRealCLM ∘ q
      have hC : HasCompactSupport c := hc.comp_left rfl
      have hd : ContDiff ℝ ∞ c := Complex.ofRealCLM.contDiff.comp hq
      let a : 𝓢(Flat (k+1),ℂ) := hC.toSchwartzMap hd
      have ha : (∫ x,g x*c x)=∫ x,h x*c x := he a hC
      have hg' : Integrable (fun x=>g x*c x) := (hg.mul hd.continuous).integrable_of_hasCompactSupport hC.mul_left
      have hh' : Integrable (fun x=>h x*c x) := (hh.mul hd.continuous).integrable_of_hasCompactSupport hC.mul_left
      have eq : (fun x=>q x • (g x-h x))=(fun x=>g x*c x-h x*c x) := by
        funext x
        change c x*(g x-h x)=_
        ring
      rw [eq,integral_sub hg' hh',ha,sub_self])
  have hEq : EqOn g h univ := by
    apply Measure.eqOn_open_of_ae_eq (μ:=volume) _ isOpen_univ hg.continuousOn hh.continuousOn
    apply (ae_restrict_iff' MeasurableSet.univ).2
    filter_upwards [hae] with x hx hxu
    exact sub_eq_zero.mp (hx hxu)
  funext x
  exact hEq (mem_univ x)

/-- The holomorphic full forward tube extends the very same
Osterwalder--Schrader temporal kernel, pointwise in the actual
absolute spacetime coordinates. No backward uniqueness principle
or second freely chosen Euclidean kernel is an input. -/
theorem forwardLaplace_temporal_match {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W) (v : Fin k→ℝ) (hv : ∀ i,0<v i)
    (x : Flat (k+1)) {t : ℝ} (ht : 0<t) :
    forwardLaplace ((flatBoundary W k).comp (SchwartzMap.fourierTransformCLM ℂ))
      (rayPoint (k+1) x (positiveTimeDirection v) t) =
      flatRegulator K k (fun i=>t*v i) x := by
  let T := (flatBoundary W k).comp (SchwartzMap.fourierTransformCLM ℂ)
  let g (x : Flat (k+1)) := forwardLaplace T (rayPoint (k+1) x (positiveTimeDirection v) t)
  let h := flatRegulator K k (fun i=>t*v i)
  have hh : Continuous h := flatRegulator_continuous _ _ (fun i=>mul_pos ht (hv i))
  have hPoint : Continuous (fun x : Flat (k+1)=>rayPoint (k+1) x (positiveTimeDirection v) t) := by
    apply (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin (k+1) × Fin 4=>ℂ)).symm.continuous.comp
    exact continuous_pi fun j=>(Complex.continuous_ofReal.comp
      (PiLp.proj (p:=2) (𝕜:=ℝ) (β:=fun _ : Fin (k+1) × Fin 4=>ℝ) j).continuous).add continuous_const
  have hg : Continuous g :=
    (forwardLaplace_differentiableOn T (joint_suffix_forward_spectrum hW hInv k)).continuousOn.comp_continuous
      hPoint (fun x=>rayPoint_in_forwardTube x _ (positiveTimeDirection_forward hv) ht)
  exact congrFun (continuous_eq_of_compact_testing hg hh
    (fun f _=>forwardLaplace_temporal_testing hW hInv v hv f ht)) x

#print axioms forwardLaplace_temporal_testing
#print axioms forwardLaplace_temporal_match
end OSWForwardTubeTemporalMatching
