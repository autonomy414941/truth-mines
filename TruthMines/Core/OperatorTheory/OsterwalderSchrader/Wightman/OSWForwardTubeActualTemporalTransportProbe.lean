import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeFourierTransportProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeFullRayProbe

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWPointJetsComplex OSWActualTemporalBoundary BorchersSchwartzProbe
open OSWForwardTubeBoundarySupport OSWForwardTubeActualKernel OSWForwardTubePolarMargin
open OSWForwardTubeRayGeometry OSWForwardTubeRayBoundary OSWForwardTubeRaySchwartz OSWForwardTubeFullRay
open OSWForwardTubeJointMomentum OSWForwardTubeCompactTransportTest OSWForwardTubeTestedTransport
open OSWForwardTubeFourierTransport

namespace OSWForwardTubeActualTemporalTransport

def flatWickGapChart (k : ℕ) : WickGapChart k (Flat (k+1)) :=
  let G := absoluteWickGapChart k
  ⟨G.read.comp (flat (k+1)).symm.toContinuousLinearMap,
    (flat (k+1)).toContinuousLinearMap.comp G.lift,
    fun v=>by simp [G,WickGapChart.read_lift]⟩

def positiveTimeDirection {k : ℕ} (v : Fin k→ℝ) : Flat (k+1) :=
  -(flatWickGapChart k).lift v

theorem positiveTimeDirection_forward {k : ℕ} {v : Fin k→ℝ} (hv : ∀ i,0<v i) :
    ForwardImaginary k (positiveTimeDirection v) := by
  let d := (flatWickGapChart k).lift v
  let x := (flat (k+1)).symm d
  have hD := (flatWickGapChart k).read_lift v
  have htime (i : Fin k) : -(x i.succ 0-x i.castSucc 0)=v i :=
    congrFun (congrArg Prod.fst hD) i
  have hspace (i : Fin k) : spaceGaps x i=0 :=
    congrFun (congrArg Prod.snd hD) i
  intro i
  have hx : (flat (k+1)).symm (positiveTimeDirection v)=-x := by
    rw [positiveTimeDirection,map_neg]
  change StrictFuture ((flat (k+1)).symm (positiveTimeDirection v) i.succ-
    (flat (k+1)).symm (positiveTimeDirection v) i.castSucc)
  rw [hx,Pi.neg_apply,Pi.neg_apply]
  have hsz : spatialPart (-x i.succ - -x i.castSucc)=0 := by
    rw [show spatialPart (-x i.succ - -x i.castSucc)= -spaceGaps x i by
      ext j; simp [spatialPart,spaceGaps,PiLp.sub_apply,PiLp.neg_apply]; ring, hspace,neg_zero]
  have htime' : (-x i.succ - -x i.castSucc) 0=v i := by
    calc
      _ = -(x i.succ 0-x i.castSucc 0) := by simp only [PiLp.sub_apply,PiLp.neg_apply]; ring
      _ = _ := htime i
  rw [StrictFuture,hsz,htime',norm_zero]
  exact hv i

theorem ambientFlat_regulator_eq {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (q : Fin k→ℂ) (x : Flat (k+1)) :
    ambientRegulatedValue K (flatWickGapChart k) q x =
    K.eval k (fun i=>q i-I*timeGaps ((flat (k+1)).symm x) i) (spaceGaps ((flat (k+1)).symm x)) :=
  absoluteRegulatedValue_apply K q ((flat (k+1)).symm x)

theorem flatRay_testedLinear_apply {F : ScalarFamily} (K : TemperedSchwingerTimeTube F)
    {k : ℕ} (v : Fin k→ℝ) (hv : ∀ i,0<v i) {t : ℝ} (ht : 0<t) (f : 𝓢(Flat (k+1),ℂ)) :
    rayTestedLinear K (flatWickGapChart k) v hv t f =
      ∫ x,flatRegulator K k (fun i=>t*v i) x*f x := by
  rw [rayTestedLinear_apply K _ v hv ht]
  unfold ambientTestedPairing flatRegulator
  simp only [ambientFlat_regulator_eq,rayCutoff,Pi.zero_apply,zero_add,Complex.ofReal_mul]

theorem flatRay_testedLinear_tendsto {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (hW : IsAbsoluteWickBoundary K W) {k : ℕ} (v : Fin k→ℝ) (hv : ∀ i,0<v i)
    (q : 𝓢(Flat (k+1),ℂ)) :
    Tendsto (fun t=>rayTestedLinear K (flatWickGapChart k) v hv t q) (𝓝[>] (0:ℝ))
      (𝓝 (flatBoundary W k q)) := by
  have h : Tendsto (fun t : ℝ => fun i=>t*v i) (𝓝[>] (0:ℝ))
      (𝓝[positiveRealCutoffs k] (0:Fin k→ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hC : Continuous (fun t : ℝ=>fun i=>t*v i) :=
        continuous_pi fun i=>continuous_id.mul continuous_const
      have e : (fun i : Fin k=>(0:ℝ)*v i)=(0:Fin k→ℝ) := by funext i; simp
      rw [←e]
      exact (hC.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
      exact fun i=>mul_pos ht (hv i)
  apply ((flat_boundary_tendsto hW k q).comp h).congr'
  filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with t ht
  exact (flatRay_testedLinear_apply K v hv ht q).symm

theorem flatRay_dampedMomentum_pair {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (hW : IsAbsoluteWickBoundary K W) {k : ℕ} (v : Fin k→ℝ) (hv : ∀ i,0<v i)
    (q : 𝓢(Flat (k+1),ℂ)) (hq : HasCompactSupport (q:Flat (k+1)→ℂ))
    {t : ℝ} (ht : 0<t) :
    rayTestedLinear K (flatWickGapChart k) v hv t (𝓕 q) =
      flatBoundary W k (𝓕 (compactExp q hq (transportMultiplier ((flatWickGapChart k).lift v)) (-t))) := by
  let J := rayTestedLinear K (flatWickGapChart k) v hv
  let m := transportMultiplier ((flatWickGapChart k).lift v)
  have h (p : 𝓢(Flat (k+1),ℂ)) (hp : HasCompactSupport (p:Flat (k+1)→ℂ)) :
      flatBoundary W k (𝓕 p) = J t (𝓕 (compactExp p hp m t)) := by
    have h₀ := flatRay_testedLinear_tendsto hW v hv (𝓕 p)
    have he {s : ℝ} (hs : 0<s) : J s (𝓕 p)=J t (𝓕 (compactExp p hp m (t-s))) := by
      have h := rayTestedLinear_fourierTransport K (flatWickGapChart k) v hv
        (compactExp p hp m (-s)) (compactExp_compact p hp m (-s)) hs ht
      simpa only [J,m,compactExp_add,neg_add_cancel,compactExp_zero,show -s+t=t-s by ring] using h
    have h₁ : Tendsto (fun s : ℝ=>J t (𝓕 (compactExp p hp m (t-s)))) (𝓝[>] (0:ℝ))
        (𝓝 (J t (𝓕 (compactExp p hp m t)))) := by
      have hS : Tendsto (fun s : ℝ=>t-s) (𝓝[>] (0:ℝ)) (𝓝 t) := by
        have hC : Continuous (fun s : ℝ=>t-s) := continuous_const.sub continuous_id
        simpa only [sub_zero] using (hC.tendsto 0).mono_left nhdsWithin_le_nhds
      exact ((rayTestedLinear_continuous K (flatWickGapChart k) v hv ht).tendsto _).comp
        ((SchwartzMap.fourierTransformCLM ℂ).continuous.tendsto _ |>.comp
          ((compactExp_continuousAt p hp m t).tendsto.comp hS))
    apply tendsto_nhds_unique h₀ (h₁.congr' ?_)
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with s hs
    exact (he hs).symm
  have hm := h (compactExp q hq m (-t)) (compactExp_compact q hq m (-t))
  simpa only [J,m,compactExp_add,neg_add_cancel,compactExp_zero] using hm.symm

/-- Same original regulator and the full forward-tube function on every
compact Fourier packet, at every strictly positive temporal cutoff.
This is a genuine matching inside the tube, not just another limit. -/
theorem forwardLaplace_temporal_compact_frequency {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W) {k : ℕ} (v : Fin k→ℝ) (hv : ∀ i,0<v i)
    (q : 𝓢(Flat (k+1),ℂ)) (hq : HasCompactSupport (q:Flat (k+1)→ℂ))
    {t : ℝ} (ht : 0<t) :
    (∫ x,forwardLaplace ((flatBoundary W k).comp (SchwartzMap.fourierTransformCLM ℂ))
      (rayPoint (k+1) x (positiveTimeDirection v) t)*(𝓕 q) x) =
      ∫ x,flatRegulator K k (fun i=>t*v i) x*(𝓕 q) x := by
  let y := positiveTimeDirection v
  let T := (flatBoundary W k).comp (SchwartzMap.fourierTransformCLM ℂ)
  let m := transportMultiplier ((flatWickGapChart k).lift v)
  have hy := positiveTimeDirection_forward hv
  have hS := joint_suffix_forward_spectrum hW hInv k
  obtain ⟨M,a,b,ha,_,hM⟩ := exists_uniform_rayMask hy
  rw [forwardLaplace_ray_testing T hS M hy ha hM (𝓕 q) ht,FourierTransform.fourierInv_fourier_eq,
    ←flatRay_testedLinear_apply K v hv ht,flatRay_dampedMomentum_pair hW v hv q hq ht]
  change T (raySpectralTest M y ha hM q t)=T (compactExp q hq m (-t))
  have hre : raySpectralTest M y ha hM q t=cutTest M (compactExp q hq m (-t)) := by
    ext p
    rw [raySpectralTest_apply M y ha hM q ht,cutTest_apply,compactExp_apply]
    have hE : realDamping (rayPair (k+1) y) t p = (-t) • m p := by
      simp only [y,m,realDamping_apply,rayPair_apply,positiveTimeDirection,transportMultiplier_apply,
        inner_neg_right,Complex.real_smul,Complex.ofReal_neg,Complex.ofReal_mul]
      ring
    rw [hE]
    ring
  rw [hre,cutTest_pairing T hS]

#print axioms flatRay_dampedMomentum_pair
#print axioms forwardLaplace_temporal_compact_frequency
end OSWForwardTubeActualTemporalTransport
