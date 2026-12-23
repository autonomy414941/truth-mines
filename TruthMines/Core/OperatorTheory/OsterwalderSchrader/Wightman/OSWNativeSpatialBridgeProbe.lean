
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWSpatialMasksProbe
import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWActualGradedEnergyProbe

noncomputable section
open Set Filter MeasureTheory Complex
open scoped Topology SchwartzMap InnerProductSpace NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open OSWPointGramGeometry OSWPointJetsComplex OSWRotatedCut OSWForwardAtlas OSWAbsoluteNormalization
open OSWIntrinsicSpatial OSWSpatialMasks OSWRealRelativePacket

namespace OSWNativeSpatial
set_option maxHeartbeats 675000

/-- Any realization obtained as the strong limit of the original
normalized point tests has the canonical spatial translation law. -/
theorem actual_real_point_spatial {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (V : PointWord→Hilb h.reflectedTimeData)
    (hMask : ∀ w,Tendsto (maskVector h.reflectedTimeData (PointMasks.const w.config w.2.property))
      atTop (𝓝 (V w)))
    (a : Euclidean4) (ha : a 0=0) (w : PointWord) :
    intrinsicSpatial h.reflectedTimeData a ha (V w)=V (spatialPoint w a ha) := by
  obtain ⟨K,V',hV',_,hMask',hL⟩ := corrected_OS_advance_covariant_real_point_states h.analyticInput
  have hVV (q : PointWord) : V q=V' q := tendsto_nhds_unique (hMask q) (hMask' q)
  have hGerm (q v : PointWord) : ∃ (A : Set (Flat ((q.1+1)+(v.1+1))))
      (b : Flat ((q.1+1)+(v.1+1)) → ℂ), IsOpen A ∧ cutCenter q v∈A ∧
      Continuous b ∧ b (cutCenter q v)=K q v ∧
      ∀ f : 𝓢(Flat ((q.1+1)+(v.1+1)),ℂ), tsupport (f : Flat ((q.1+1)+(v.1+1))→ℂ)⊆A →
        flatSchwinger F _ f=∫ z,b z*f z := by
    obtain ⟨U,g,hU,hX,hG,_,hK,hEval⟩ := hL q v
    let n := (q.1+1)+(v.1+1)
    let E : Flat n≃ₗᵢ[ℝ]Eucl (n*4) := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ finProdFinEquiv
    let b : Flat n→ℂ := g ∘ E
    refine ⟨E ⁻¹' U,b,hU.preimage E.continuous,hX,hG.comp E.continuous,hK,fun f hf=>?_⟩
    let φ := coordinatePull E.symm.toContinuousLinearEquiv 0 f
    have hφ (y : Eucl (n*4)) : φ y=f (E.symm y) := by
      simp only [φ,coordinatePull_apply,LinearIsometryEquiv.coe_toContinuousLinearEquiv,add_zero]
    have hS : tsupport (φ : Eucl (n*4)→ℂ)⊆U := by
      rw [coordinatePull_tsupport]
      intro y hy
      have hy' : E.symm y∈tsupport (f : Flat n→ℂ) := by
        simpa only [mem_preimage,LinearIsometryEquiv.coe_toContinuousLinearEquiv,add_zero] using hy
      have e := hf hy'
      change E (E.symm y)∈U at e
      rwa [LinearIsometryEquiv.apply_symm_apply] at e
    have e : canonicalAbsoluteDistribution F n φ=flatSchwinger F n f := by
      change F n _ (coordinatePull (canonicalAbsoluteCoords n) 0 φ)=
        F n _ (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (flat n) f)
      congr 1
      ext y
      rw [coordinatePull_apply,add_zero,hφ,SchwartzMap.compCLMOfContinuousLinearEquiv_apply]
      change f (E.symm (E (flat n y)))=f (flat n y)
      rw [LinearIsometryEquiv.symm_apply_apply]
    rw [←e,hEval φ hS]
    refine ((E.measurePreserving.integral_comp E.toHomeomorph.measurableEmbedding
      (fun y=>g y*φ y)).symm).trans ?_
    congr 1
    funext z
    rw [hφ,LinearIsometryEquiv.symm_apply_apply]
    rfl
  rw [hVV,hVV]
  exact real_point_states_spatial_covariant h.reflectedTimeData K V' hV' hMask' hGerm w a ha

def spatialPart (a : Euclidean4) : SpatialGap := WithLp.toLp 2 (fun j : Fin 3=>a j.succ)

private theorem relativePoint_spatial {m : ℕ} (a : Euclidean4) (ha : a 0=0) (e : ℝ) (he : 0<e)
    (p : PacketSpace m) (t : Fin m→ℝ) (ht : ∀ i,0<t i) :
    spatialPoint (positiveRelativePointWord e p.1 t p.2 he ht) a ha =
      positiveRelativePointWord e (p.1-spatialPart a) t p.2 he ht := by
  have eIn : spacetimeIncrement e (p.1-spatialPart a) = spacetimeIncrement e p.1-a := by
    ext j
    refine Fin.cases ?_ (fun i=>?_) j
    · change e=e-a 0
      rw [ha,sub_zero]
    · rfl
  have eCfg :
      OSWRealRelativePacket.accumulate (spacetimeIncrement e p.1) t p.2 - (fun _=>a) =
        OSWRealRelativePacket.accumulate (spacetimeIncrement e (p.1-spatialPart a)) t p.2 := by
    funext j
    unfold OSWRealRelativePacket.accumulate
    rw [eIn]
    change spacetimeIncrement e p.1 + _ - a = spacetimeIncrement e p.1 - a + _
    abel
  have hh : (spatialPoint (positiveRelativePointWord e p.1 t p.2 he ht) a ha).1 =
      (positiveRelativePointWord e (p.1-spatialPart a) t p.2 he ht).1 := rfl
  apply Sigma.ext hh
  exact (Subtype.ext eCfg).heq

private theorem realSharpPacket_spatial {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    (V : PointWord→Hilb h.reflectedTimeData)
    (hMask : ∀ w,Tendsto (maskVector h.reflectedTimeData (PointMasks.const w.config w.2.property))
      atTop (𝓝 (V w)))
    (a : Euclidean4) (ha : a 0=0) {m : ℕ} (e : ℝ≥0) (he : 0<e)
    (p : PacketSpace m) (t : Fin m→ℝ) (ht : ∀ i,0<t i) :
    intrinsicSpatial h.reflectedTimeData a ha (realSharpPacket h.analyticInput V e p t) =
      realSharpPacket h.analyticInput V e (p.1-spatialPart a,p.2) t := by
  simp only [realSharpPacket,dif_pos he,dif_pos ht]
  rw [actual_real_point_spatial h V hMask]
  exact congrArg V (relativePoint_spatial a ha (e:ℝ) (show (0:ℝ)<(e:ℝ) from he) p t ht)

/-- The actual holomorphic state on every product time chart respects
the spatial shift of the whole packet. Only its spatial anchor moves. -/
theorem actual_native_spatial_covariance {F : ScalarFamily} (h : CorrectedScalarOSAxioms F)
    {K : TemperedSchwingerTimeTube F} (U : NativeWholeTimeStates h.analyticInput K)
    (V : PointWord→Hilb h.reflectedTimeData)
    (hMask : ∀ w,Tendsto (maskVector h.reflectedTimeData (PointMasks.const w.config w.2.property))
      atTop (𝓝 (V w)))
    (hReal : ∀ (m : ℕ) (e : ℝ≥0), 0<e → ∀ (p : PacketSpace m) (t : Fin m→ℝ),
      (∀ i,0<t i) → U.val m e p (OSWPhysicalChartGlue.realPoint t)=realSharpPacket h.analyticInput V e p t)
    (a : Euclidean4) (ha : a 0=0) {m : ℕ} (e : ℝ≥0) (he : 0<e) (p : PacketSpace m)
    {z : Fin m→ℂ} (hz : z∈positiveProductTube m) :
    intrinsicSpatial h.reflectedTimeData a ha (U.val m e p z) =
      U.val m e (p.1-spatialPart a,p.2) z := by
  let A : Set (Fin m→ℝ) := univ
  have eA : rightArgumentDomain A=positiveProductTube m := by
    ext z
    simp [rightArgumentDomain,positiveProductTube,A]
  have h₁ : DifferentiableOn ℂ (fun z=>intrinsicSpatial h.reflectedTimeData a ha (U.val m e p z))
      (rightArgumentDomain A) := by
    rw [eA]
    exact (intrinsicSpatial h.reflectedTimeData a ha).differentiable.comp_differentiableOn (U.hol m e he p)
  have h₂ : DifferentiableOn ℂ (U.val m e (p.1-spatialPart a,p.2)) (rightArgumentDomain A) := by
    rw [eA]
    exact U.hol m e he _
  have eR := actual_mixed_cut_overlap (A:=A) (B:=A) isOpen_univ isOpen_univ
    (fun _ _ _ _ => mem_univ _) (fun _ _ _ _ => mem_univ _) h₁ h₂ (by
      intro t ht
      have ht' : ∀ i,0<t i := by
        have e := ht.1
        rw [eA] at e
        exact fun i=>by simpa only [OSWPhysicalChartGlue.realPoint,Complex.ofReal_re] using e i
      rw [hReal m e he p t ht',hReal m e he _ t ht']
      exact realSharpPacket_spatial h V hMask a ha e he p t ht')
  rw [eA] at eR
  exact eR ⟨hz,hz⟩

#print axioms actual_real_point_spatial
#print axioms actual_native_spatial_covariance
end OSWNativeSpatial
