module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.CutEnvelope

/-! The native Hilbert stage on any recursively convexified scalar angle domain.
Every vector is still in the original reflection-positive Hilbert completion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Complex
open scoped Topology BigOperators NNReal InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

structure StageArityData {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    (A : (k : ℕ)→Set (Fin k→ℝ)) (M B : ℕ) (C : ℝ) (N k : ℕ)
    (J : (Fin k→SpatialGap)→(Fin k→ℂ)→ℂ) : Prop where
  analytic : ∀ x,AnalyticOnNhd ℂ (J x) (rightArgumentDomain (A k))
  joint : ContinuousOn (fun w : (Fin k→SpatialGap)×(Fin k→ℂ) => J w.1 w.2)
    (univ×ˢrightArgumentDomain (A k))
  trace : ∀ x t,(∀ i,0<t i) → J x (realVectorCutoff t)=actualRealSchwinger h t x
  bound : ∀ x e,0<e → ∀ z,z∈rightArgumentDomain (A k) →
    ‖J x (addCommonRealGap e z)‖≤stageEnvelope C B k N*
      (‖(1+∑ i,addCommonRealGap e z i)/(k:ℂ)‖*regulator k e*(1+‖x‖))^(M*k)

structure NativeStageData {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    (V : PointWord→Hilb h.reflectedTimeData)
    (A : (k : ℕ)→Set (Fin k→ℝ))
    (J : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ)
    (W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData) : Prop where
  holomorphic : ∀ m (a : ℝ≥0),0<a → ∀ p,DifferentiableOn ℂ (W m a p) (rightArgumentDomain (stateBase A m))
  real : ∀ m (a : ℝ≥0) p t,0<a → (∀ i,0<t i) →
    W m a p (realVectorCutoff t)=realSharpPacket h V a p t
  mixed : ∀ m n (a b : ℝ≥0) (p : PacketSpace m) (q : PacketSpace n) z w,
    0<a → 0<b → z∈rightArgumentDomain (stateBase A m) → w∈rightArgumentDomain (stateBase A n) →
    independentCutTime z (((a:ℝ)+(b:ℝ):ℝ):ℂ) w∈rightArgumentDomain (A (m+(n+1))) →
    inner ℂ (W m a p z) (W n b q w) =
      J (m+(n+1)) (independentCutSpace p.2 (q.1-p.1) q.2)
        (independentCutTime z (((a:ℝ)+(b:ℝ):ℝ):ℂ) w)
  advance : ∀ m (a s : ℝ≥0) p z,0<a → z∈rightArgumentDomain (stateBase A m) →
    W m (a+s) p z=intrinsicT_reflected h.reflectedTimeData s (W m a p z)
  joint : ∀ m,ContinuousOn (fun x : ℝ≥0×PacketSpace m×(Fin m→ℂ) =>
    W m x.1 x.2.1 x.2.2) (Ioi (0:ℝ≥0)×ˢ(univ×ˢrightArgumentDomain (stateBase A m)))

/-- The diagonal identity is the actual mixed Gram restricted to the
doubled reflected physical domain. -/
theorem NativeStageData.gram {F : ScalarFamily} {h : ScalarOSAnalyticInput F}
    {V : PointWord→Hilb h.reflectedTimeData} {A : (k : ℕ)→Set (Fin k→ℝ)}
    {J : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ}
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hW : NativeStageData h V A J W) (m : ℕ) (a : ℝ≥0) (p : PacketSpace m) (z : Fin m→ℂ)
    (ha : 0<a) (hz : z∈rightArgumentDomain (stateBase A m)) :
    inner ℂ (W m a p z) (W m a p z) =
      J (m+(m+1)) (independentCutSpace p.2 0 p.2)
        (independentCutTime z ((2*(a:ℝ):ℝ):ℂ) z) := by
  have hc : 0<(a:ℝ)+(a:ℝ) := add_pos ha ha
  have hZ : z∈packetStateAngleDomain (A (m+(m+1))) ((a:ℝ)+(a:ℝ)) := by
    rw [stateAngle_eq (A:=A) (m:=m) hc]; exact hz
  have hCut : independentCutTime z (((a:ℝ)+(a:ℝ):ℝ):ℂ) z∈rightArgumentDomain (A (m+(m+1))) :=
    by simpa only [insertPhysicalPacketCut_reflected] using hZ.2
  simpa only [sub_self,two_mul] using hW.mixed m m a a p p z z ha ha hz hz hCut

/-- The original packet Gram determines the subsequent native Hilbert stage.
For continuity one only needs the actual shared mixed-cut neighborhood of
each diagonal, not an assertion that every pair is in the old scalar stage. -/
theorem native_stage_from_trace {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    {A : (k : ℕ)→Set (Fin k→ℝ)} (hA : ∀ k,AngleProps (A k))
    {J : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ}
    (hJa : ∀ k,0<k → ∀ x,AnalyticOnNhd ℂ (J k x) (rightArgumentDomain (A k)))
    (hJc : ∀ k,0<k → ContinuousOn (fun w : (Fin k→SpatialGap)×(Fin k→ℂ) => J k w.1 w.2)
      (univ×ˢrightArgumentDomain (A k)))
    (hJr : ∀ k,0<k → ∀ x t,(∀ i,0<t i) → J k x (realVectorCutoff t)=actualRealSchwinger h t x) :
    ∃ W,NativeStageData h V A J W := by
  classical
  have E (m : ℕ) (a : ℝ≥0) (ha : 0<a) (p : PacketSpace m) :
      ∃ W : (Fin m→ℂ)→Hilb h.reflectedTimeData,
        DifferentiableOn ℂ W (rightArgumentDomain (stateBase A m)) ∧
        ∀ t : Fin m→ℝ,(∀ i,0<t i) → W (realVectorCutoff t)=realSharpPacket h V a p t := by
    have hk : 0<m+(m+1) := by omega
    obtain ⟨W,hW,hR⟩ := native_vector_exists_on_actual_cut h hV m a ha p
      (hA _).open' (fun _ hx _ hy => (hA _).solid hx hy) (hA _).zero
      (J _) (hJa _ hk) (hJr _ hk)
    have hc : 0<2*(a:ℝ) := mul_pos zero_lt_two ha
    rw [stateAngle_eq (A:=A) (m:=m) hc] at hW
    exact ⟨W,hW,hR⟩
  let W (m : ℕ) (a : ℝ≥0) (p : PacketSpace m) :=
    if ha : 0<a then (E m a ha p).choose else 0
  have hWa (m : ℕ) (a : ℝ≥0) (ha : 0<a) (p : PacketSpace m) :
      DifferentiableOn ℂ (W m a p) (rightArgumentDomain (stateBase A m)) := by
    rw [show W m a p=(E m a ha p).choose by simp only [W,dite_eq_left ha]]
    exact (E m a ha p).choose_spec.1
  have hWr (m : ℕ) (a : ℝ≥0) (p : PacketSpace m) (t : Fin m→ℝ)
      (ha : 0<a) (ht : ∀ i,0<t i) :
      W m a p (realVectorCutoff t)=realSharpPacket h V a p t := by
    rw [show W m a p=(E m a ha p).choose by simp only [W,dite_eq_left ha]]
    exact (E m a ha p).choose_spec.2 t ht
  have hG (m n : ℕ) (a b : ℝ≥0) (p : PacketSpace m) (q : PacketSpace n) (z : Fin m→ℂ) (w : Fin n→ℂ)
      (ha : 0<a) (hb : 0<b)
      (hz : z∈rightArgumentDomain (stateBase A m)) (hw : w∈rightArgumentDomain (stateBase A n))
      (hCut : independentCutTime z (((a:ℝ)+(b:ℝ):ℝ):ℂ) w∈rightArgumentDomain (A (m+(n+1)))) :
      inner ℂ (W m a p z) (W n b q w) = J (m+(n+1)) (independentCutSpace p.2 (q.1-p.1) q.2)
        (independentCutTime z (((a:ℝ)+(b:ℝ):ℝ):ℂ) w) := by
    let P := state_props hA m
    let Q := state_props hA n
    have hk : 0<m+(n+1) := by omega
    exact native_mixed_on_actual_cut h hV (hA _).open' P.open' Q.open'
      (fun _ hx _ hy => (hA _).solid hx hy) (fun _ hx _ hy => P.solid hx hy)
      (fun _ hx _ hy => Q.solid hx hy) (J _) (hJa _ hk) (hJr _ hk)
      ha hb p q (hWa m a ha p) (hWa n b hb q)
      (fun t ht => hWr m a p t ha ht) (fun t ht => hWr n b q t hb ht) hz hw hCut
  have hDiag (m : ℕ) (a : ℝ≥0) (z : Fin m→ℂ) (ha : 0<a) (hz : z∈rightArgumentDomain (stateBase A m)) :
      independentCutTime z (((a:ℝ)+(a:ℝ):ℝ):ℂ) z∈rightArgumentDomain (A (m+(m+1))) := by
    have hc : 0<(a:ℝ)+(a:ℝ) := add_pos ha ha
    have hZ : z∈packetStateAngleDomain (A (m+(m+1))) ((a:ℝ)+(a:ℝ)) := by
      rw [stateAngle_eq (A:=A) (m:=m) hc]; exact hz
    simpa only [insertPhysicalPacketCut_reflected] using hZ.2
  refine ⟨W,⟨hWa,hWr,hG,?_,?_⟩⟩
  · intro m a s p z ha hz
    let P := state_props hA m
    exact native_advance_on_actual_domain h hV P.open' (fun _ hx _ hy => P.solid hx hy)
      (W m) (hWa m) (hWr m) a s p z ha hz
  · intro m
    exact native_joint_on_actual_cut h m (hA _).open' (J _) (hJc _ (by omega))
      (hDiag m) (W m) (hG m m)

theorem native_stage_from_scalar {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    {A : (k : ℕ)→Set (Fin k→ℝ)} (hA : ∀ k,AngleProps (A k))
    {M B N : ℕ} {C : ℝ} {J : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ}
    (hJ : ∀ k,0<k → StageArityData h A M B C N k (J k)) :
    ∃ W,NativeStageData h V A J W :=
  native_stage_from_trace h hV hA (fun k hk=>(hJ k hk).analytic)
    (fun k hk=>(hJ k hk).joint) (fun k hk=>(hJ k hk).trace)

/-- The induction begins with the existing actual A1/P1, rather than a
replacement kernel or Hilbert space. -/
theorem first_native_stage {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData}
    {M B : ℕ} {C : ℝ}
    {J : (k : ℕ)→(Fin k→SpatialGap)→(Fin k→ℂ)→ℂ}
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hJ : ∀ k,0<k → FirstAngularArityData h V M B C k (J k))
    (hW : FirstNativePacketsData h V J W) :
    (∀ k,0<k → StageArityData h (angleStage 0) M B C 1 k (J k)) ∧
    NativeStageData h V (angleStage 0) J W := by
  refine ⟨fun k hk => ⟨(hJ k hk).analytic,(hJ k hk).joint,(hJ k hk).trace,(hJ k hk).bound⟩,
    ⟨?_,hW.real,?_,?_,?_⟩⟩
  · intro m
    rw [show stateBase (angleStage 0) m=firstPacketAngles m from stateBase_first m]
    exact hW.holomorphic m
  · intro m n a b p q z w ha hb hz hw _
    rw [show stateBase (angleStage 0) m=firstPacketAngles m from stateBase_first m] at hz
    rw [show stateBase (angleStage 0) n=firstPacketAngles n from stateBase_first n] at hw
    exact hW.gram m n a b p q z w ha hb hz hw
  · intro m
    rw [show stateBase (angleStage 0) m=firstPacketAngles m from stateBase_first m]
    exact hW.advance m
  · intro m
    rw [show stateBase (angleStage 0) m=firstPacketAngles m from stateBase_first m]
    exact hW.joint m

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
