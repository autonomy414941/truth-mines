module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerSpatialCluster
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.SchwartzBoundaryGram

/-! Spatial covariance of the genuine native packet and its regulated
Minkowski and Wightman full Schwartz word. -/
@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Complex MeasureTheory
open scoped Topology BigOperators NNReal InnerProductSpace SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry

def spatialPoint {n : ℕ} (X : Tuples n) (a : Euclidean4) : Tuples n :=
  X + fun _=>a

theorem spatialPoint_chamber {n : ℕ} {X : Tuples n}
    (hX : PositiveTimeChamber X) (a : Euclidean4) (ha : a 0=0) :
    PositiveTimeChamber (spatialPoint X a) := by
  constructor
  · intro i
    simpa [spatialPoint,ha] using hX.1 i
  · intro i j hij
    simpa [spatialPoint,ha] using hX.2 hij

def PointWord.spatial (w : PointWord) (a : Euclidean4) (ha : a 0=0) : PointWord :=
  ⟨w.1,⟨spatialPoint w.config a,spatialPoint_chamber w.2.property a ha⟩⟩


theorem actual_pointState_spatial {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    (w : PointWord) (a : Euclidean4) (ha : a 0=0) :
    intrinsicSpatialUnitary h.reflectedTimeData a ha (V w)=V (w.spatial a ha) := by
  let A := PointMasks.const w.config w.2.property
  let B : PointMasks (w.spatial a ha).config :=
    A.translate a (fun f hf=>translationTest_spatial_future a ha hf)
  have hMask (k : ℕ) :
      intrinsicSpatialUnitary h.reflectedTimeData a ha (maskVector h.reflectedTimeData A k)=
      maskVector h.reflectedTimeData B k := by
    simp only [maskVector,intrinsicSpatialUnitary_q,spatialPolynomial,wordPolynomial,
      realizePolynomial_single,one_smul]
    rfl
  apply tendsto_nhds_unique ?_ (hV.mask (w.spatial a ha) B)
  exact (((intrinsicSpatialUnitary h.reflectedTimeData a ha).continuous.tendsto _).comp
    (hV.mask w A)).congr' (Eventually.of_forall hMask)

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
attribute [local instance] absolute_volume_haar

def spatialPacket {k : ℕ} (p : PacketSpace k) (a : Euclidean4) : PacketSpace k :=
  (p.1+spatialPart a,p.2)

private theorem positiveRelativePointWord_spatial {k : ℕ} (a : ℝ≥0) (p : PacketSpace k)
    (t : Fin k→ℝ) (b : Euclidean4) (hb : b 0=0)
    (ha : 0<a) (ht : ∀ i,0<t i) :
    (positiveRelativePointWord a p.1 t p.2 ha ht).spatial b hb =
      positiveRelativePointWord a (spatialPacket p b).1 t (spatialPacket p b).2 ha ht := by
  refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
  funext j
  change anchoredPacket (spacetimePoint a p.1) t p.2 j+b=
    anchoredPacket (spacetimePoint a (p.1+spatialPart b)) t p.2 j
  have hShift : spacetimePoint a (p.1+spatialPart b)=spacetimePoint a p.1+b := by
    ext i
    refine Fin.cases ?_ (fun l=>?_) i
    · simp [spacetimePoint,hb]
    · simp [spacetimePoint,spatialPart]
  rw [hShift]
  simp only [anchoredPacket]
  abel

private theorem realSharpPacket_spatial {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    {k : ℕ} (a : ℝ≥0) (p : PacketSpace k) (t : Fin k→ℝ)
    (b : Euclidean4) (hb : b 0=0) (ha : 0<a) (ht : ∀ i,0<t i) :
    intrinsicSpatialUnitary h.reflectedTimeData b hb (realSharpPacket h V a p t)=
      realSharpPacket h V a (spatialPacket p b) t := by
  simp only [realSharpPacket,dite_eq_left ha,dite_eq_left ht]
  rw [←positiveRelativePointWord_spatial a p t b hb ha ht]
  exact actual_pointState_spatial h hV _ b hb

/-- The genuine complex packets retain the actual common spatial
translation, by their real trace and Hilbert-valued identity theorem. -/
theorem full_native_spatial {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hHol : ∀ m a,0<a → ∀ p,DifferentiableOn ℂ (W m a p) (positiveProductTube m))
    (hReal : ∀ m a p t,0<a → (∀ i,0<t i) →
      W m a p (realVectorCutoff t)=realSharpPacket h V a p t)
    {m : ℕ} (a : ℝ≥0) (ha : 0<a) (p : PacketSpace m)
    (b : Euclidean4) (hb : b 0=0) (z : Fin m→ℂ) (hz : z∈positiveProductTube m) :
    intrinsicSpatialUnitary h.reflectedTimeData b hb (W m a p z)=W m a (spatialPacket p b) z := by
  let U := intrinsicSpatialUnitary h.reflectedTimeData b hb
  apply eq_of_real_along_physical_vertical (positiveProductTube_open m)
    (F:=fun z=>U (W m a p z)) (G:=W m a (spatialPacket p b))
  · exact U.toContinuousLinearEquiv.differentiable.comp_differentiableOn (hHol m a ha p)
  · exact hHol m a ha (spatialPacket p b)
  · intro t ht
    have ht' : ∀ i,0<t i := fun i=>ht i
    rw [hReal m a p t ha ht',hReal m a (spatialPacket p b) t ha ht']
    exact realSharpPacket_spatial h hV a p t b hb ha ht'
  · intro t ht i
    change 0<(physicalVertical z ((t:ℂ)*I) i).re
    have hzi : 0<(z i).re := hz i
    simpa [physicalVertical,rayCutoff,realVectorCutoff,Complex.mul_re] using hzi

private theorem absoluteNativeTime_spatial {k : ℕ} (x : AbsoluteTuple (k+1))
    (e : ℝ) (b : Euclidean4) :
    absoluteNativeTime e (x+fun _=>b)=absoluteNativeTime e x := by
  funext i
  rw [absoluteNativeTime_apply,absoluteNativeTime_apply]
  simp [timeGaps,sub_eq_add_neg,add_assoc,add_left_comm,add_comm]

private theorem absoluteNativeSpace_spatial {k : ℕ} (x : AbsoluteTuple (k+1))
    (b : Euclidean4) :
    absoluteNativeSpace (x+fun _=>b)=spatialPacket (absoluteNativeSpace x) b := by
  apply Prod.ext
  · ext j
    rfl
  · funext i
    ext j
    simp [absoluteNativeSpace,spatialPacket,spaceGaps]

/-- Exact covariance at fixed positive cutoff, with the actual commuting
spatial unitary and Wick rotation on the original space. -/
theorem regulated_point_spatial {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hHol : ∀ m a,0<a → ∀ p,DifferentiableOn ℂ (W m a p) (positiveProductTube m))
    (hReal : ∀ m a p t,0<a → (∀ i,0<t i) →
      W m a p (realVectorCutoff t)=realSharpPacket h V a p t)
    {k : ℕ} {e : ℝ} (he : 0<e) (b : Euclidean4) (hb : b 0=0)
    (x : AbsoluteTuple (k+1)) :
    intrinsicSpatialUnitary h.reflectedTimeData b hb (regulatedMinkowskiPoint h W e x)=
      regulatedMinkowskiPoint h W e (x+fun _=>b) := by
  rw [regulatedMinkowskiPoint,regulatedMinkowskiPoint,
    intrinsicSpatialUnitary_hol h.reflectedTimeData b hb _ (timePhase_closed _),
    full_native_spatial h hV hHol hReal (pointAnchor e) (pointAnchor_pos he)
      (absoluteNativeSpace x) b hb _ (absoluteNativeTime_mem he x),
    absoluteNativeTime_spatial,absoluteNativeSpace_spatial]
  simp [hb]

/-- Translation of each genuinely full Schwartz test is represented
by the genuine unitary on its Bochner-integrated physical word. -/
theorem regulated_schwartz_spatial {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {V : PointWord→Hilb h.reflectedTimeData} (hV : NativeRealPacketsData h V)
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hHol : ∀ m a,0<a → ∀ p,DifferentiableOn ℂ (W m a p) (positiveProductTube m))
    (hReal : ∀ m a p t,0<a → (∀ i,0<t i) →
      W m a p (realVectorCutoff t)=realSharpPacket h V a p t)
    {e : ℝ} (he : 0<e) (b : Euclidean4) (hb : b 0=0) (n : ℕ) (f : Test n) :
    intrinsicSpatialUnitary h.reflectedTimeData b hb (regulatedSchwartzTest h W e n f)=
      regulatedSchwartzTest h W e n (actTest (Poincare.translate b) n f) := by
  cases n with
  | zero =>
    rw [regulatedSchwartzTest,regulatedSchwartzTest,map_smul,intrinsicSpatialUnitary_vacuum]
    congr 1
    rw [actTest_apply]
    congr 1
    exact Subsingleton.elim _ _
  | succ k =>
    rw [regulatedSchwartzTest,regulatedSchwartzTest]
    have hInt := (intrinsicSpatialUnitary h.reflectedTimeData b hb).toLinearIsometry.integral_comp_comm (μ:=volume)
      (fun x : AbsoluteTuple (k+1)=>f x • regulatedMinkowskiPoint h W e x)
    change (∫ x : AbsoluteTuple (k+1),intrinsicSpatialUnitary h.reflectedTimeData b hb
      (f x • regulatedMinkowskiPoint h W e x))=
      intrinsicSpatialUnitary h.reflectedTimeData b hb (∫ x : AbsoluteTuple (k+1),f x • regulatedMinkowskiPoint h W e x) at hInt
    rw [←hInt]
    simp_rw [map_smul,regulated_point_spatial h hV hHol hReal he b hb]
    let c : AbsoluteTuple (k+1) := fun _=>b
    calc
      _ = ∫ x, (actTest (Poincare.translate b) (k+1) f (x+c)) •
        regulatedMinkowskiPoint h W e (x+c) := by
        apply integral_congr_ae
        filter_upwards with x
        rw [actTest_apply]
        congr 1
        apply congrArg (f : AbsoluteTuple (k+1)→ℂ)
        funext j
        simp [Poincare.translate,Poincare.inverse_apply,Lorentz.identity,c]
      _ = _ := integral_add_right_eq_self (μ:=volume)
        (fun x : AbsoluteTuple (k+1)=>(actTest (Poincare.translate b) (k+1) f x) •
          regulatedMinkowskiPoint h W e x) c

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
