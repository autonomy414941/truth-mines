module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.RegulatedSchwartzGram
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.AdjointTimeTube

/-! The genuine adjoint of full Schwartz regularized vacuum coefficients. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Complex MeasureTheory
open scoped Topology BigOperators NNReal InnerProductSpace SchwartzMap
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.ComplexTime
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.AbsoluteNormalization
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.PointGramGeometry

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube

attribute [local instance] absolute_volume_haar

private theorem reversed_time_gaps {k : ℕ} (x : AbsoluteTuple (k+1)) (i : Fin k) :
    timeGaps (fun j=>x j.rev) i = -timeGaps x i.rev := by
  simp only [timeGaps,Fin.rev_succ,Fin.rev_castSucc]
  push_cast
  ring

private theorem reversed_space_gaps {k : ℕ} (x : AbsoluteTuple (k+1)) (i : Fin k) :
    spaceGaps (fun j=>x j.rev) i = -spaceGaps x i.rev := by
  ext j
  simp [spaceGaps,PiLp.neg_apply,Fin.rev_succ,Fin.rev_castSucc]

private theorem reversed_native_time {k : ℕ} (x : AbsoluteTuple (k+1)) (e : ℝ) (i : Fin k) :
    absoluteNativeTime e (fun j=>x j.rev) i=star (absoluteNativeTime e x i.rev) := by
  rw [absoluteNativeTime_apply,absoluteNativeTime_apply,reversed_time_gaps]
  simp only [Complex.star_def,map_sub,map_mul,Complex.conj_ofReal,
    Complex.conj_I,timeGaps]
  ring

/-- Conjugate reversal at the symmetric positive cutoff, valid even
for the one-insertion coefficient. -/
theorem absoluteValue_reverse {S : FlatScalarFamily} {F : ScalarFamily}
    (h : ScalarOSAnalyticInput F) (hReal : PrimitiveOSRealSliceData S h)
    {T : TimeTubeFamily}
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hW : FullNativePacketsData h T W)
    (hTr : ∀ k x t,(∀ i,0<t i) → T.eval k (realVectorCutoff t) x=actualRealSchwinger h t x)
    {e : ℝ} (he : 0<e) (k : ℕ) (x : AbsoluteTuple (k+1)) :
    star (absoluteValue T k (realVectorCutoff (fun _=>e)) x)=
      absoluteValue T k (realVectorCutoff (fun _=>e)) (fun i=>x i.rev) := by
  change star (T.eval k (absoluteNativeTime e x) (spaceGaps x))=
    T.eval k (absoluteNativeTime e (fun i=>x i.rev)) (spaceGaps (fun i=>x i.rev))
  rw [time_tube_adjoint_reverse h hReal hW hTr k _ _ (absoluteNativeTime_mem he x)]
  congr 1
  · funext i
    exact (reversed_native_time x e i).symm
  · funext i
    exact (reversed_space_gaps x i).symm

/-- The corresponding genuine full Schwartz adjoint, using the exact
measure-preserving reversal of the absolute tuple. -/
theorem absolutePair_reverse {S : FlatScalarFamily} {F : ScalarFamily}
    (h : ScalarOSAnalyticInput F) (hReal : PrimitiveOSRealSliceData S h)
    {T : TimeTubeFamily}
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hW : FullNativePacketsData h T W)
    (hTr : ∀ k x t,(∀ i,0<t i) → T.eval k (realVectorCutoff t) x=actualRealSchwinger h t x)
    {e : ℝ} (he : 0<e) (k : ℕ) (f : Test (k+1)) :
    absolutePair T k (fun _=>e) (reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f)=
      star (absolutePair T k (fun _=>e) f) := by
  let E := MeasurableEquiv.piCongrLeft (fun _ : Fin (k+1)=>Euclidean4) Fin.revPerm
  have hE : MeasurePreserving E volume volume :=
    volume_measurePreserving_piCongrLeft (fun _ : Fin (k+1)=>Euclidean4) Fin.revPerm
  have hER (x : AbsoluteTuple (k+1)) : E x = fun i=>x i.rev := by
    funext i
    have he := MeasurableEquiv.piCongrLeft_apply_apply
      (β:=fun _ : Fin (k+1)=>Euclidean4) Fin.revPerm x i.rev
    simpa only [Fin.revPerm_apply,Fin.rev_rev,E] using he
  rw [absolutePair_value,absolutePair_value]
  rw [←hE.integral_comp' (fun x=>absoluteValue T k (realVectorCutoff (fun _=>e)) x*
    reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f x)]
  rw [Complex.star_def,←integral_conj]
  apply integral_congr_ae
  filter_upwards with x
  rw [hER,←absoluteValue_reverse h hReal hW hTr he k x,reflectedAdjoint_apply]
  simp [Fin.rev_rev,map_mul]

/-- Exact right-vacuum coefficient on a genuinely full Schwartz word. -/
theorem regulated_schwartz_right_vacuum {S : FlatScalarFamily} {F : ScalarFamily}
    (h : ScalarOSAnalyticInput F) (hReal : PrimitiveOSRealSliceData S h)
    {T : TimeTubeFamily}
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hW : FullNativePacketsData h T W)
    (hTr : ∀ k x t,(∀ i,0<t i) → T.eval k (realVectorCutoff t) x=actualRealSchwinger h t x)
    {k : ℕ} {e : ℝ} (he : 0<e) (f : Test (k+1)) :
    inner ℂ (regulatedSchwartzTest h W e (k+1) f) (intrinsicVacuum_reflected h.reflectedTimeData)=
      absolutePair T k (fun _=>e) (reflectedAdjoint (LinearIsometryEquiv.refl ℝ Euclidean4) f) := by
  rw [←inner_conj_symm,regulated_schwartz_vacuum h hW he f,
    absolutePair_reverse h hReal hW hTr he k f]
  rfl

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
