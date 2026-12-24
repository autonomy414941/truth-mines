module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.FullNativePackets
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickEnergySpectrum

/-! Actual regularized Minkowski point vectors in the original OS Hilbert
space. Their mixed Gram uses the full independently regulated
Fourier--Laplace coefficient and the genuine absolute tuple. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Complex
open scoped Topology BigOperators NNReal InnerProductSpace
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

def firstSpace (v : Euclidean4) : SpatialGap := WithLp.toLp 2 (fun i : Fin 3 => v i.succ)

def absoluteNativeSpace {k : ℕ} (x : AbsoluteTuple (k+1)) : PacketSpace k :=
  (firstSpace (x 0),spaceGaps x)

def absoluteNativeTime {k : ℕ} (e : ℝ) (x : AbsoluteTuple (k+1)) : Fin k→ℂ :=
  shiftedTimes (realVectorCutoff (fun _ => e)) (absoluteRead k x)

theorem absoluteNativeTime_apply {k : ℕ} (e : ℝ) (x : AbsoluteTuple (k+1)) (i : Fin k) :
    absoluteNativeTime e x i=(e:ℂ)-I*timeGaps x i := by
  change (e:ℂ)+I*((-(x i.succ 0-x i.castSucc 0):ℝ):ℂ)=_
  rw [Complex.ofReal_neg, timeGaps]
  ring

theorem absoluteNativeTime_mem {k : ℕ} {e : ℝ} (he : 0<e) (x : AbsoluteTuple (k+1)) :
    absoluteNativeTime e x∈positiveProductTube k :=
  shiftedTimes_maps (realVectorCutoff_mem (fun _=>he)) _

def pointAnchor (e : ℝ) : ℝ≥0 := Real.toNNReal (e/2)

theorem pointAnchor_pos {e : ℝ} (he : 0<e) : 0<pointAnchor e := by
  rw [pointAnchor,Real.toNNReal_pos]; positivity

private theorem pointAnchor_coe {e : ℝ} (he : 0<e) : (pointAnchor e:ℝ)=e/2 :=
  Real.coe_toNNReal _ (by positivity)

def timePhase (t : ℝ) : ℂ := -I*(t:ℂ)

theorem timePhase_closed (t : ℝ) : timePhase t∈closedHalf := by
  change 0≤(-I*(t:ℂ)).re
  simp [Complex.mul_re]

private theorem intrinsic_phase_inner {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    (u v : Hilb h.reflectedTimeData) (t s : ℝ) :
    inner ℂ (intrinsicHol h.reflectedTimeData (timePhase t) u)
      (intrinsicHol h.reflectedTimeData (timePhase s) v) =
      inner ℂ u (intrinsicHol h.reflectedTimeData (timePhase (s-t)) v) := by
  let B := intrinsicHol h.reflectedTimeData
  have hS := intrinsicHol_semigroup h.reflectedTimeData
  have hStar : star (timePhase t)=timePhase (-t) := by
    simp [timePhase,Complex.conj_I]
  have hAdd : timePhase (-t)+timePhase s=timePhase (s-t) := by
    simp only [timePhase,Complex.ofReal_neg,Complex.ofReal_sub]; ring
  change inner ℂ (B (timePhase t) u) (B (timePhase s) v)=inner ℂ u (B (timePhase (s-t)) v)
  rw [←ContinuousLinearMap.adjoint_inner_right,←ContinuousLinearMap.star_eq_adjoint,
    hS.2.2.1 _ (timePhase_closed t),hStar,←mul_apply_eq_comp,
    ←hS.2.1 _ (timePhase_closed (-t)) _ (timePhase_closed s),hAdd]

/-- The two cutoff heights are genuinely independent; the middle gap is
their half-sum, matching the two actual positive anchor times. -/
def mixedRealCutoffs (m n : ℕ) (e d : ℝ) : Fin (m+(n+1))→ℝ :=
  Fin.append (fun _ : Fin m=>e) (Fin.cons ((e+d)/2) (fun _ : Fin n=>d))

theorem mixedRealCutoffs_pos {m n : ℕ} {e d : ℝ} (he : 0<e) (hd : 0<d) :
    mixedRealCutoffs m n e d∈positiveRealCutoffs (m+(n+1)) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simpa only [mixedRealCutoffs,Fin.append_left] using he
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa only [mixedRealCutoffs,Fin.append_right,Fin.cons_zero] using div_pos (add_pos he hd) (by norm_num : (0:ℝ)<2)
    · simpa only [mixedRealCutoffs,Fin.append_right,Fin.cons_succ] using hd

private theorem joined_space_gaps {m n : ℕ} (x : AbsoluteTuple (m+1)) (y : AbsoluteTuple (n+1)) :
    spaceGaps (normalizedJoinedSlots x y)=
      independentCutSpace (spaceGaps x) (firstSpace (y 0)-firstSpace (x 0)) (spaceGaps y) := by
  have h := normalized_joined_all_increments x y
  dsimp only at h
  funext j
  ext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simpa [spaceGaps,independentCutSpace,Fin.append_left,PiLp.neg_apply] using
      congrArg (fun v : Euclidean4=>v i.succ) (congrFun h (Fin.castAdd (n+1) j))
  · refine Fin.cases ?_ (fun j => ?_) j
    · simpa [spaceGaps,independentCutSpace,Fin.append_right,Fin.cons_zero,firstSpace] using
        congrArg (fun v : Euclidean4=>v i.succ) (congrFun h (Fin.natAdd m (0 : Fin (n+1))))
    · simpa [spaceGaps,independentCutSpace,Fin.append_right,Fin.cons_succ] using
        congrArg (fun v : Euclidean4=>v i.succ) (congrFun h (Fin.natAdd m j.succ))

private theorem joined_time_gaps {m n : ℕ} (x : AbsoluteTuple (m+1)) (y : AbsoluteTuple (n+1)) :
    timeGaps (normalizedJoinedSlots x y)=
      Fin.append (fun i : Fin m=>-timeGaps x i.rev)
        (Fin.cons ((y 0 0-x 0 0:ℝ):ℂ) (timeGaps y)) := by
  have h := normalized_joined_all_increments x y
  dsimp only at h
  funext j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · have hh := congrArg (fun v : Euclidean4=>v 0) (congrFun h (Fin.castAdd (n+1) j))
    simpa [timeGaps,Fin.append_left] using congrArg Complex.ofReal hh
  · refine Fin.cases ?_ (fun j => ?_) j
    · have hh := congrArg (fun v : Euclidean4=>v 0) (congrFun h (Fin.natAdd m (0 : Fin (n+1))))
      simpa [timeGaps,Fin.append_right,Fin.cons_zero] using congrArg Complex.ofReal hh
    · have hh := congrArg (fun v : Euclidean4=>v 0) (congrFun h (Fin.natAdd m j.succ))
      simpa [timeGaps,Fin.append_right,Fin.cons_succ] using congrArg Complex.ofReal hh

/-- The scalar cut is read by precisely the mixed cutoff vector and the
actual ordered absolute Minkowski tuple, without restrictions on the
signs of real Minkowski time differences. -/
private theorem absolute_mixed_read {m n : ℕ} (x : AbsoluteTuple (m+1)) (y : AbsoluteTuple (n+1))
    (e d : ℝ) :
    let c := (((e+d)/2:ℝ):ℂ)+timePhase (y 0 0-x 0 0)
    shiftedTimes (realVectorCutoff (mixedRealCutoffs m n e d))
        (absoluteRead (m+(n+1)) (normalizedJoinedSlots x y)) =
      independentCutTime (absoluteNativeTime e x) c (absoluteNativeTime d y) := by
  dsimp only
  have h := joined_time_gaps x y
  have hVal (i : Fin (m+(n+1))) : shiftedTimes (realVectorCutoff (mixedRealCutoffs m n e d))
      (absoluteRead (m+(n+1)) (normalizedJoinedSlots x y)) i =
      ((mixedRealCutoffs m n e d i:ℝ):ℂ)-I*timeGaps (normalizedJoinedSlots x y) i := by
    simp [shiftedTimes,absoluteRead,absoluteGapRead,timeGaps,realVectorCutoff,sub_eq_add_neg]; ring
  funext i
  rw [hVal,h]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [mixedRealCutoffs,Fin.append_left,independentCutTime,absoluteNativeTime_apply,star_sub,
      star_mul,Complex.star_def,Complex.conj_ofReal,Complex.conj_I]
    rw [show (starRingEnd ℂ) (timeGaps x j.rev)=timeGaps x j.rev from Complex.conj_ofReal _]
    ring
  · refine Fin.cases ?_ (fun j => ?_) j
    · simp only [mixedRealCutoffs,Fin.append_right,Fin.cons_zero,independentCutTime,timePhase]
      ring
    · simp only [mixedRealCutoffs,Fin.append_right,Fin.cons_succ,independentCutTime,absoluteNativeTime_apply]

/-- One absolute tuple with a positive internal regulator and a
half-anchor, transported by the actual imaginary-time unitary group. -/
def regulatedMinkowskiPoint {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    (W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData)
    {k : ℕ} (e : ℝ) (x : AbsoluteTuple (k+1)) : Hilb h.reflectedTimeData :=
  intrinsicHol h.reflectedTimeData (timePhase (x 0 0))
    (W k (pointAnchor e) (absoluteNativeSpace x) (absoluteNativeTime e x))


/-- The true mixed point Gram has left regulator e and right regulator d,
not an asserted norm limit along a single shared cutoff. -/
theorem regulated_point_gram {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {T : TimeTubeFamily}
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hW : FullNativePacketsData h T W)
    {m n : ℕ} {e d : ℝ} (he : 0<e) (hd : 0<d) (x : AbsoluteTuple (m+1)) (y : AbsoluteTuple (n+1)) :
    inner ℂ (regulatedMinkowskiPoint h W e x) (regulatedMinkowskiPoint h W d y) =
      absoluteValue T (m+(n+1)) (realVectorCutoff (mixedRealCutoffs m n e d)) (normalizedJoinedSlots x y) := by
  let p := absoluteNativeSpace x
  let q := absoluteNativeSpace y
  let l := absoluteNativeTime e x
  let r := absoluteNativeTime d y
  let a := pointAnchor e
  let b := pointAnchor d
  let c := (((e+d)/2:ℝ):ℂ)+timePhase (y 0 0-x 0 0)
  have hl : l∈positiveProductTube m := absoluteNativeTime_mem he x
  have hr : r∈positiveProductTube n := absoluteNativeTime_mem hd y
  have ha : 0<a := pointAnchor_pos he
  have hb : 0<b := pointAnchor_pos hd
  have hc : 0<c.re := by
    dsimp [c,timePhase]; simp [Complex.mul_re]; linarith
  have hcEq : realComplex a+realComplex b+timePhase (y 0 0-x 0 0)=c := by
    dsimp only [a,b,c,realComplex]
    rw [pointAnchor_coe he,pointAnchor_coe hd,←Complex.ofReal_add]
    congr 1; ring_nf
  change inner ℂ (intrinsicHol h.reflectedTimeData (timePhase (x 0 0)) (W m a p l))
    (intrinsicHol h.reflectedTimeData (timePhase (y 0 0)) (W n b q r))=_
  rw [intrinsic_phase_inner h]
  have hGap := fullGap_two_anchors h.reflectedTimeData (fun a=>W m a p l) (fun a=>W n a q r)
    (fun a s ha=>hW.advance m a s p l ha hl) (fun a s ha=>hW.advance n a s q r ha hr) ha hb
    (timePhase_closed (y 0 0-x 0 0))
  rw [←hGap,hcEq,hW.cut m n p q l r c hl hr hc]
  unfold absoluteValue
  rw [absolute_mixed_read,show (absoluteRead (m+(n+1)) (normalizedJoinedSlots x y)).2=
    spaceGaps (normalizedJoinedSlots x y) from rfl,joined_space_gaps]
  rfl

private theorem intrinsicHol_vacuum_fixed {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {z : ℂ} (hz : z∈closedHalf) :
    intrinsicHol h.reflectedTimeData z (intrinsicVacuum_reflected h.reflectedTimeData)=
      intrinsicVacuum_reflected h.reflectedTimeData := by
  unfold intrinsicHol
  exact Wick.TemporalSpectrum.evolution_fixes _ _ _ (intrinsicT_vacuum_reflected h.reflectedTimeData 1) hz

/-- The actual vacuum coefficient covers the empty left word without
introducing an auxiliary zero-packet state. -/
theorem regulated_point_vacuum {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {T : TimeTubeFamily}
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hW : FullNativePacketsData h T W)
    {m : ℕ} {e : ℝ} (he : 0<e) (x : AbsoluteTuple (m+1)) :
    inner ℂ (intrinsicVacuum_reflected h.reflectedTimeData) (regulatedMinkowskiPoint h W e x) =
      absoluteValue T m (realVectorCutoff (fun _=>e)) x := by
  have hS := intrinsicHol_semigroup h.reflectedTimeData
  rw [regulatedMinkowskiPoint,←ContinuousLinearMap.adjoint_inner_left,←ContinuousLinearMap.star_eq_adjoint,
    hS.2.2.1 _ (timePhase_closed _),intrinsicHol_vacuum_fixed h (star_mem_half (timePhase_closed _)),
    hW.vacuum m (pointAnchor e) (absoluteNativeSpace x) (absoluteNativeTime e x)
      (pointAnchor_pos he) (absoluteNativeTime_mem he x)]
  rfl

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
