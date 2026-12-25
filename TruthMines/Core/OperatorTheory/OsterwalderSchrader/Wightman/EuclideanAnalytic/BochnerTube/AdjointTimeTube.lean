module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.FullNativePackets

/-! The genuine conjugate reversal of the time-tube coefficients,
including the one-insertion vacuum coefficient. -/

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

private theorem fullGap_star {F : ScalarFamily} (h : ReflectedOSTimeData F) (u v : ℝ≥0→Hilb h)
    (hu : ∀ a t : ℝ≥0,0<a → u (a+t)=intrinsicT_reflected h t (u a))
    (hv : ∀ a t : ℝ≥0,0<a → v (a+t)=intrinsicT_reflected h t (v a))
    {z : ℂ} (hz : 0<z.re) :
    star (fullGap h u v z)=fullGap h v u (star z) := by
  let a := chosenAnchor z
  have ha : 0<a := chosenAnchor_pos hz
  have hza := chosenAnchor_valid hz
  have hzr : (star z).re=z.re := Complex.conj_re _
  have hShift : z-2*realComplex a∈closedHalf := by
    change 0≤(z-2*realComplex a).re
    simpa [realComplex] using sub_nonneg.mpr hza.le
  rw [fullGap_eq_of_anchor h u v hu hv ha hz hza.le,
    fullGap_eq_of_anchor h v u hv hu ha (by rw [hzr]; exact hz) (by rw [hzr]; exact hza.le),
    anchoredGap,anchoredGap]
  change (starRingEnd ℂ) (inner ℂ (u a) (intrinsicHol h (z-2*realComplex a) (v a)))=_
  rw [inner_conj_symm,←ContinuousLinearMap.adjoint_inner_right,
    ←ContinuousLinearMap.star_eq_adjoint,(intrinsicHol_semigroup h).2.2.1 _ hShift]
  congr 2
  simp [realComplex]

private theorem tube_eval_reindex (T : TimeTubeFamily) {m n : ℕ} (e : m=n)
    (z : Fin m→ℂ) (x : Fin m→SpatialGap) :
    T.eval n (fun i=>z (Fin.cast e.symm i)) (fun i=>x (Fin.cast e.symm i))=T.eval m z x := by
  subst n; rfl

/-- Every coefficient with at least two insertions has the true
conjugate reversed coefficient, because the two halves are swapped in
one and the same Hilbert Gram. -/
theorem time_tube_reverse_positive_arity {F : ScalarFamily} (h : ScalarOSAnalyticInput F)
    {T : TimeTubeFamily}
    {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hW : FullNativePacketsData h T W) {k : ℕ} (hk : 0<k)
    (z : Fin k→ℂ) (x : Fin k→SpatialGap) (hz : z∈positiveProductTube k) :
    star (T.eval k z x)=T.eval k (fun i=>star (z i.rev)) (fun i=>-x i.rev) := by
  cases k with
  | zero => omega
  | succ n =>
    let p : PacketSpace 0 := (0,0)
    let q : PacketSpace n := (x 0,fun i=>x i.succ)
    let l : Fin 0→ℂ := 0
    let r : Fin n→ℂ := fun i=>z i.succ
    have hl : l∈positiveProductTube 0 := fun i=>Fin.elim0 i
    have hr : r∈positiveProductTube n := fun i=>hz i.succ
    have hc : 0<(z 0).re := hz 0
    have hcr : 0<(star (z 0):ℂ).re := by rw [show (star (z 0):ℂ).re=(z 0).re from Complex.conj_re _]; exact hc
    have h₁ := hW.cut 0 n p q l r (z 0) hl hr hc
    have h₂ := hW.cut n 0 q p r l (star (z 0)) hr hl hcr
    have hA : T.eval (0+(n+1)) (independentCutTime l (z 0) r) (independentCutSpace p.2 (q.1-p.1) q.2)=
        T.eval (n+1) z x := by
      let eq := Nat.zero_add (n+1)
      rw [←tube_eval_reindex T eq]
      congr 1
      · funext i
        rw [show Fin.cast eq.symm i=Fin.natAdd 0 i from Fin.ext (by simp),independentCutTime,Fin.append_right]
        refine Fin.cases ?_ (fun i=>?_) i
        · simp
        · simp [r]
      · funext i
        rw [show Fin.cast eq.symm i=Fin.natAdd 0 i from Fin.ext (by simp),independentCutSpace,Fin.append_right]
        refine Fin.cases ?_ (fun i=>?_) i
        · simp [p,q]
        · simp [q]
    have hZ : independentCutTime r (star (z 0)) l=(fun i : Fin (n+1)=>star (z i.rev)) := by
      funext i
      refine Fin.addCases (fun j : Fin n=>?_) (fun j : Fin 1=>?_) i
      · simp only [independentCutTime,Fin.append_left,r]
        rw [show Fin.castAdd 1 j=j.castSucc from Fin.ext rfl,Fin.rev_castSucc]
      · refine Fin.cases ?_ (fun j=>Fin.elim0 j) j
        simp only [independentCutTime,Fin.append_right,Fin.cons_zero]
        rw [show Fin.natAdd n (0:Fin 1)=Fin.last n from Fin.ext (by simp),Fin.rev_last]
    have hX : independentCutSpace q.2 (p.1-q.1) p.2=(fun i : Fin (n+1)=>-x i.rev) := by
      funext i
      refine Fin.addCases (fun j : Fin n=>?_) (fun j : Fin 1=>?_) i
      · simp only [independentCutSpace,Fin.append_left,q]
        rw [show Fin.castAdd 1 j=j.castSucc from Fin.ext rfl,Fin.rev_castSucc]
      · refine Fin.cases ?_ (fun j=>Fin.elim0 j) j
        simp only [independentCutSpace,Fin.append_right,Fin.cons_zero,p,q,zero_sub]
        rw [show Fin.natAdd n (0:Fin 1)=Fin.last n from Fin.ext (by simp),Fin.rev_last]
    rw [←hA,←h₁,fullGap_star h.reflectedTimeData _ _
      (fun a b ha=>hW.advance 0 a b p l ha hl)
      (fun a b ha=>hW.advance n a b q r ha hr) hc,h₂,hZ,hX]

/-- One-insertion density is real by actual E2 Hermiticity. For arity
one the strict chronological condition is automatic, so the existing
real trace yields a constant density against any full Schwartz test. -/
theorem real_schwinger_onepoint_real {S : FlatScalarFamily} {F : ScalarFamily}
    (h : ScalarOSAnalyticInput F) (hReal : PrimitiveOSRealSliceData S h) :
    star (actualRealSchwinger h (0:Fin 0→ℝ) (0:Fin 0→SpatialGap)) =
      actualRealSchwinger h (0:Fin 0→ℝ) (0:Fin 0→SpatialGap) := by
  let c := actualRealSchwinger h (0:Fin 0→ℝ) (0:Fin 0→SpatialGap)
  have hChron (x : Tuples 1) : strictChronological x := by
    intro i j hij; omega
  have hEval (f : Test 1) : F 1 (fun _=>PUnit.unit) f=c*(∫ x,f x) := by
    have hf : ChronologicalFlat f := fun x hx => False.elim (hx (hChron x))
    rw [hReal.extension 1 _ ⟨f,hf.collisionFlat⟩,(hReal.trace 0 f hf).2]
    have hTime (x : Tuples 1) : relativeTimes x=(0:Fin 0→ℝ) := Subsingleton.elim _ _
    have hSpace (x : Tuples 1) : spaceGaps x=(0:Fin 0→SpatialGap) := Subsingleton.elim _ _
    simp_rw [hTime,hSpace]
    exact integral_const_mul _ _
  let x : Tuples 1 := fun _=>Wightman.spacetimePoint 1 0
  have hx : PositiveTimeChamber x := ⟨fun _=>by simp [x,Wightman.spacetimePoint],hChron x⟩
  let A := PointMasks.const x hx
  let f := A.test 0
  have hF : (∫ y,f y)=1 := by
    have hEq : (fun y : Flat 1=>f ((flat 1).symm y)) =
        fun y=>(((f ((flat 1).symm y)).re:ℝ):ℂ) := by
      funext y
      apply Complex.ext
      · simp
      · simpa only [Complex.ofReal_im] using A.real 0 y
    calc
      (∫ y,f y) = ∫ y : Flat 1,f ((flat 1).symm y) := by
        simpa only [ContinuousLinearEquiv.symm_apply_apply] using
          (flat_measurePreserving 1).integral_comp (flat 1).toHomeomorph.measurableEmbedding
            (fun y : Flat 1=>f ((flat 1).symm y))
      _ = _ := by rw [hEq,integral_complex_ofReal,A.mass]; norm_num
  let E := MeasurableEquiv.piCongrRight (fun _ : Fin 1=>timeFlip.toHomeomorph.toMeasurableEquiv)
  have hE : MeasurePreserving E := volume_preserving_pi (fun _ : Fin 1=>timeFlip.measurePreserving)
  have hAdj : (fun y : Tuples 1=>reflectedAdjoint timeFlip f y)=fun y=>star (f (E y)) := by
    funext y
    rw [reflectedAdjoint_apply]
    congr 2
    funext i
    rw [show i.rev=i from Subsingleton.elim _ _]
    rfl
  have hIntAdj : (∫ y,reflectedAdjoint timeFlip f y)=1 := by
    rw [hAdj]
    simp only [Complex.star_def,integral_conj,hE.integral_comp E.measurableEmbedding,f,hF]
    simp
  have hLeft := intrinsicVacuum_maskVector h.reflectedTimeData A 0
  have hRight := maskVector_intrinsicVacuum h.reflectedTimeData A 0
  have hh : star (F 1 (fun _=>PUnit.unit) f)=F 1 (fun _=>PUnit.unit) (reflectedAdjoint timeFlip f) := by
    rw [show F 1 (fun _=>PUnit.unit) f=inner ℂ (intrinsicVacuum_reflected h.reflectedTimeData)
      (maskVector h.reflectedTimeData A 0) from hLeft.symm]
    change (starRingEnd ℂ) (inner ℂ (intrinsicVacuum_reflected h.reflectedTimeData)
      (maskVector h.reflectedTimeData A 0))=_
    rw [inner_conj_symm,hRight]
  rw [hEval,hEval,hF,hIntAdj,mul_one] at hh
  exact hh

/-- All degrees, including the one-field vacuum coefficient, obey
the actual reversed conjugation inherited from Euclidean Hermiticity. -/
theorem time_tube_adjoint_reverse {S : FlatScalarFamily} {F : ScalarFamily}
    (h : ScalarOSAnalyticInput F) (hReal : PrimitiveOSRealSliceData S h)
    {T : TimeTubeFamily} {W : (m : ℕ)→ℝ≥0→PacketSpace m→(Fin m→ℂ)→Hilb h.reflectedTimeData}
    (hW : FullNativePacketsData h T W)
    (hTr : ∀ k x t,(∀ i,0<t i) → T.eval k (realVectorCutoff t) x=actualRealSchwinger h t x)
    (k : ℕ) (z : Fin k→ℂ) (x : Fin k→SpatialGap) (hz : z∈positiveProductTube k) :
    star (T.eval k z x)=T.eval k (fun i=>star (z i.rev)) (fun i=>-x i.rev) := by
  cases k with
  | zero =>
    have hE : T.eval 0 z x=actualRealSchwinger h (0:Fin 0→ℝ) (0:Fin 0→SpatialGap) := by
      rw [show z=realVectorCutoff (0:Fin 0→ℝ) from Subsingleton.elim _ _,show x=0 from Subsingleton.elim _ _]
      exact hTr 0 0 0 (fun i=>Fin.elim0 i)
    rw [show (fun i=>star (z i.rev))=z from Subsingleton.elim _ _,
      show (fun i=>-x i.rev)=x from Subsingleton.elim _ _,hE]
    exact real_schwinger_onepoint_real h hReal
  | succ k => exact time_tube_reverse_positive_arity h hW (by omega) z x hz

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube
