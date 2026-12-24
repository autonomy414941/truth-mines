module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube.ApproximatePoint
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.CompactCutoff

/-! The full relativistic tube is the actual continuation of the
native OS time tube: match every real spatial/temporal gap and every
independent positive imaginary-time height, via compact Fourier tests
and the exact Schwartz cutoff limit. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Filter Complex Function MeasureTheory FourierTransform
open scoped Topology BigOperators ContDiff SchwartzMap FourierTransform InnerProductSpace
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwartzIntegration.CompactCutoff

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube

def realGaps (k : ℕ) (r : Tuples k) : ComplexGaps k := fun i μ=>(r i μ:ℂ)

def nativeSliceGaps (k : ℕ) (s : Fin k→ℝ) (r : Tuples k) : ComplexGaps k :=
  realGaps k r+heightGaps k s

theorem nativeSliceGaps_im (k : ℕ) (s : Fin k→ℝ) (r : Tuples k) (i : Fin k) :
    gapIm (nativeSliceGaps k s r) i=spacetimePoint (s i) 0 := by
  ext μ
  refine Fin.cases ?_ (fun j=>?_) μ
  · simp [nativeSliceGaps,realGaps,heightGaps,gapIm,Complex.mul_im]
  · simp [nativeSliceGaps,realGaps,heightGaps,gapIm,spacetimePoint]

theorem nativeSliceGaps_mem (k : ℕ) {s : Fin k→ℝ} (hs : ∀ i,0<s i) (r : Tuples k) :
    nativeSliceGaps k s r∈forwardTube k := by
  intro i
  rw [nativeSliceGaps_im]
  simpa [openForwardCone] using hs i

/-- Exact summation by parts between genuine absolute Fourier variables
and the consecutive physical four-vector gaps. -/
theorem inner_positiveAbsoluteLift (k : ℕ) (p : Flat (k+1)) (r : Tuples k) :
    inner ℝ p (flat (k+1) (positiveAbsoluteLift k r)) =
      ∑ i : Fin k,inner ℝ (suffixMomentumAfter (k+1) (i.val+1) p) (r i) := by
  calc
    _ = ∑ j : Fin (k+1),inner ℝ ((flat (k+1)).symm p j) (positiveAbsoluteLift k r j) := by
      rw [← (flat (k+1)).apply_symm_apply p,flat_inner_sum]
      simp
    _ = ∑ j : Fin (k+1), ∑ i : Fin k,
        if i.val<j.val then inner ℝ ((flat (k+1)).symm p j) (r i) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      simp [positiveAbsoluteLift,Fin.partialSum,List.sum_take_ofFn,inner_sum,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases h : i.val<j.val <;> simp [h]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [suffixMomentumAfter,sum_inner,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro j _
      simp [show i.val+1≤j.val ↔ i.val<j.val by omega]

theorem complexPhase_realGaps (k : ℕ) (r : Tuples k) (p : Flat (k+1)) :
    complexPhase k (realGaps k r) p=pointPhase (flat (k+1) (positiveAbsoluteLift k r)) p := by
  rw [complexPhase_apply,phaseValue,pointPhase_apply,inner_positiveAbsoluteLift]
  simp only [realGaps,PiLp.inner_apply,Real.inner_apply]
  push_cast
  ring

theorem complexPhase_nativeSlice (k : ℕ) (s : Fin k→ℝ) (r : Tuples k)
    (p : Flat (k+1)) :
    complexPhase k (nativeSliceGaps k s r) p=
      pointPhase (flat (k+1) (positiveAbsoluteLift k r)) p+temporalPhase k s p := by
  rw [nativeSliceGaps,map_add,ContinuousLinearMap.add_apply,complexPhase_realGaps,complexPhase_height]

/-- Exact identification on all native time slices; both the original
distribution and its complete Schwartz point-test limit are used. -/
theorem relativisticTubeValue_native_absolute {T : TimeTubeFamily} {U : DistributionFamily}
    (hU : FourierLaplaceBoundary T U) (hSpec : DistributionSpectrum U)
    (hCov : ∀ (g : Poincare) (n : ℕ) (f : Test n),U n (actTest g n f)=U n f)
    (k : ℕ) {s : Fin k→ℝ} (hs : ∀ i,0<s i) (r : Tuples k) :
    relativisticTubeValue U k (nativeSliceGaps k s r)=
      flatKernel T k s (flat (k+1) (positiveAbsoluteLift k r)) := by
  classical
  let w := nativeSliceGaps k s r
  let x := flat (k+1) (positiveAbsoluteLift k r)
  let D : 𝓢(Flat (k+1),ℂ)→L[ℂ]ℂ := flatMomentumDistribution U (k+1)
  have hw : w∈forwardTube k := nativeSliceGaps_mem k hs r
  obtain ⟨C,hC⟩ := exists_forwardConeChart hw
  obtain ⟨q,hq,_,hq1⟩ := exists_schwartz_one_on_compact
    (K:=({0}:Set (Flat (k+1)))) isCompact_singleton isOpen_univ (subset_univ _)
  have hq0 : q 0=1 := hq1 _ rfl
  let G (n : ℕ) := pointPacket q hq x (packetRadius n) (packetRadius_pos n)
  have hG (n : ℕ) : HasCompactSupport (G n:Flat (k+1)→ℂ) := pointPacket_compact _ _ _ _ _
  let f := C.packet w
  let fₙ (n : ℕ) := dilationSchwartzCutoff (q:Flat (k+1)→ℂ) hq q.smooth' f (packetRadius n)
  have hEq (n : ℕ) : absolutePair T k s (unflattenTest (k+1) (𝓕 (G n)))=D (fₙ n) := by
    rw [native_cutoff_compact_packet hU k hs (G n) (hG n)]
    change D (compactExp (G n) (hG n) (temporalPhase k s) 1)=D (fₙ n)
    rw [←C.remove_cutoff D (momentumConstraint_vanishing hU hSpec hCov k)
      (compactExp (G n) (hG n) (temporalPhase k s) 1)]
    congr 1
    ext p
    rw [SchwartzMap.smulLeftCLM_apply_apply C.cutoff_growth,
      dilationSchwartzCutoff_apply _ hq q.smooth' hq0 f,show f p=C.cutoff p*Complex.exp (complexPhase k w p) from C.packet_apply hC p]
    change C.cutoff p*(G n p*Complex.exp ((1:ℝ) • temporalPhase k s p))=
      q (packetRadius n • p)*(C.cutoff p*Complex.exp (complexPhase k w p))
    rw [one_smul,show G n p=q (packetRadius n • p)*Complex.exp (pointPhase x p) from pointPacket_apply _ _ _ _ _ _,
      show complexPhase k w p=pointPhase x p+temporalPhase k s p from complexPhase_nativeSlice k s r p,
      Complex.exp_add]
    ring
  obtain ⟨B,hB,N,hK⟩ := flatKernel_bound T k hs
  have hL : Tendsto (fun n=>absolutePair T k s (unflattenTest (k+1) (𝓕 (G n)))) atTop
      (𝓝 (flatKernel T k s x)) := by
    simp_rw [absolutePair_flatten]
    exact weighted_pointPacket_tendsto q hq hq0 x (flatKernel T k s) (flatKernel_continuous T k hs) B hB N hK
  have hR : Tendsto (fun n=>D (fₙ n)) atTop (𝓝 (D f)) :=
    D.continuous.continuousAt.tendsto.comp
      ((dilationSchwartzCutoff_tendsto (q:Flat (k+1)→ℂ) hq q.smooth' hq0 f).comp packetRadius_tendsto)
  have he := tendsto_nhds_unique (hL.congr' (Eventually.of_forall hEq)) hR
  rw [relativisticTubeValue_eq_chart hU hSpec hCov hw C hC]
  exact he.symm

/-- The equality on time slices uses precisely the input TimeTubeFamily
evaluation at each complex time and arbitrary real spatial gap. -/
theorem relativisticTubeValue_native {T : TimeTubeFamily} {U : DistributionFamily}
    (hU : FourierLaplaceBoundary T U) (hSpec : DistributionSpectrum U)
    (hCov : ∀ (g : Poincare) (n : ℕ) (f : Test n),U n (actTest g n f)=U n f)
    (k : ℕ) {s : Fin k→ℝ} (hs : ∀ i,0<s i)
    (t : Fin k→ℝ) (y : Fin k→SpatialGap) :
    relativisticTubeValue U k (nativeSliceGaps k s (relativeIncrement t y))=
      T.eval k (fun i=>(s i:ℂ)-I*(t i:ℂ)) y := by
  rw [relativisticTubeValue_native_absolute hU hSpec hCov k hs]
  unfold flatKernel
  rw [(flat (k+1)).symm_apply_apply]
  unfold absoluteValue
  congr 1
  · funext i
    have h := congrArg (fun p : Euclidean4=>p 0) (positiveAbsoluteLift_succ (relativeIncrement t y) i)
    change (positiveAbsoluteLift k (relativeIncrement t y) i.succ 0)-
      (positiveAbsoluteLift k (relativeIncrement t y) i.castSucc 0)=t i at h
    change (s i:ℂ)+I*((-(positiveAbsoluteLift k (relativeIncrement t y) i.succ 0-
      positiveAbsoluteLift k (relativeIncrement t y) i.castSucc 0):ℝ):ℂ)=_
    rw [h,Complex.ofReal_neg]
    ring
  · funext i
    ext μ
    have h := congrArg (fun p : Euclidean4=>p μ.succ) (positiveAbsoluteLift_succ (relativeIncrement t y) i)
    exact h

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.RelativisticTube
