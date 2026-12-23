module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeCorrectedEndpointProbe
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

noncomputable section
open Set Filter Complex
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWPointJetsComplex OSWActualTemporalBoundary BorchersSchwartzProbe
open OSWForwardTubeActualKernel OSWForwardTubePolarMargin OSWForwardTubeRayGeometry
open OSWForwardTubeBoundarySupport OSWForwardTubeActualTemporalTransport OSWForwardTubeTemporalMatching
open OSWForwardTubeCorrectedEndpoint OSWForwardTubeAnalyticPairing

namespace OSWForwardTubeEuclideanClock

def complexClock (n : ℕ) : ℂ→L[ℂ] ComplexFlat n :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight
    (WithLp.toLp 2 (fun j : Fin n × Fin 4=>if j.2=0 then 1 else 0))

def realClock (n : ℕ) (r : ℝ) : Flat n :=
  flat n (fun _=>EuclideanSpace.single 0 r)

@[simp] theorem complexClock_apply (n : ℕ) (w : ℂ) (j : Fin n × Fin 4) :
    complexClock n w j=if j.2=0 then w else 0 := by
  by_cases hj : j.2=0 <;> simp [complexClock,PiLp.smul_apply,smul_eq_mul,hj]

@[simp] theorem realClock_apply (n : ℕ) (r : ℝ) (j : Fin n × Fin 4) :
    realClock n r j=if j.2=0 then r else 0 := by
  change EuclideanSpace.single (0:Fin 4) r j.2=_
  by_cases hj : j.2=0 <;> simp [hj]

theorem imaginary_add_clock (n : ℕ) (z : ComplexFlat n) (w : ℂ) :
    imaginary n (z+complexClock n w)=imaginary n z+realClock n w.im := by
  ext ⟨i,j⟩
  by_cases hj : j=0 <;> simp [imaginary,PiLp.add_apply,Complex.add_im,hj]

private theorem timeGaps_add_clock {k : ℕ} (X : Tuples (k+1)) (r : ℝ) :
    timeGaps (X+(fun _=>EuclideanSpace.single 0 r))=timeGaps X := by
  funext i
  simp [timeGaps,Pi.add_apply,PiLp.add_apply]

private theorem spaceGaps_add_clock {k : ℕ} (X : Tuples (k+1)) (r : ℝ) :
    spaceGaps (X+(fun _=>EuclideanSpace.single 0 r))=spaceGaps X := by
  funext i
  ext j
  simp [spaceGaps,Pi.add_apply,PiLp.add_apply,Fin.succ_ne_zero]

theorem forwardImaginary_clock {k : ℕ} {y : Flat (k+1)} (hy : ForwardImaginary k y) (r : ℝ) :
    ForwardImaginary k (y+realClock (k+1) r) := by
  rw [ForwardImaginary] at hy ⊢
  simp only [realClock,map_add,ContinuousLinearEquiv.symm_apply_apply,Pi.add_apply,add_sub_add_right_eq_sub]
  exact hy

theorem rayPoint_add_realClock (n : ℕ) (x y : Flat n) (t s : ℝ) :
    rayPoint n x y t+complexClock n (s:ℂ)=rayPoint n (x+realClock n s) y t := by
  ext ⟨i,j⟩
  by_cases h : j=0 <;> simp [rayPoint,PiLp.add_apply,ofReal_add,h] <;> ring

theorem flatRegulator_clock {F : ScalarFamily} (K : TemperedSchwingerTimeTube F) (k : ℕ)
    (e : Fin k→ℝ) (x : Flat (k+1)) (s : ℝ) :
    flatRegulator K k e (x+realClock (k+1) s)=flatRegulator K k e x := by
  simp only [flatRegulator,map_add,realClock,ContinuousLinearEquiv.symm_apply_apply,
    timeGaps_add_clock,spaceGaps_add_clock]

/-- Restore the absolute Euclidean clock without choosing a
second function outside the ordered tube. This uses analytic
uniqueness along the common complex clock line. -/
theorem canonicalFullKernel_complexClock {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W) {k : ℕ}
    (x : Flat (k+1)) (v : Fin k→ℝ) (hv : ∀ i,0<v i) {t : ℝ} (ht : 0<t) (w : ℂ) :
    canonicalFullKernel W k (rayPoint (k+1) x (positiveTimeDirection v) t+complexClock (k+1) w)=
      canonicalFullKernel W k (rayPoint (k+1) x (positiveTimeDirection v) t) := by
  let z := rayPoint (k+1) x (positiveTimeDirection v) t
  let H (w : ℂ) := canonicalFullKernel W k (z+complexClock (k+1) w)
  have hz : z∈forwardTube k := rayPoint_in_forwardTube x _ (positiveTimeDirection_forward hv) ht
  have hm (w : ℂ) : z+complexClock (k+1) w∈forwardTube k := by
    change ForwardImaginary k (imaginary (k+1) (z+complexClock (k+1) w))
    rw [imaginary_add_clock]
    exact forwardImaginary_clock hz w.im
  have hAff : Differentiable ℂ (fun w : ℂ=>z+complexClock (k+1) w) :=
    (differentiable_const z).add (complexClock (k+1)).differentiable
  have hD : Differentiable ℂ H := fun w=>
    ((actual_os_forwardTube_holomorphic hW hInv k).differentiableAt
      ((forwardTube_open k).mem_nhds (hm w))).comp w (hAff w)
  have hr (s : ℝ) : H (s:ℂ)=canonicalFullKernel W k z := by
    change forwardLaplace _ _=forwardLaplace _ _
    rw [show z+complexClock (k+1) (s:ℂ)=
      rayPoint (k+1) (x+realClock (k+1) s) (positiveTimeDirection v) t by
      exact rayPoint_add_realClock _ _ _ _ _,
      forwardLaplace_temporal_match hW hInv v hv (x+realClock (k+1) s) ht,
      flatRegulator_clock,forwardLaplace_temporal_match hW hInv v hv x ht]
  have hCl : (0:ℂ)∈closure ({u : ℂ | H u=canonicalFullKernel W k z} \ {0}) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    let s : ℝ := ε/2
    have hs : 0<s := by dsimp [s]; positivity
    have hS : (s:ℂ)∈{u : ℂ | H u=canonicalFullKernel W k z} \ ({0}:Set ℂ) :=
      ⟨hr s,by simpa using hs.ne'⟩
    refine ⟨(s:ℂ),hS,?_⟩
    simp only [dist_zero_left,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    dsimp [s]; linarith
  have hA := (Complex.analyticOnNhd_iff_differentiableOn isOpen_univ).mpr hD.differentiableOn
  have hEq : H=(fun _=>canonicalFullKernel W k z) :=
    hA.eq_of_frequently_eq analyticOnNhd_const (mem_closure_ne_iff_frequently_within.mp hCl)
  exact congrFun hEq w

end OSWForwardTubeEuclideanClock
