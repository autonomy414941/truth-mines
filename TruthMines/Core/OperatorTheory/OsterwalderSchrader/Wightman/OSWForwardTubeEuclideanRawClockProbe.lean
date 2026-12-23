import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.OSWForwardTubeEuclideanClockProbe

noncomputable section
open Set Filter Complex
open scoped Topology ContDiff SchwartzMap FourierTransform BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open OSWPointJetsComplex OSWActualTemporalBoundary BorchersSchwartzProbe
open OSWForwardTubeActualKernel OSWForwardTubePolarMargin OSWForwardTubeRayGeometry
open OSWForwardTubeBoundarySupport OSWForwardTubeActualTemporalTransport OSWForwardTubeTemporalMatching
open OSWForwardTubeCorrectedEndpoint OSWForwardTubeAnalyticPairing OSWForwardTubeEuclideanClock

namespace OSWForwardTubeEuclideanRawClock

private theorem chronological_lift_clock {k : ℕ} (X : Tuples (k+1)) (i : Fin (k+1)) :
    (absoluteWickGapChart k).lift (fun i=>X i.succ 0-X i.castSucc 0) i 0=X 0 0-X i 0 := by
  let v (i : Fin k) := X i.succ 0-X i.castSucc 0
  let G := absoluteWickGapChart k
  change G.lift v i 0=_
  have hRead := G.read_lift v
  have hGap (i : Fin k) : -(G.lift v i.succ 0-G.lift v i.castSucc 0)=v i :=
    congrFun (congrArg Prod.fst hRead) i
  induction i using Fin.induction with
  | zero =>
    change -(∑ j ∈ Finset.univ.filter (fun j : Fin k=>j.val<(0:Fin (k+1)).val),v j)=_
    simp
  | succ i ih =>
    dsimp [v] at hGap
    linarith [hGap i]

private theorem lift_space_zero {k : ℕ} (v : Fin k→ℝ) (i : Fin (k+1)) (j : Fin 3) :
    (absoluteWickGapChart k).lift v i j.succ=0 := by
  rfl

/-- The ordinary, uncentered Wick embedding, with unchanged spatial
coordinates and every Euclidean clock put on the imaginary axis. -/
def rawWickPoint (n : ℕ) (X : Tuples n) : ComplexFlat n :=
  WithLp.toLp 2 fun (ij : Fin n × Fin 4)=>
    if ij.2=0 then (X ij.1 0:ℂ)*Complex.I else (X ij.1 ij.2:ℂ)

theorem rawWickPoint_eq {k : ℕ} (X : Tuples (k+1)) :
    rawWickPoint (k+1) X=centeredWickPoint X+complexClock (k+1) ((X 0 0:ℂ)*Complex.I) := by
  have ht (i : Fin (k+1)) : (positiveTimeDirection (fun j=>X j.succ 0-X j.castSucc 0)) (i,0)=X i 0-X 0 0 := by
    change -((absoluteWickGapChart k).lift _ i 0) = _
    rw [chronological_lift_clock,neg_sub]
  have hs (i : Fin (k+1)) (j : Fin 3) : (positiveTimeDirection (fun ℓ=>X ℓ.succ 0-X ℓ.castSucc 0)) (i,j.succ)=0 := by
    change -((absoluteWickGapChart k).lift (fun ℓ : Fin k=>X ℓ.succ 0-X ℓ.castSucc 0) i j.succ) = _
    rw [lift_space_zero,neg_zero]
  ext ⟨i,j⟩
  refine Fin.cases ?_ (fun j=>?_) j
  · have H : (flat (k+1) (fun ℓ=>
          WithLp.toLp 2 (Fin.cons 0 (fun s : Fin 3=>X ℓ s.succ)))) (i,0)=0 := rfl
    change (X i 0:ℂ)*Complex.I =
      ((0:ℝ):ℂ)+((1*((positiveTimeDirection (fun j=>X j.succ 0-X j.castSucc 0)) (i,0)):ℝ):ℂ)*Complex.I+
        complexClock (k+1) ((X 0 0:ℂ)*Complex.I) (i,0)
    rw [ht]
    simp [one_mul,Complex.ofReal_sub,Complex.ofReal_zero,complexClock_apply]
    ring
  · change (X i j.succ:ℂ) =
      (X i j.succ:ℂ)+((1*((positiveTimeDirection (fun j=>X j.succ 0-X j.castSucc 0)) (i,j.succ)):ℝ):ℂ)*Complex.I+
        complexClock (k+1) ((X 0 0:ℂ)*Complex.I) (i,j.succ)
    simp [hs,Fin.succ_ne_zero]

theorem rawWickPoint_forward_iff {k : ℕ} (X : Tuples (k+1)) :
    rawWickPoint (k+1) X∈forwardTube k ↔ StrictMono (fun i=>X i 0) := by
  change ForwardImaginary k (imaginary (k+1) (rawWickPoint (k+1) X)) ↔ _
  have e (i : Fin (k+1)) : (flat (k+1)).symm (imaginary (k+1) (rawWickPoint (k+1) X)) i=
      EuclideanSpace.single 0 (X i 0) := by
    ext j
    change (if j=0 then (X i 0:ℂ)*Complex.I else (X i j:ℂ)).im =
      EuclideanSpace.single 0 (X i 0) j
    by_cases hj : j=0 <;> simp [Complex.mul_im,hj]
  have hS (i : Fin k) :
      spatialPart (EuclideanSpace.single 0 (X i.succ 0)-EuclideanSpace.single 0 (X i.castSucc 0))=0 := by
    ext j
    simp [spatialPart,PiLp.sub_apply,Fin.succ_ne_zero]
  rw [ForwardImaginary]
  simp only [e,StrictFuture,hS,norm_zero,PiLp.sub_apply]
  simpa [sub_pos] using (Fin.strictMono_iff_lt_succ (f:=fun i : Fin (k+1)=>X i 0)).symm

theorem canonicalFullKernel_rawWick {F W : ScalarFamily} {K : TemperedSchwingerTimeTube F}
    (hW : IsAbsoluteWickBoundary K W) (hInv : WInvariant W)
    {k : ℕ} (X : Tuples (k+1)) (hX : StrictMono (fun i=>X i 0)) :
    canonicalFullKernel W k (rawWickPoint (k+1) X)=canonicalFullKernel W k (centeredWickPoint X) := by
  rw [rawWickPoint_eq]
  exact canonicalFullKernel_complexClock hW hInv _ _ (fun i=>sub_pos.mpr (hX ((show i.castSucc < i.succ from Fin.castSucc_lt_succ))))
    one_pos _

#print axioms canonicalFullKernel_rawWick
#print axioms rawWickPoint_forward_iff
end OSWForwardTubeEuclideanRawClock
