module
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube.Absolute
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerPhysicalCut

@[expose] public section
set_option autoImplicit false
noncomputable section

open Set Filter Function
open scoped Topology BigOperators
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates

def positiveAbsoluteLift (k : ℕ) : Tuples k →ₗ[ℝ] Tuples (k+1) where
  toFun v j := Fin.partialSum v j
  map_add' v w := by
    funext j
    simp only [Fin.partialSum, List.sum_take_ofFn, Pi.add_apply, Finset.sum_add_distrib]
  map_smul' r v := by
    funext j
    simp only [Fin.partialSum, List.sum_take_ofFn, Pi.smul_apply, RingHom.id_apply,
      Finset.smul_sum]

theorem positiveAbsoluteLift_succ {k : ℕ} (v : Tuples k) (i : Fin k) :
    positiveAbsoluteLift k v i.succ - positiveAbsoluteLift k v i.castSucc = v i := by
  change Fin.partialSum v i.succ - Fin.partialSum v i.castSucc = v i
  rw [Fin.partialSum_succ]
  abel

theorem positiveAbsoluteLift_zero {k : ℕ} (v : Tuples k) :
    positiveAbsoluteLift k v 0 = 0 := by
  simp [positiveAbsoluteLift,Fin.partialSum]

theorem positiveAbsoluteLift_strict {k : ℕ} (v : Tuples k) (hv : ∀ i, 0 < v i 0) :
    StrictMono (fun j => positiveAbsoluteLift k v j 0) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  have h := congrArg (fun p : Euclidean4 => p 0) (positiveAbsoluteLift_succ v i)
  change positiveAbsoluteLift k v i.succ 0 - positiveAbsoluteLift k v i.castSucc 0 = v i 0 at h
  linarith [hv i]

def gapIncrement {k : ℕ} (X : Tuples (k+1)) : Tuples k :=
  fun i => X i.succ-X i.castSucc

theorem positiveAbsoluteLift_gapIncrement {k : ℕ} (X : Tuples (k+1)) :
    positiveAbsoluteLift k (gapIncrement X) = fun i => X i-X 0 := by
  funext i
  induction i using Fin.induction with
  | zero => simp [positiveAbsoluteLift_zero]
  | succ j ih =>
    have h := positiveAbsoluteLift_succ (gapIncrement X) j
    rw [ih] at h
    rw [sub_eq_iff_eq_add] at h
    rw [h]
    unfold gapIncrement
    abel

def relativeIncrement {k : ℕ} (t : Fin k → ℝ) (s : Fin k → SpatialGap) : Tuples k :=
  fun i => WithLp.toLp 2 (Fin.cons (t i) (fun j : Fin 3 => s i j))

/-- Read the existing relative spacetime increments as one real continuous
linear map of temporal and spatial slot data. -/
def relativeIncrementCLM (k : ℕ) :
    ((Fin k→ℝ) × (Fin k→SpatialGap)) →L[ℝ] Tuples k :=
  ({ toFun := fun w => relativeIncrement w.1 w.2
     map_add' := by
       intro x y
       funext i
       ext j
       refine Fin.cases ?_ (fun l => ?_) j <;> rfl
     map_smul' := by
       intro r x
       funext i
       ext j
       refine Fin.cases ?_ (fun l => ?_) j <;> rfl } :
    ((Fin k→ℝ) × (Fin k→SpatialGap)) →ₗ[ℝ] Tuples k).toContinuousLinearMap

theorem gapIncrement_time_space {k : ℕ} (X : Tuples (k+1)) :
    gapIncrement X = relativeIncrement (fun i => (timeGaps X i).re) (spaceGaps X) := by
  funext i
  ext j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [gapIncrement,relativeIncrement,timeGaps]
  · simp [gapIncrement,relativeIncrement,spaceGaps]

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.RelativeCoordinates
