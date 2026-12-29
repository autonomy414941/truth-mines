module

public import TruthMines.Results.VacuumCurvatureContinuation.MovingSlice
import Mathlib.Tactic.Ring

/-! # Flux coercivity and favorable lateral sign integrated over a slice -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
namespace Energy

def stored (g : Tensor) (u : V → Col) (j : ℕ) := integral (current g u j 0)
def normTwo (g : Tensor) (E : Tetrad) (j : ℕ) := spatial (amplitude g E j)
def mixing (g : Tensor) (E : Tetrad) (j : ℕ) := spatial (source g E j)
def usable (g : Tensor) (E : Tetrad) (u : V → Col) (t z : ℝ) :=
  ∀ x ∈ ballAt t, Fit g E (event t x) u z

variable {g : Tensor} {E : Tetrad} {u : V → Col} {R Λ z t : ℝ}

theorem usable.reg (f : usable g E u t z) (h : Context g E R Λ) (ht : t ∈ Time.span R)
    (j : ℕ) : regular (current g u j) t :=
  fun x hx i => current_regular h.toData (cone_pt ht hx) (f x hx) j i

theorem usable.face (f : usable g E u t z) (h : Context g E R Λ) (ht : t ∈ Time.span R)
    (j : ℕ) (o : Sphere) :
    0 ≤ lateral o (fun i => current g u j i (TruthMines.Results.VacuumCumulativeContinuation.face t o)) := by
  let p := TruthMines.Results.VacuumCumulativeContinuation.face t o
  have hx : (-t) • (o : Space) ∈ ballAt t := by
    simp [ballAt,Metric.mem_closedBall,norm_smul,abs_of_neg ht.2]
  have he := (h.flux_bound (face_pt ht o) (f _ hx) j).1
  have hb := h.lateral_nn t ht o _ he
  have hn : 0 ≤ density g p := Real.sqrt_nonneg _
  have hh : lateral o (fun i => current g u j i p) =
      density g p * lateral o (rankedCurvCurrent4 g u j p) := by
    rw [lateral,lateral,mul_add,Finset.mul_sum]
    unfold current
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _)
  exact hh.symm ▸ mul_nonneg hn hb

theorem usable.compare (f : usable g E u t z) (h : Context g E R Λ) (ht : t ∈ Time.span R)
    (j : ℕ) :
    Comparable (ratio Λ j) (stored g u j t) (normTwo g E j t ^ 2) := by
  have he (x : Space) (hx : x ∈ ballAt t) :=
    (h.flux_bound (cone_pt ht hx) (f x hx) j).2
  have ha := (slice_cont (h.toData.amp_cont j) ht).pow 2
  have hb := (f.reg h ht j).coord 0
  rw [stored,integral,normTwo,spatial_sq]
  refine ⟨ratio_pos h.toData.positive j, (body t).pos (fun _ hx => (he _ hx).left),
    (body t).pos (fun _ hx => (he _ hx).right),?_,?_⟩
  · rw [← (body t).mul]
    exact (body t).mono hb (ha.const_mul _) fun x hx => (he x hx).forward
  rw [← (body t).mul]
  exact (body t).mono ha (hb.const_mul _) fun x hx => (he x hx).back

end Energy

end TruthMines.Results.VacuumCurvatureContinuation
