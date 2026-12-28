module

public import TruthMines.Results.VacuumCurvatureContinuation.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Spatial and temporal components of the spacetime chart -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

@[simp] theorem event_time (t : ℝ) (x : Space) : event t x 0 = t := rfl

@[simp] theorem event_space (t : ℝ) (x : Space) (i : Fin 3) :
    event t x i.succ = x i := by
  simp [event,Fin.succ_ne_zero]

@[simp] theorem space_apply' (p : V) (i : Fin 3) : space p i = p i.succ := rfl

@[simp] theorem space_event (t : ℝ) (x : Space) : space (event t x) = x := by
  ext i
  simp

theorem vec_ext {v w : V} (ht : v 0 = w 0)
    (hs : ∀ i : Fin 3, v i.succ = w i.succ) : v = w := by
  ext i
  exact Fin.cases ht hs i

@[simp] theorem reassemble (p : V) : event (p 0) (space p) = p :=
  vec_ext rfl fun i => by simp

def timeUnit : V := EuclideanSpace.single 0 1
def includeSpace : Space →L[ℝ] V :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => event 0 x
    map_add' := fun x y => vec_ext (by simp) fun i => by simp
    map_smul' := fun c x => vec_ext (by simp) fun i => by simp }

theorem event_sum (t : ℝ) (x : Space) :
    event t x = t • timeUnit + includeSpace x := by
  change event t x = t • EuclideanSpace.single 0 1 + event 0 x
  exact vec_ext (by simp) fun i => by simp

theorem norm_eq (v : V) : ‖v‖^2 = v 0^2 + ‖space v‖^2 := by
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq,Fin.sum_univ_succ]
  simp

theorem norm_event (t : ℝ) (x : Space) : ‖event t x‖^2 = t^2 + ‖x‖^2 := by
  rw [norm_eq,event_time,space_event]

theorem time_le (p : V) : |p 0| ≤ ‖p‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [sq_abs, norm_eq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem space_le (p : V) : ‖space p‖ ≤ ‖p‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_eq]
  exact le_add_of_nonneg_left (sq_nonneg _)

@[simp] theorem norm_includeSpace (x : Space) : ‖includeSpace x‖ = ‖x‖ := by
  change ‖event 0 x‖ = ‖x‖
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by simp [norm_event])

def location (t : ℝ) (x : Space) := event t ((-t) • x)

@[simp] theorem location_time (t : ℝ) (x : Space) : location t x 0 = t := rfl

theorem location_factor (t : ℝ) (x : Space) :
    location t x = t • event 1 (-x) := by
  exact vec_ext (by simp) fun i => by simp [location]

@[fun_prop] theorem location_smooth : ContDiff ℝ ∞ location.uncurry := by
  unfold location Function.uncurry
  simp only [event_sum]
  fun_prop

end TruthMines.Results.VacuumCurvatureContinuation
