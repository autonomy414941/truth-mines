module

public import TruthMines.Results.VacuumCurvatureContinuation.ConnectionBound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The time axis and its transported spatial directions -/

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
namespace Radial

def vec : Col →L[ℝ] V := LinearMap.toContinuousLinearMap {
  toFun := WithLp.toLp 2
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl }

def flat : V →L[ℝ] Col := LinearMap.toContinuousLinearMap {
  toFun := fun x i => x i
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl }

def orig : V →L[ℝ] V := (EuclideanSpace.proj 0).smulRight timeUnit
def shot : V →L[ℝ] Col := flat.comp (includeSpace.comp spatialMap)

def push (E : Tetrad) (p : V) := vec.comp (legs E p)
def co (g : Tensor) (E : Tetrad) (p : V) := (project g E p).comp flat

@[simp] theorem flat_vec (x : Col) : flat (vec x) = x := rfl
@[simp] theorem vec_flat (v : V) : vec (flat v) = v := rfl
@[simp] theorem flat_d (i : Idx) : flat (d i) = e i := by ext; simp [flat]
@[simp] theorem vec_e (i : Idx) : vec (e i) = d i := by rw [← flat_d,vec_flat]
theorem orig_eq (v : V) : orig v = v 0 • timeUnit := rfl
theorem orig_event (v : V) : orig v = event (v 0) 0 := by simp [orig_eq,event_sum]
theorem shot_eq (v : V) : shot v = flat (includeSpace (space v)) := rfl
theorem split (v : V) : orig v + vec (shot v) = v := by
  rw [shot_eq,vec_flat,orig_eq,← event_sum,reassemble]

theorem flat_le (x : V) : ‖flat x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => PiLp.norm_apply_le x i

theorem vec_le (x : Col) : ‖vec x‖ ≤ 2 * ‖x‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_sum (g := fun _ => ‖x‖^2) (fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2)).trans ?_
  simp
  nlinarith

theorem orig_le (x : V) : ‖orig x‖ ≤ ‖x‖ := by
  rw [orig_eq,norm_smul,Real.norm_eq_abs,show ‖timeUnit‖ = 1 from d_len _,mul_one]
  exact time_le x

theorem shot_le (x : V) : ‖shot x‖ ≤ ‖x‖ := by
  rw [shot_eq]
  exact (flat_le _).trans ((norm_includeSpace _).trans_le (space_le _))

variable {g : Tensor} {E : Tetrad} {R Λ : ℝ} {p : V}

theorem co_push (h : Data g E R Λ) (hp : p ∈ cone R) (x : Col) :
    co g E p (push E p x) = x := h.inverse hp _

theorem push_co (h : Data g E R Λ) (hp : p ∈ cone R) (x : V) :
    push E p (co g E p x) = x := congrArg vec (h.restore hp _)

theorem push_le (h : Data g E R Λ) (hp : p ∈ cone R) :
    ‖push E p‖ ≤ 8 * cap Λ := by
  have hc := cap_pos h.positive
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  have hl := matrix_le (legs E p) (c := cap Λ) (fun a b => by
    rw [legs_e]; exact h.coord_bound hp b a)
  exact (vec_le _).trans ((mul_le_mul_of_nonneg_left
    ((ContinuousLinearMap.le_of_opNorm_le _ hl) w) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring))

theorem co_le (h : Data g E R Λ) (hp : p ∈ cone R) :
    ‖co g E p‖ ≤ 4 * cap Λ := by
  have hc := cap_pos h.positive
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  exact direction_le (co g E p) x fun i => by
    rw [co,ContinuousLinearMap.comp_apply,flat_d]
    exact h.dual_bound hp i

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
