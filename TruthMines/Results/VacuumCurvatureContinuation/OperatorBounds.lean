module

public import TruthMines.Results.VacuumCurvatureContinuation.Columns
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From coordinate bounds to operator estimates -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.Results.VacuumCumulativeContinuation

open Average
namespace Frame

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {c : ℝ}

theorem norm_combo (D : Idx → X) (L : X →L[ℝ] Y) (x : X) (w : Col)
    (hx : ∑ i, w i • D i = x) (hw : ∀ i, ‖w i‖ ≤ ‖x‖)
    (hl : ∀ i, ‖L (D i)‖ ≤ c) : ‖L x‖ ≤ 4*c*‖x‖ := by
  conv_lhs => rw [← hx, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => ‖x‖*c) ?_).trans_eq ?_)
  · intro i _
    rw [map_smul,norm_smul]
    exact mul_le_mul (hw i) (hl i) (norm_nonneg _) (norm_nonneg _)
  simp
  ring

theorem direction_le (L : V →L[ℝ] Y) (x : V) (hl : ∀ i, ‖L (d i)‖ ≤ c) :
    ‖L x‖ ≤ 4*c*‖x‖ :=
  norm_combo d L x (fun i => x i) (decompose x) (fun i => PiLp.norm_apply_le x i) hl

theorem matrix_le (L : End) (hl : ∀ a b, |L (e b) a| ≤ c) : ‖L‖ ≤ 4*c := by
  have hn := (abs_nonneg _).trans (hl 0 0)
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  refine norm_combo e L w w (expand w) (norm_le_pi_norm w) ?_
  intro b
  exact (pi_norm_le_iff_of_nonneg hn).mpr fun a => (Real.norm_eq_abs _).trans_le (hl a b)

def oneSlot (A : Gauge) (p u : V) : V →L[ℝ] End :=
  (fderiv ℝ A p).flip u - fderiv ℝ A p u +
    ((ContinuousLinearMap.compL ℝ Col Col Col).flip (A p u)).comp (A p) -
    ((ContinuousLinearMap.compL ℝ Col Col Col) (A p u)).comp (A p)

theorem alternate (A : Gauge) (p v u : V) :
    ‖Average.field A p v u‖ = ‖Average.field A p u v‖ := by
  have he : Average.field A p v u = -Average.field A p u v := by
    unfold Average.field Average.curl
    abel
  rw [he,norm_neg]

theorem field_le (A : Gauge) (p : V) (h : ∀ μ ν a b,
    |Average.field A p (d μ) (d ν) (e b) a| ≤ c) (v u : V) :
    ‖Average.field A p v u‖ ≤ 64*c*‖v‖*‖u‖ := by
  have hb (μ : Idx) : ‖oneSlot A p u (d μ)‖ ≤ 4*(4*c)*‖u‖ := by
    change ‖Average.field A p (d μ) u‖ ≤ _
    rw [alternate]
    exact direction_le (Y := End) (oneSlot A p (d μ)) u (fun ν => matrix_le _ (h ν μ))
  exact (direction_le (Y := End) (oneSlot A p u) v hb).trans_eq (by ring)

end Frame

end TruthMines.Results.VacuumCurvatureContinuation
