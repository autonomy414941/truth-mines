module

public import TruthMines.Results.VacuumCurvatureContinuation.TableBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! # The tidal matrix and its dependence on curvature and velocity -/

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

abbrev Input := GenTensorVal4 4 × Col

def key (a b m n : Idx) : Fin 4 → Idx :=
  Fin.cons a (Fin.cons b (Fin.cons m (Fin.cons n Fin.elim0)))

/-- Insert the velocity twice. Keep the Jacobi direction free. -/
def operator (z : Input) : End :=
  columns fun n a => ∑ m, z.2 m * ∑ b, z.2 b * (sgn a * z.1 (key a b m n))

theorem operator_smooth : ContDiff ℝ ∞ operator := by
  unfold operator columns
  apply ContDiff.sum
  intro n _
  refine (ContinuousLinearMap.smulRightL ℝ Col Col (Frame.read n)).contDiff.comp ?_
  apply contDiff_pi.mpr
  intro a
  refine ContDiff.sum (fun m _ => ?_)
  apply ContDiff.mul
  · exact (Frame.read m).contDiff.comp contDiff_snd
  refine ContDiff.sum (fun b _ => ?_)
  exact ((Frame.read b).contDiff.comp contDiff_snd).mul
    (contDiff_const.mul ((ContinuousLinearMap.proj (key a b m n) :
      GenTensorVal4 4 →L[ℝ] ℝ).contDiff.comp contDiff_fst))

theorem operator_bound (M : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ z : Input, ‖z.1‖ ≤ M → ‖z.2‖ ≤ 2 → ‖fderiv ℝ operator z‖ ≤ K := by
  have hc := (operator_smooth.fderiv_right (m := 1) (by simp)).continuous
  obtain ⟨K,hk⟩ := ((isCompact_closedBall (0 : GenTensorVal4 4) M).prod
    (isCompact_closedBall (0:Col) 2)).exists_bound_of_continuousOn hc.continuousOn
  exact ⟨|K|+1,by positivity,fun z hx hv => (hk z ⟨by simpa using hx,by simpa using hv⟩).trans
    ((le_abs_self _).trans (by linarith))⟩

theorem table_norm {g : Tensor} {E : Tetrad} {R Λ M : ℝ} {p : V}
    (c : Control g E R Λ M) (hp : p ∈ cone R) :
    ‖table g E p‖ ≤ M :=
  (pi_norm_le_iff_of_nonneg c.positive.le).mpr fun I =>
    (Real.norm_eq_abs _).trans_le (table_le c hp I)

end Radial

end TruthMines.Results.VacuumCurvatureContinuation
