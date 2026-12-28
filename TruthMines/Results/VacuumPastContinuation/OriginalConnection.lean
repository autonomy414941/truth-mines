module

public import TruthMines.Results.VacuumPastContinuation.Polarization
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Upper-time Christoffel estimates in the original orthogonal splitting -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCurvatureContinuation
open TruthMines.Results.VacuumCurvatureContinuation.Fermi
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open Travel
namespace Geometry

open TruthMines.Results.VacuumCurvatureContinuation.Radial
open TruthMines.Results.VacuumCumulativeContinuation

theorem inverse_row {m : Mat} {K : ℝ} (h : Block m) (hd : m.det < 0) (hp : Pinch m K)
    (i : Idx) : |m⁻¹ 0 i| ≤ K := by
  have he := congrArg (fun n : Mat => n 0 i)
    (Matrix.mul_nonsing_inv m (isUnit_iff_ne_zero.mpr hd.ne))
  have hi : m 0 0 * m⁻¹ 0 i = (1 : Mat) 0 i := by
    simp only [Matrix.mul_apply] at he
    rw [Fin.sum_univ_succ] at he
    simpa only [h.cross,zero_mul,Finset.sum_const_zero,add_zero] using he
  apply le_of_mul_le_mul_left _ h.time
  rw [← abs_of_neg (neg_pos.mp h.time),← abs_mul,hi,abs_of_neg (neg_pos.mp h.time),mul_comm _ K]
  refine le_trans ?_ (hp.clock h).1
  rw [Matrix.one_apply]
  split <;> simp

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  (H : Slice P S₀ c)

include H

theorem Slice.original {q : V} {K A : ℝ} (hq : q 0 < 0) (hk : 1 ≤ K)
    (hp : Pinch (form P c.symm q) K) (hA : 0 ≤ A) (hv : variationLe (form P c.symm) q A)
    (i j : Idx) :
    |christoffel4 (form P c.symm) q 0 i j| ≤ 18 * K^3 * A := by
  have hin := inverse_row (H.block hq)
    (H.einstein.lorentzian.det_neg q (H.target.mpr hq)) hp
  have h := H.component hq hk hp hA hv
  unfold christoffel4
  refine (bound_mul (le_of_eq (abs_of_pos (by norm_num : (0:ℝ) < 1/2)))
    (sum_abs4 fun k => bound_mul (hin k)
      (bound_sub (bound_add (h i j k) (h j i k)) (h k i j)))).trans_eq ?_
  ring

end Geometry

end TruthMines.Results.VacuumPastContinuation
