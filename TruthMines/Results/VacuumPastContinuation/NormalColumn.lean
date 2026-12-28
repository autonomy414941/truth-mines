module

public import TruthMines.Results.VacuumPastContinuation.EdgeLengths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Recover the ADM shift and lapse from a normal with time component one -/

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

theorem Block.axial_pair {m : Mat} (h : Block m) (v : V) :
    formAt m v (event 1 0) = v 0 * m 0 0 := by
  change dotProduct (fun i => v i) (m.mulVec fun i => event 1 0 i) = _
  simp [dotProduct,Matrix.mulVec,Fin.sum_univ_succ,h.column]

theorem normal_row {n : Mat} {u : V} {b : ℝ}
    (h : ∀ v : V, formAt n v u = v 0 * b) (hu : u 0 = 1) (i : Idx) :
    n i 0 + ∑ j : Fin 3, n i j.succ * space u j = if i = 0 then b else 0 := by
  have he := h (Frame.d i)
  have he' : formAt n (Frame.d i) u = (n.mulVec (fun j => u j)) i := by
    simp [formAt,dotProduct]
    rfl
  rw [he'] at he
  simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,hu,mul_one,d_at,ite_mul,
    one_mul,zero_mul] at he
  simpa [eq_comm,Fin.sum_univ_succ] using he

theorem normal_vector {n : Mat} {u : V} {b : ℝ}
    (hs : n.IsSymm) (hp : (spatial n).PosDef)
    (h : ∀ v : V, formAt n v u = v 0 * b) (hu : u 0 = 1) :
    shift n = -space u ∧ lapseSq n = -b := by
  let v := fun j => space u j
  have he : (fun i : Fin 3 => n 0 i.succ) = (spatial n).mulVec (-v) := by
    funext i
    rw [Matrix.mulVec_neg,Pi.neg_apply,← hs.apply 0 i.succ]
    exact eq_neg_of_add_eq_zero_left (by simpa [Matrix.mulVec,dotProduct,spatial,v] using normal_row h hu i.succ)
  have hd : IsUnit (spatial n).det := isUnit_iff_ne_zero.mpr hp.det_pos.ne'
  have hv : shift n = -space u := by
    unfold shift
    rw [he,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hd,Matrix.one_mulVec]
    rfl
  refine ⟨hv,?_⟩
  have ha := normal_row h hu 0
  simp only [ite_true] at ha
  change n 0 0 + dotProduct (fun i : Fin 3 => n 0 i.succ) v = b at ha
  rw [he,dotProduct_comm] at ha
  rw [lapseSq,hv]
  change dotProduct (-v) ((spatial n).mulVec (-v)) - n 0 0 = -b
  rw [neg_dotProduct]
  linarith

end Geometry

end TruthMines.Results.VacuumPastContinuation
