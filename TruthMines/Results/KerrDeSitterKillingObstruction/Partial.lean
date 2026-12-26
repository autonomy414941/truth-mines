module

public import TruthMines.Results.KerrDeSitterKillingObstruction.Factors
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Restricting the coordinate differential to a coordinate line. -/
@[expose] public noncomputable section
open Set Filter Matrix
open scoped Topology
open TruthMines.Core.Geometry.Lorentzian.Coordinate
namespace TruthMines.Results.KerrDeSitterKillingObstruction

def axis (p : V) (i : Fin 4) (t : ℝ) : V := p + (t-p i) • Pi.single i 1

@[simp] theorem axis_at (p : V) (i : Fin 4) : axis p i (p i) = p := by
  simp [axis]

@[simp] theorem axis_same (p : V) (i : Fin 4) (t : ℝ) : axis p i t i = t := by
  simp [axis]

@[simp] theorem axis_other (p : V) {i j : Fin 4} (h : j ≠ i) (t : ℝ) : axis p i t j = p j := by
  simp [axis,Pi.single_eq_of_ne h]

theorem on_axis {f : V → ℝ} {p : V} (i : Fin 4)
    (h : DifferentiableAt ℝ f p) :
    HasDerivAt (fun t => f (axis p i t)) (partialCoord i f p) (p i) := by
  have a : HasDerivAt (axis p i) (Pi.single i 1) (p i) := by
    have hl := ((((hasDerivAt_id' (p i)).sub_const (p i)).smul_const
      (Pi.single i 1 : V)).const_add p)
    rw [one_smul] at hl
    exact hl
  have hf : HasFDerivAt f (fderiv ℝ f p) (axis p i (p i)) := by
    rw [axis_at]
    exact h.hasFDerivAt
  exact hf.comp_hasDerivAt (p i) a

namespace Parameters
variable {b : Parameters} {l u : ℝ} {p : V} (h : b.Exterior l u)
    (hr : p 0 ∈ Ioo l u) (hx : p 1 ∈ Ioo (-1) 1)

include h hr hx in
theorem Exterior.smooth (i j : Fin 4) : ContDiffAt ℝ 1 (fun q => b.metric q i j) p := by
  have d := (h.delta hr).ne'
  have s := (mul_pos (sq_pos_of_pos h.xi) (h.sig hr (p 1))).ne'
  have a := (h.angular hx).ne'
  have dy : ContDiffAt ℝ 1 (fun q : V => b.Δ (q 0)) p := by unfold Δ A; fun_prop
  have sy : ContDiffAt ℝ 1 (fun q : V => b.σ (q 0) (q 1)) p := by unfold σ; fun_prop
  have ay : ContDiffAt ℝ 1 (fun q : V => b.J (q 1)) p := by unfold J; fun_prop
  have ry : ContDiffAt ℝ 1 (fun q : V => b.A (q 0)) p := by unfold A; fun_prop
  fin_cases i <;> fin_cases j <;>
    simp [metric] <;> fun_prop (disch := assumption)

include h hr hx in
theorem Exterior.diff (i j : Fin 4) : DifferentiableAt ℝ (fun q => b.metric q i j) p :=
  (h.smooth hr hx i j).differentiableAt (by decide)

theorem quad (b : Parameters) (p v : V) :
    pair (b.metric p) v v = ∑ i, ∑ j, b.metric p i j * v i * v j := by
  simp only [pair, Matrix.mulVec, dotProduct, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

include h hr hx in
theorem Exterior.quad_rate (k : Fin 4) (v : V) :
    HasDerivAt (fun t => pair (b.metric (axis p k t)) v v)
      (∑ i, ∑ j, partialCoord k (fun q => b.metric q i j) p * v i * v j) (p k) := by
  simp_rw [quad]
  refine HasDerivAt.fun_sum ?_
  intro i _
  refine HasDerivAt.fun_sum ?_
  intro j _
  exact ((on_axis k (h.diff hr hx i j)).mul_const (v i)).mul_const (v j)

end Parameters

end TruthMines.Results.KerrDeSitterKillingObstruction
