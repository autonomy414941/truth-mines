module

public import TruthMines.Results.VacuumHarmonicContinuation.CriticalBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform gap for the spatial lapse gradient -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

namespace BGL

variable {A : Square} {a : Triple} {r : ℝ}

theorem axis_bounds (h : blockBound A a r) (i : Fin 3) :
    0 ≤ A i i + r ∧ A i i + r ≤ (mass A + 3*r)/2 := by
  have hd := diagonal h i
  unfold entry at hd
  exact ⟨(abs_nonneg _).trans (couple h i),by linarith only [hd]⟩

theorem trace_pos (h : blockBound A a r) : 0 ≤ mass A + 3*r := by
  have he := (axis_bounds h 0).1.trans (axis_bounds h 0).2
  linarith only [he]

theorem abs_matrix (h : blockBound A a r) (hr : 0 ≤ r)
    (hs : ∀ i j, A i j = A j i) (i j : Fin 3) : |A i j| ≤ mass A + 4*r := by
  obtain rfl | hij := eq_or_ne i j
  · obtain ⟨hi,hj⟩ := axis_bounds h i
    exact abs_le.mpr ⟨by linarith only [hi,trace_pos h],by linarith only [hj,trace_pos h,hr]⟩
  have he := off_axis h hs hij
  unfold entry at he
  linarith only [he,(axis_bounds h i).1,(axis_bounds h j).1,trace_pos h,hr]

theorem accel (h : blockBound A a r) :
    (∑ i, a i ^ 2) ≤ (3/4 * (mass A + 3*r))^2 := by
  calc
    _ ≤ ∑ i, (mass A + 3*r)/2 * (A i i + r) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have ha := couple h i
      have hh := ha.trans (axis_bounds h i).2
      rw [← sq_abs,sq]
      exact mul_le_mul hh ha (abs_nonneg _) ((abs_nonneg _).trans hh)
    _ = (mass A + 3*r)/2 * (mass A + 3*r) := by
      rw [← Finset.mul_sum,Finset.sum_add_distrib]
      simp [mass]
    _ ≤ _ := by nlinarith only [sq_nonneg (mass A + 3*r)]

theorem direction (h : blockBound A a r) {v : Triple} {n : ℝ}
    (hn : 0 < n) (hv : (∑ i, v i^2) ≤ n^2) :
    -(n * (3/4 * (mass A + 3*r))) ≤ ∑ i, v i * a i := by
  apply neg_le.mp
  have hh : 0 ≤ n * (3/4 * (mass A + 3*r)) :=
    mul_nonneg hn.le (mul_nonneg (by norm_num) (trace_pos h))
  refine (neg_le_abs _).trans ?_
  apply (sq_le_sq₀ (abs_nonneg _) hh).mp
  rw [sq_abs,mul_pow]
  exact (Finset.sum_mul_sq_le_sq_mul_sq _ v a).trans (mul_le_mul hv (accel h)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))

end BGL

end TruthMines.Results.VacuumHarmonicContinuation
