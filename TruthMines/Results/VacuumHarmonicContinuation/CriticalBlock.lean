module

public import TruthMines.Results.VacuumHarmonicContinuation.Statement
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Tests of the critical matrix on pairs of coordinate vectors -/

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

abbrev Triple := Fin 3 → ℝ
abbrev Square := Fin 3 → Triple

def mass (A : Square) := ∑ i, A i i
def entry (A : Square) (r : ℝ) (i : Fin 3) := mass A + r - 2 * A i i

def axis (i : Fin 3) : Triple := fun j => if j = i then 1 else 0

variable {A : Square} {a : Triple} {r : ℝ}

theorem quadratic_axis (A : Square) (r : ℝ) (i : Fin 3) :
    quadratic A r (axis i) = entry A r i := by
  simp [quadratic,axis,entry,mass,ite_mul,mul_ite,ite_pow]

theorem diagonal (h : blockBound A a r) (i : Fin 3) : 0 ≤ entry A r i := by
  have he := h (axis i) 0
  rw [quadratic_axis] at he
  simpa [quadratic,alternating] using he

theorem alternate (a : Triple) (i : Fin 3) :
    alternating a (axis (i+1)) (axis (i+2)) = a i := by
  fin_cases i <;> norm_num [alternating,axis,Fin.reduceFinMk]

theorem opposite (A : Square) (r : ℝ) (x : Triple) :
    quadratic A r (-x) = quadratic A r x := by
  simp [quadratic]

theorem couple (h : blockBound A a r) (i : Fin 3) :
    |a i| ≤ A i i + r := by
  have hl := h (axis (i+1)) (axis (i+2))
  have hu := h (axis (i+1)) (-(axis (i+2)))
  have he (x y : Triple) : alternating a x (-y) = -alternating a x y := by
    simp only [alternating,Pi.neg_apply]
    ring
  rw [opposite,he,alternate,quadratic_axis,quadratic_axis] at hu
  rw [alternate,quadratic_axis,quadratic_axis] at hl
  have ht : mass A = A i i + A (i+1) (i+1) + A (i+2) (i+2) := by
    fin_cases i <;> norm_num [mass,Fin.sum_univ_three,Fin.reduceFinMk] <;> ring
  unfold entry at hl hu
  exact abs_le.mpr ⟨by linarith only [ht,hl],by linarith only [ht,hu]⟩

theorem axis_shift (A : Square) (r : ℝ) (x : Triple) (j : Fin 3) (t : ℝ) :
    quadratic A r (fun k => x k + t * axis j k) =
      quadratic A r x + t^2 * entry A r j + 2*t*(mass A+r)*x j -
      2*t*((∑ i, x i*A i j) + ∑ i, A j i*x i) := by
  have he (i : Fin 3) (f : Fin 3 → ℝ) : (∑ k, if i = j then f k else 0) =
      if i = j then ∑ k, f k else 0 := by by_cases h : i = j <;> simp [h]
  simp only [axis,quadratic,entry,mass,he,add_sq,add_mul,mul_add,
    Finset.sum_add_distrib,mul_ite,ite_mul,zero_mul,mul_zero,mul_one,ite_pow,
    zero_pow (by decide : 2 ≠ 0),Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  simp_rw [mul_assoc,Finset.mul_sum]
  ring_nf

theorem off_axis (h : blockBound A a r) (hs : ∀ i j, A i j = A j i)
    {i j : Fin 3} (hij : i ≠ j) :
    4 * |A i j| ≤ entry A r i + entry A r j := by
  have he (t : ℝ) : 0 ≤ entry A r i + t^2 * entry A r j - 4*t*A i j := by
    have hh := h (fun k => axis i k + t * axis j k) 0
    rw [axis_shift,quadratic_axis] at hh
    have hn : quadratic A r 0 = 0 := by simp [quadratic]
    rw [hn] at hh
    simp [axis,hij.symm,ite_mul,mul_ite,alternating,hs j i] at hh
    linarith only [hh]
  rw [← abs_of_pos (show (0:ℝ) < 4 by norm_num),← abs_mul]
  exact abs_le.mpr ⟨by linarith only [he (-1)],by linarith only [he 1]⟩

end BGL

end TruthMines.Results.VacuumHarmonicContinuation
