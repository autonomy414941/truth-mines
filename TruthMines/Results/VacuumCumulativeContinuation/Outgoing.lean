module

public import TruthMines.Results.VacuumCumulativeContinuation.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Both square completions for a causal conormal -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar

def dot3 (v w : Triple) := ∑ i, v i * w i
def norm3 (v : Triple) := dot3 v v
def rotateCols (n : Triple) (A : A3) : A3 :=
  fun i j => cross n (column A j) i

/-- Twice the outgoing flux for the conormal with time coefficient one. -/
def outgoing (X : Pair) (n : Triple) :=
  2 * (flow X 0 + ∑ i : J, n i * flow X i.succ)

def drop (n v w : Triple) :=
  norm3 (v + (fun i => cross n w i)) + dot3 n w ^ 2 + (1 - norm3 n) * norm3 w

private theorem drop_formula (n v w : Triple) :
    drop n v w = norm3 v + norm3 w - 2 * dot3 n (cross v w) := by
  norm_num [drop,norm3,dot3,cross,Fin.sum_univ_three]
  ring

theorem outgoing_electric (X : Pair) (n : Triple) :
    outgoing X n = ∑ j, drop n (column X.1 j) (column X.2 j) := by
  simp_rw [drop_formula]
  norm_num [outgoing,flow,work,inn,pairDot,column,norm3,dot3,Fin.sum_univ_three]
  ring

theorem outgoing_magnetic (X : Pair) (n : Triple) :
    outgoing X n = ∑ j, drop (-n) (column X.2 j) (column X.1 j) := by
  rw [outgoing_electric]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [drop_formula,drop_formula]
  norm_num [norm3,dot3,cross,Fin.sum_univ_three]
  ring

theorem norm3_nonneg (v : Triple) : 0 ≤ norm3 v :=
  Finset.sum_nonneg (s := Finset.univ) fun i _ => mul_self_nonneg (v i)

theorem norm3_entry (v : Triple) (i : J) : v i ^ 2 ≤ norm3 v := by
  rw [sq]
  exact Finset.single_le_sum (f := fun k => v k * v k)
    (fun k _ => mul_self_nonneg _) (Finset.mem_univ i)

theorem norm3_neg (v : Triple) : norm3 (-v) = norm3 v := by
  simp [norm3,dot3]

theorem direction_bound {n : Triple} (hn : norm3 n ≤ 1) (i : J) : |n i| ≤ 1 :=
  by simpa using (norm3_entry n i).trans hn

theorem drop_nonneg {n : Triple} (hn : norm3 n ≤ 1) (v w : Triple) :
    0 ≤ drop n v w :=
  add_nonneg (add_nonneg (norm3_nonneg _) (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hn) (norm3_nonneg _))

theorem outgoing_nonneg (X : Pair) {n : Triple} (hn : norm3 n ≤ 1) :
    0 ≤ outgoing X n := by
  rw [outgoing_electric]
  exact Finset.sum_nonneg fun _ _ => drop_nonneg hn _ _

theorem drop_le {n : Triple} (hn : norm3 n ≤ 1) {w v : Triple} {x : ℝ}
    (hx : drop n v w ≤ x) :
    (∀ i, |v i + cross n w i| ≤ Real.sqrt x) ∧
    |dot3 n w| ≤ Real.sqrt x ∧
    (∀ i, |(1-norm3 n)*w i| ≤ Real.sqrt x) := by
  have hx1 := norm3_nonneg (v + fun i => cross n w i)
  have hx2 := sq_nonneg (dot3 n w)
  have ha := sub_nonneg.mpr hn
  have hx3 := mul_nonneg ha (norm3_nonneg w)
  unfold drop at hx
  refine ⟨fun i => ?_,?_,fun i => ?_⟩
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt ((norm3_entry (v + fun j => cross n w j) i).trans
      (by linarith only [hx,hx2,hx3]))
  · rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith only [hx,hx1,hx3])
  · rw [← Real.sqrt_sq_eq_abs,mul_pow]
    have hb : (1-norm3 n)^2 ≤ 1-norm3 n := by nlinarith [norm3_nonneg n]
    exact Real.sqrt_le_sqrt ((mul_le_mul hb (norm3_entry w i) (sq_nonneg _) ha).trans
      (by linarith only [hx,hx1,hx2]))

end TruthMines.Results.VacuumCumulativeContinuation
