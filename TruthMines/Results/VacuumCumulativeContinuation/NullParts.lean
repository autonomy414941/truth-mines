module

public import TruthMines.Results.VacuumCumulativeContinuation.Outgoing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Components controlled even on a null face -/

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

theorem outgoing_controls (X : Pair) {n : Triple} (hn : norm3 n ≤ 1) :
    let s := Real.sqrt (outgoing X n)
    cap (X.1 + rotateCols n X.2) s ∧ cap (X.2 + rotateCols (-n) X.1) s ∧
    (∀ j, |dot3 n (column X.1 j)| ≤ s) ∧
    cap (fun i j => (1-norm3 n) * X.1 i j) s := by
  have hm : norm3 (-n) ≤ 1 := (norm3_neg n).trans_le hn
  have h₁ (j : J) : drop n (column X.1 j) (column X.2 j) ≤ outgoing X n := by
    rw [outgoing_electric]
    exact Finset.single_le_sum (f := fun k => drop n (column X.1 k) (column X.2 k))
      (fun _ _ => drop_nonneg hn _ _) (Finset.mem_univ _)
  have h₂ (j : J) : drop (-n) (column X.2 j) (column X.1 j) ≤ outgoing X n := by
    rw [outgoing_magnetic]
    exact Finset.single_le_sum (f := fun k => drop (-n) (column X.2 k) (column X.1 k))
      (fun _ _ => drop_nonneg hm _ _) (Finset.mem_univ _)
  intro s
  refine ⟨fun i j => (drop_le hn (h₁ j)).1 i,fun i j => (drop_le hm (h₂ j)).1 i,?_,?_⟩
  · intro j
    simpa [dot3,Finset.sum_neg_distrib,s] using (drop_le hm (h₂ j)).2.1
  · intro i j
    have he := (drop_le hm (h₂ j)).2.2 i
    rw [norm3_neg] at he
    exact he

def coupled (E A B : A3) := ∑ i, ∑ j, ∑ k, E i j * A k i * B k j

theorem cap.coupled_le {E A B : A3} {x y z : ℝ} (he : cap E x) (ha : cap A y) (hb : cap B z) :
    |coupled E A B| ≤ 27*x*y*z :=
  (sum_abs3 fun i => sum_abs3 fun j => sum_abs3 fun k =>
    bound_mul (bound_mul (he i j) (ha k i)) (hb k j)).trans_eq (by ring)

theorem coupled_cycle (E B : STF) :
    coupled E.val B.val B.val = cycle E.val B.val B.val := by
  have hs (k j : J) : B.val k j = B.val j k := by
    fin_cases k <;> fin_cases j <;> rfl
  unfold coupled cycle
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  rw [hs k j]
  ring

theorem coupled_identity (E B : STF) (n : Triple) :
    cycle E.val B.val B.val - cycle E.val E.val E.val =
    coupled E.val (B.val + rotateCols (-n) E.val) B.val -
      coupled E.val (E.val + rotateCols n B.val) E.val := by
  have hc (X Y Z W : A3) : coupled X (Y+Z) W = coupled X Y W + coupled X Z W := by
    simp only [coupled,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
  have h : coupled E.val (rotateCols (-n) E.val) B.val =
      coupled E.val (rotateCols n B.val) E.val := by
    unfold coupled
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hs : E.val j i = E.val i j := by fin_cases j <;> fin_cases i <;> rfl
    rw [hs]
    norm_num [rotateCols,cross,column,Fin.sum_univ_three]
    ring
  rw [hc,hc,h,coupled_cycle,coupled_cycle]
  ring

end TruthMines.Results.VacuumCumulativeContinuation
