module

public import TruthMines.Core.LinearAlgebra.Matrix.PSDProducts
public import TruthMines.Core.Combinatorics.Pentagon
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The two pentagon matrices. The first is a positive kernel on
indistinguishable letters. The second bounds a weighted sum on the input. -/

@[expose] public noncomputable section

open scoped Classical Matrix
open Finset Matrix
open TruthMines.Core.LinearAlgebra.PSDProducts TruthMines.Core.Combinatorics.Pentagon
namespace TruthMines.Core.Combinatorics.PentagonKernel

def beta := (Real.sqrt 5 - 1)/2
def rowWeight (x : ℝ) := 1 + 2*x

theorem rowWeight_pos {z : ℝ} (hz : 0 ≤ z) : 0 < rowWeight z := by
  unfold rowWeight
  linarith

theorem beta_sq : beta^2 = 1 - beta := by
  unfold beta
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem beta_lb : 61/100 < beta := by
  have hp : 0 < beta := by
    unfold beta
    nlinarith [Real.sqrt_nonneg 5, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  nlinarith [beta_sq]

theorem beta_ub : beta < 5/8 := by nlinarith [beta_sq]
theorem beta_pos : 0 < beta := by linarith [beta_lb]

/-- The actual adjacency matrix of the Mathlib five-cycle. -/
def neighbors : Mat Site := (SimpleGraph.cycleGraph 5).adjMatrix ℝ

def P : Mat Site := IdK Site + beta • neighbors - flat _ (rowWeight beta / 5)

def W : Mat Site := of fun i j =>
  if i = j then 2*beta else if Near i j then -1 else 1-beta

private theorem from_square (M : Mat Site) {c : ℝ} (hc : 0 < c)
    (hs : ∀ i j, ∑ k, M k i * M k j = c * M i j) : M.PosSemidef := by
  convert (posSemidef_conjTranspose_mul_self M).smul (inv_nonneg.mpr hc.le) using 1
  ext i j
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, conjTranspose_apply,
    star_trivial, hs, inv_mul_cancel_left₀ hc.ne']

theorem P_psd : P.PosSemidef := by
  apply from_square _ (show 0 < 2-beta by linarith [beta_ub])
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, P, IdK, Matrix.one_apply, neighbors, SimpleGraph.adjMatrix_apply, rowWeight, flat_apply, near_iff_add, Fin.reduceFinMk] <;>
    linarith only [beta_sq]

theorem W_psd : W.PosSemidef := by
  apply from_square _ (show 0 < 5*beta by linarith [beta_pos])
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, W, near_iff_add, Fin.reduceFinMk] <;> linarith only [beta_sq]

theorem W_dual : ((5*beta) • IdK Site - W).PosSemidef := by
  apply from_square _ (show 0 < 5*beta by linarith [beta_pos])
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, W, IdK, Matrix.one_apply, near_iff_add, Fin.reduceFinMk] <;> linarith only [beta_sq]

def signed (a : ℝ) : Mat Site := (rowWeight (beta*a)) • IdK Site - a • W

theorem signed_bound {a : ℝ} (ha : 1 ≤ a) (ha' : a ≤ 2) :
    Sandwich (signed a) (rowWeight (beta*a) • IdK Site) := by
  constructor
  · rw [signed, sub_sub_cancel]
    exact W_psd.smul (by linarith)
  · have hh : 0 ≤ 2-beta*a := by nlinarith [beta_ub, beta_pos]
    convert ((IdK_psd Site).smul hh).add (W_dual.smul (show 0 ≤ a by linarith)) using 1
    ext
    simp [signed, rowWeight]
    ring

theorem signed_same (a : ℝ) (i : Site) : signed a i i = 1 := by
  simp [signed, W, IdK, rowWeight]
  ring

theorem signed_near (a : ℝ) {i j : Site} (h : Near i j) : signed a i j = a := by
  simp [signed, W, IdK, near_ne _ _ h, h]

theorem neighbors_eq (i j : Site) : neighbors i j = neighbors j i := by
  simp [neighbors, SimpleGraph.adjMatrix_apply, SimpleGraph.adj_comm]

theorem neighbors_pos (i j : Site) : 0 ≤ neighbors i j := by
  simp [neighbors, SimpleGraph.adjMatrix_apply]
  split <;> norm_num

theorem neighbors_row (i : Site) : ∑ j, neighbors i j = 2 := by
  simpa [neighbors, Matrix.mulVec, dotProduct, Function.const] using
    (SimpleGraph.adjMatrix_mulVec_const_apply
      (G := SimpleGraph.cycleGraph 5) (a := (1 : ℝ)) (v := i)).trans
        (by rw [SimpleGraph.cycleGraph_degree_three_le]; norm_num)

theorem neighbors_bound : Sandwich neighbors ((2 : ℝ) • IdK Site) :=
  regular neighbors_eq neighbors_pos neighbors_row

end TruthMines.Core.Combinatorics.PentagonKernel
