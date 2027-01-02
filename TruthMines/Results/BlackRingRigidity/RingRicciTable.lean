/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingConnectionVerification
public import TruthMines.Results.BlackRingRigidity.RingConnectionRates
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Real contraction table of the balanced canonical ring metric.
The reduced table already has a theorem identifying its coefficients
with the native Levi-Civita connection. The exact Ricci contraction
below differentiates that table using the real coordinate derivative. -/

@[expose] public noncomputable section
open Set Matrix TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.BlackRingRigidity.RingModel
open RationalExpr ReducedExpr

@[simp] theorem RationalExpr.pow_defined_iff (p : RationalExpr) (n : ℕ) (x : E) :
    (p^n).defined x ↔ n=0 ∨ p.defined x := by
  cases n with
  | zero => change (rPow p 0).defined x ↔ _; simp [rPow]
  | succ n =>
    change (p*rPow p n).defined x ↔ _
    simp only [defined_mul,Nat.succ_ne_zero,false_or]
    exact ⟨And.left,fun h=>⟨h,rPow_defined p n h⟩⟩

private theorem gammaGood_00 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 0 0 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_01 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 0 1 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_02 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 0 2 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_03 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 0 3 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_04 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 0 4 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_10 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 1 0 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_11 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 1 1 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_12 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 1 2 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_13 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 1 3 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_14 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 1 4 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_20 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 2 0 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_21 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 2 1 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_22 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 2 2 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_23 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 2 3 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_24 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 2 4 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_30 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 3 0 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_31 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 3 1 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_32 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 3 2 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_33 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 3 3 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_34 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 3 4 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_40 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 4 0 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_41 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 4 1 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_42 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 4 2 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_43 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 4 3 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_44 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : good (gammaSimple ν 4 4 j) x := by
  have h := denominators hν hν1 hx
  fin_cases j <;>
    simp [gammaSimple,connectionFormula,good,← sub_eq_add_neg,← add_assoc,
      h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
      h.F1,h.F2,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,h.diff]

private theorem gammaGood_row_0 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (i j : I) : good (gammaSimple ν 0 i j) x := by
  fin_cases i
  · exact gammaGood_00 hν hν1 hx j
  · exact gammaGood_01 hν hν1 hx j
  · exact gammaGood_02 hν hν1 hx j
  · exact gammaGood_03 hν hν1 hx j
  · exact gammaGood_04 hν hν1 hx j

private theorem gammaGood_row_1 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (i j : I) : good (gammaSimple ν 1 i j) x := by
  fin_cases i
  · exact gammaGood_10 hν hν1 hx j
  · exact gammaGood_11 hν hν1 hx j
  · exact gammaGood_12 hν hν1 hx j
  · exact gammaGood_13 hν hν1 hx j
  · exact gammaGood_14 hν hν1 hx j

private theorem gammaGood_row_2 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (i j : I) : good (gammaSimple ν 2 i j) x := by
  fin_cases i
  · exact gammaGood_20 hν hν1 hx j
  · exact gammaGood_21 hν hν1 hx j
  · exact gammaGood_22 hν hν1 hx j
  · exact gammaGood_23 hν hν1 hx j
  · exact gammaGood_24 hν hν1 hx j

private theorem gammaGood_row_3 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (i j : I) : good (gammaSimple ν 3 i j) x := by
  fin_cases i
  · exact gammaGood_30 hν hν1 hx j
  · exact gammaGood_31 hν hν1 hx j
  · exact gammaGood_32 hν hν1 hx j
  · exact gammaGood_33 hν hν1 hx j
  · exact gammaGood_34 hν hν1 hx j

private theorem gammaGood_row_4 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (i j : I) : good (gammaSimple ν 4 i j) x := by
  fin_cases i
  · exact gammaGood_40 hν hν1 hx j
  · exact gammaGood_41 hν hν1 hx j
  · exact gammaGood_42 hν hν1 hx j
  · exact gammaGood_43 hν hν1 hx j
  · exact gammaGood_44 hν hν1 hx j

theorem gammaSimple_good {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (a i j : I) : good (gammaSimple ν a i j) x := by
  fin_cases a
  · exact gammaGood_row_0 hν hν1 hx i j
  · exact gammaGood_row_1 hν hν1 hx i j
  · exact gammaGood_row_2 hν hν1 hx i j
  · exact gammaGood_row_3 hν hν1 hx i j
  · exact gammaGood_row_4 hν hν1 hx i j

theorem D_gammaSimple {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (k a i j : I) :
    eval ν (diff k (gammaSimple ν a i j)) x=
      D k (fun y => Coordinate.christoffel D (metric ν) y a i j) x := by
  rw [eval_diff _ _ (gammaSimple_good hν hν1 hx _ _ _) _]
  apply Coordinate.partialAlong_congr_nhds e _ k
  filter_upwards [(belt_open ν).mem_nhds hx] with y hy
  exact gammaSimple_value hν hν1 hy a i j

def reducedRicci (ν : ℝ) (i j : I) : ReducedExpr :=
  sum (fun a => diff a (gammaSimple ν a j i)-diff j (gammaSimple ν a a i)+
    sum (fun k =>
      times ν (gammaSimple ν a a k) (gammaSimple ν k j i) -
      times ν (gammaSimple ν a j k) (gammaSimple ν k a i)))

theorem reducedRicci_value {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (i j : I) :
    eval ν (reducedRicci ν i j) x=
      Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D (metric ν))) x i j := by
  unfold reducedRicci Coordinate.ricci Coordinate.riemann
  simp only [eval_sum,eval_add,eval_sub,eval_mul hν,D_gammaSimple hν hν1 hx,
    gammaSimple_value hν hν1 hx]

@[simp] theorem ReducedExpr.even_times_value (ν : ℝ) (p q : ReducedExpr) (x : E) :
    (times ν p q).even.value x=p.even.value x*q.even.value x+
      crossSquare ν*p.odd.value x*q.odd.value x := rfl
@[simp] theorem ReducedExpr.odd_times_value (ν : ℝ) (p q : ReducedExpr) (x : E) :
    (times ν p q).odd.value x=p.even.value x*q.odd.value x+p.odd.value x*q.even.value x := rfl
@[simp] theorem ReducedExpr.even_diff_value (p : ReducedExpr) (i : I) (x : E) :
    (diff i p).even.value x=(deriv i p.even).value x := rfl
@[simp] theorem ReducedExpr.odd_diff_value (p : ReducedExpr) (i : I) (x : E) :
    (diff i p).odd.value x=(deriv i p.odd).value x := rfl

-- Perform the contraction in real arithmetic before expanding its scalar factors.
macro "ricci_contract" : tactic => `(tactic|
  simp only [reducedRicci,ReducedExpr.sum,even_add,odd_add,even_sub,odd_sub,
    value_add,value_sub,even_times_value,odd_times_value,even_diff_value,odd_diff_value,
    gammaSimple_even_real,gammaSimple_odd_real,gammaRate_even,gammaRate_odd])
def ricciEvenDiff (ν : ℝ) (x : E) (i j a : I) : ℝ :=
  (gammaJet ν x a a j i).1.rate-(gammaJet ν x j a a i).1.rate

def ricciOddDiff (ν : ℝ) (x : E) (i j a : I) : ℝ :=
  (gammaJet ν x a a j i).2.rate-(gammaJet ν x j a a i).2.rate

def ricciEvenProd (ν : ℝ) (x : E) (i j a k : I) : ℝ :=
  ((gammaReal ν x a a k).1*(gammaReal ν x k j i).1+
    crossSquare ν*(gammaReal ν x a a k).2*(gammaReal ν x k j i).2)-
  ((gammaReal ν x a j k).1*(gammaReal ν x k a i).1+
    crossSquare ν*(gammaReal ν x a j k).2*(gammaReal ν x k a i).2)

def ricciOddProd (ν : ℝ) (x : E) (i j a k : I) : ℝ :=
  ((gammaReal ν x a a k).1*(gammaReal ν x k j i).2+
    (gammaReal ν x a a k).2*(gammaReal ν x k j i).1)-
  ((gammaReal ν x a j k).1*(gammaReal ν x k a i).2+
    (gammaReal ν x a j k).2*(gammaReal ν x k a i).1)

def ricciEvenRow (ν : ℝ) (x : E) (i j a : I) : ℝ :=
  ricciEvenDiff ν x i j a+∑ k, ricciEvenProd ν x i j a k

def ricciOddRow (ν : ℝ) (x : E) (i j a : I) : ℝ :=
  ricciOddDiff ν x i j a+∑ k, ricciOddProd ν x i j a k

theorem ricciEvenRow_sum (ν : ℝ) (x : E) (i j : I) :
    (reducedRicci ν i j).even.value x = ∑ a, ricciEvenRow ν x i j a := by
  simp only [reducedRicci,ReducedExpr.sum,even_add,odd_add,even_sub,odd_sub,
    value_add,value_sub,even_times_value,odd_times_value,even_diff_value,odd_diff_value,
    gammaSimple_even_real,gammaSimple_odd_real,gammaRate_even,gammaRate_odd,
    ricciEvenRow,ricciEvenDiff,ricciEvenProd,Fin.sum_univ_five,add_assoc]

theorem ricciOddRow_sum (ν : ℝ) (x : E) (i j : I) :
    (reducedRicci ν i j).odd.value x = ∑ a, ricciOddRow ν x i j a := by
  simp only [reducedRicci,ReducedExpr.sum,even_add,odd_add,even_sub,odd_sub,
    value_add,value_sub,even_times_value,odd_times_value,even_diff_value,odd_diff_value,
    gammaSimple_even_real,gammaSimple_odd_real,gammaRate_even,gammaRate_odd,
    ricciOddRow,ricciOddDiff,ricciOddProd,Fin.sum_univ_five,add_assoc]

theorem ricci_hide_num_zero {a b c d : ℝ}
    (h : ∀ A C : ℝ, A = a → C = c → A / b + C / d = 0) :
    a / b + c / d = 0 :=
  h a c rfl rfl

theorem ricci_hide_num_div {a b c d e f : ℝ}
    (h : ∀ A C E : ℝ, A = a → C = c → E = e → A / b + C / d = E / f) :
    a / b + c / d = e / f :=
  h a c e rfl rfl rfl

theorem ricci_hide_inv_add_div {b c d e f : ℝ}
    (h : ∀ C E : ℝ, C = c → E = e → (1 : ℝ) / b + C / d = E / f) :
    b⁻¹ + c / d = e / f := by
  rw [inv_eq_one_div]
  exact h c e rfl rfl

theorem ricci_hide_rhs_div {lhs e f : ℝ}
    (h : ∀ E : ℝ, E = e → lhs = E / f) : lhs = e / f :=
  h e rfl

macro "ricci_arithmetic" v:ident X:ident hv:ident hv1:ident hb:ident : tactic =>
  `(tactic| try (
    have h := denominators $hv $hv1 $hb
    have hF1n : ($v)*(($v)+2*($X) 1)+1≠0 := by
      rw [show ($v)*(($v)+2*($X) 1)+1=($v)^2+2*($v)*($X) 1+1 by ring]
      exact h.F1
    have hF2n : ($v)*(($v)+2*($X) 2)+1≠0 := by
      rw [show ($v)*(($v)+2*($X) 2)+1=($v)^2+2*($v)*($X) 2+1 by ring]
      exact h.F2
    have hF1b : ($v)^2+(2*($v)*($X) 1+1)≠0 := by
      simpa only [← add_assoc] using h.F1
    have hF2b : ($v)^2+(2*($v)*($X) 2+1)≠0 := by
      simpa only [← add_assoc] using h.F2
    have hF1c : ($v)^2+(($X) 1*($v)*2+1)≠0 := by
      rw [show ($v)^2+(($X) 1*($v)*2+1)=($v)^2+2*($v)*($X) 1+1 by ring]
      exact h.F1
    have hF2c : ($v)^2+(($X) 2*($v)*2+1)≠0 := by
      rw [show ($v)^2+(($X) 2*($v)*2+1)=($v)^2+2*($v)*($X) 2+1 by ring]
      exact h.F2
    have hF1d : 1+($X) 1*($v)*2+($v)^2≠0 := by
      rw [show 1+($X) 1*($v)*2+($v)^2=($v)^2+2*($v)*($X) 1+1 by ring]
      exact h.F1
    have hF2d : 1+($X) 2*($v)*2+($v)^2≠0 := by
      rw [show 1+($X) 2*($v)*2+($v)^2=($v)^2+2*($v)*($X) 2+1 by ring]
      exact h.F2
    have hF1e : ($X) 1*($v)*2+($v)^2+1≠0 := by
      rw [show ($X) 1*($v)*2+($v)^2+1=($v)^2+2*($v)*($X) 1+1 by ring]
      exact h.F1
    have hF2e : ($X) 2*($v)*2+($v)^2+1≠0 := by
      rw [show ($X) 2*($v)*2+($v)^2+1=($v)^2+2*($v)*($X) 2+1 by ring]
      exact h.F2
    have hF1f : ($v)^2+(($X) 1*2*($v)+1)≠0 := by
      rw [show ($v)^2+(($X) 1*2*($v)+1)=($v)^2+2*($v)*($X) 1+1 by ring]
      exact h.F1
    have hF2f : ($v)^2+(($X) 2*2*($v)+1)≠0 := by
      rw [show ($v)^2+(($X) 2*2*($v)+1)=($v)^2+2*($v)*($X) 2+1 by ring]
      exact h.F2
    have hF1g : ($v)^2+(($v)*($X) 1*2+1)≠0 := by
      rw [show ($v)^2+(($v)*($X) 1*2+1)=($v)^2+2*($v)*($X) 1+1 by ring]
      exact h.F1
    have hF2g : ($v)^2+(($v)*($X) 2*2+1)≠0 := by
      rw [show ($v)^2+(($v)*($X) 2*2+1)=($v)^2+2*($v)*($X) 2+1 by ring]
      exact h.F2
    have hF1h : 1+($X) 1*2*($v)+($v)^2≠0 := by
      rw [show 1+($X) 1*2*($v)+($v)^2=($v)^2+2*($v)*($X) 1+1 by ring]
      exact h.F1
    have hF2h : 1+($X) 2*2*($v)+($v)^2≠0 := by
      rw [show 1+($X) 2*2*($v)+($v)^2=($v)^2+2*($v)*($X) 2+1 by ring]
      exact h.F2
    have hF1i : ($v)^2+(2*($X) 1*($v)+1)≠0 := by
      rw [show ($v)^2+(2*($X) 1*($v)+1)=($v)^2+2*($v)*($X) 1+1 by ring]
      exact h.F1
    have hF2i : ($v)^2+(2*($X) 2*($v)+1)≠0 := by
      rw [show ($v)^2+(2*($X) 2*($v)+1)=($v)^2+2*($v)*($X) 2+1 by ring]
      exact h.F2
    have hvx1c : ($X) 1*($v)+1≠0 := by simpa [mul_comm] using h.vx1
    have hvx2c : ($X) 2*($v)+1≠0 := by simpa [mul_comm] using h.vx2
    have hvx1r : 1+($X) 1*($v)≠0 := by simpa [mul_comm,add_comm] using h.vx1
    have hvx2r : 1+($X) 2*($v)≠0 := by simpa [mul_comm,add_comm] using h.vx2
    have hvx1s : 1+($v)*($X) 1≠0 := by simpa [add_comm] using h.vx1
    have hvx2s : 1+($v)*($X) 2≠0 := by simpa [add_comm] using h.vx2
    have hF1r : 1+($v)*($X) 1*2+($v)^2≠0 := by
      rw [show 1+($v)*($X) 1*2+($v)^2=($v)^2+2*($v)*($X) 1+1 by ring]
      exact h.F1
    have hF2r : 1+($v)*($X) 2*2+($v)^2≠0 := by
      rw [show 1+($v)*($X) 2*2+($v)^2=($v)^2+2*($v)*($X) 2+1 by ring]
      exact h.F2
    have hx1 : 1-($X) 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
    have hx2 : 1-($X) 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
    have hd' : ($X) 2-($X) 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
    all_goals first
      | (apply ricci_hide_num_zero
         intro A C hA hC
         try simp only [← sub_eq_add_neg, mul_inv, inv_inv, inv_neg, ← inv_pow, inv_eq_one_div]
         field_simp [($hv).ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
           h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,hF1b,hF2b,hF1c,hF2c,hF1d,hF2d,hF1e,hF2e,hF1f,hF2f,hF1g,hF2g,hF1h,hF2h,hF1i,hF2i,
           h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1c,hvx2c,hvx1r,hvx2r,hvx1s,hvx2s,h.diff,hx1,hx2,hd']
         try field_simp [($hv).ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
           h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,hF1b,hF2b,hF1c,hF2c,hF1d,hF2d,hF1e,hF2e,hF1f,hF2f,hF1g,hF2g,hF1h,hF2h,hF1i,hF2i,
           h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1c,hvx2c,hvx1r,hvx2r,hvx1s,hvx2s,h.diff,hx1,hx2,hd']
         rw [hA, hC]
         ring)
      | (apply ricci_hide_num_div
         intro A C E hA hC hE
         try simp only [← sub_eq_add_neg, mul_inv, inv_inv, inv_neg, ← inv_pow, inv_eq_one_div]
         field_simp [($hv).ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
           h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,hF1b,hF2b,hF1c,hF2c,hF1d,hF2d,hF1e,hF2e,hF1f,hF2f,hF1g,hF2g,hF1h,hF2h,hF1i,hF2i,
           h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1c,hvx2c,hvx1r,hvx2r,hvx1s,hvx2s,h.diff,hx1,hx2,hd']
         try field_simp [($hv).ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
           h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,hF1b,hF2b,hF1c,hF2c,hF1d,hF2d,hF1e,hF2e,hF1f,hF2f,hF1g,hF2g,hF1h,hF2h,hF1i,hF2i,
           h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1c,hvx2c,hvx1r,hvx2r,hvx1s,hvx2s,h.diff,hx1,hx2,hd']
         rw [hA, hC, hE]
         ring)
      | (apply ricci_hide_inv_add_div
         intro C E hC hE
         try simp only [← sub_eq_add_neg, mul_inv, inv_inv, inv_neg, ← inv_pow, inv_eq_one_div]
         field_simp [($hv).ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
           h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,hF1b,hF2b,hF1c,hF2c,hF1d,hF2d,hF1e,hF2e,hF1f,hF2f,hF1g,hF2g,hF1h,hF2h,hF1i,hF2i,
           h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1c,hvx2c,hvx1r,hvx2r,hvx1s,hvx2s,h.diff,hx1,hx2,hd']
         try field_simp [($hv).ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
           h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,hF1b,hF2b,hF1c,hF2c,hF1d,hF2d,hF1e,hF2e,hF1f,hF2f,hF1g,hF2g,hF1h,hF2h,hF1i,hF2i,
           h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1c,hvx2c,hvx1r,hvx2r,hvx1s,hvx2s,h.diff,hx1,hx2,hd']
         rw [hC, hE]
         ring)
      | (apply ricci_hide_rhs_div
         intro E hE
         try simp only [← sub_eq_add_neg, mul_inv, inv_inv, inv_neg, ← inv_pow, inv_eq_one_div]
         field_simp [($hv).ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
           h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,hF1b,hF2b,hF1c,hF2c,hF1d,hF2d,hF1e,hF2e,hF1f,hF2f,hF1g,hF2g,hF1h,hF2h,hF1i,hF2i,
           h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1c,hvx2c,hvx1r,hvx2r,hvx1s,hvx2s,h.diff,hx1,hx2,hd']
         try field_simp [($hv).ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
           h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,hF1b,hF2b,hF1c,hF2c,hF1d,hF2d,hF1e,hF2e,hF1f,hF2f,hF1g,hF2g,hF1h,hF2h,hF1i,hF2i,
           h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1c,hvx2c,hvx1r,hvx2r,hvx1s,hvx2s,h.diff,hx1,hx2,hd']
         rw [hE]
         ring)
      | (try simp only [← sub_eq_add_neg, mul_inv, inv_inv, inv_neg, ← inv_pow, inv_eq_one_div]
         field_simp [($hv).ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
           h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,hF1b,hF2b,hF1c,hF2c,hF1d,hF2d,hF1e,hF2e,hF1f,hF2f,hF1g,hF2g,hF1h,hF2h,hF1i,hF2i,
           h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1c,hvx2c,hvx1r,hvx2r,hvx1s,hvx2s,h.diff,hx1,hx2,hd']
         try field_simp [($hv).ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
           h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,hF1b,hF2b,hF1c,hF2c,hF1d,hF2d,hF1e,hF2e,hF1f,hF2f,hF1g,hF2g,hF1h,hF2h,hF1i,hF2i,
           h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1c,hvx2c,hvx1r,hvx2r,hvx1s,hvx2s,h.diff,hx1,hx2,hd']
         try ring)
  ))


end TruthMines.Results.BlackRingRigidity.RingModel
