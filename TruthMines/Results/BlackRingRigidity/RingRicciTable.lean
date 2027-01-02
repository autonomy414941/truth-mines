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

theorem ricci_div_add_zero {a b c d : ℝ} (hb : b ≠ 0) (hd : d ≠ 0)
    (h : a * d + b * c = 0) : a / b + c / d = 0 := by
  rw [div_add_div _ _ hb hd, h, zero_div]

theorem ricci_div_add_div {a b c d e f : ℝ} (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0)
    (h : (a * d + b * c) * f = e * (b * d)) : a / b + c / d = e / f := by
  rw [div_add_div _ _ hb hd, div_eq_div_iff (mul_ne_zero hb hd) hf]
  exact h

macro "ricci_denom_ne_zero" hv:ident : tactic =>
  `(tactic|
    repeat first
      | apply mul_ne_zero
      | apply pow_ne_zero
      | exact ($hv).ne'
      | (try simp only [← sub_eq_add_neg]
         first
          | exact h.vMinusOne | exact h.oneMinusV | exact h.vPlusOne | exact h.onePlusV
          | exact h.v2PlusOne | exact h.onePlusV2 | exact h.F1 | exact h.F2
          | exact hF1b | exact hF2b | exact hF1n | exact hF2n | exact hF1r | exact hF2r
          | exact h.x1m | exact h.x1p | exact h.x2m | exact h.x2p
          | exact h.vx1 | exact h.vx2 | exact hvx1r | exact hvx2r
          | exact h.diff | exact hx1 | exact hx2 | exact hd'
          | norm_num))

macro "ricci_arithmetic" v:ident X:ident hv:ident hv1:ident hb:ident : tactic =>
  `(tactic| (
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
    have hvx1r : 1+($X) 1*($v)≠0 := by simpa [mul_comm,add_comm] using h.vx1
    have hvx2r : 1+($X) 2*($v)≠0 := by simpa [mul_comm,add_comm] using h.vx2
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
      | (refine ricci_div_add_zero (by ricci_denom_ne_zero $hv) (by ricci_denom_ne_zero $hv) (by ring))
      | (refine ricci_div_add_div (by ricci_denom_ne_zero $hv) (by ricci_denom_ne_zero $hv) (by ricci_denom_ne_zero $hv) (by ring))
      | (try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
         field_simp [($hv).ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
           h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,hF1b,hF2b,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
         try field_simp [hF1n,hF2n,hF1r,hF2r,hF1b,hF2b,h.oneMinusV,h.onePlusV,h.onePlusV2,
           h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
         try ring
         try (
           have hP1 := pow_ne_zero 4 h.F1
           have hP2 := pow_ne_zero 4 h.F2
           have hP13 := pow_ne_zero 3 h.F1
           have hP23 := pow_ne_zero 3 h.F2
           have hP12 := pow_ne_zero 2 h.F1
           have hP22 := pow_ne_zero 2 h.F2
           ring_nf at hP1 hP2 hP13 hP23 hP12 hP22
           field_simp [h.F1,h.F2,hF1n,hF2n,hF1b,hF2b,hF1r,hF2r,hP1,hP2,hP13,hP23,hP12,hP22,
             hvx1r,hvx2r,h.vx1,h.vx2,h.oneMinusV,h.onePlusV,h.onePlusV2,
             h.x1m,h.x1p,h.x2m,h.x2p,h.diff,hx1,hx2,hd']
           ring))
  ))


end TruthMines.Results.BlackRingRigidity.RingModel
