/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingConnectionVerification
public import TruthMines.Results.BlackRingRigidity.RingConnectionRates
import TruthMines.Core.Geometry.Lorentzian.CoordinateCurvaturePullback
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Vacuum curvature of the balanced canonical ring metric.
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

/-- Keep neutral real scalar terms unevaluated until their exact support
has been determined. The displayed expression is the native Ricci
contraction, with even and odd powers of the spin separated. -/
def ricciEvenRow (ν : ℝ) (x : E) (i j a : I) : ℝ := (gammaJet ν x a a j i).1.rate-(gammaJet ν x j a a i).1.rate+
    ∑ k,
      ((gammaReal ν x a a k).1*(gammaReal ν x k j i).1+
        crossSquare ν*(gammaReal ν x a a k).2*(gammaReal ν x k j i).2)-
      ((gammaReal ν x a j k).1*(gammaReal ν x k a i).1+
        crossSquare ν*(gammaReal ν x a j k).2*(gammaReal ν x k a i).2)

def ricciOddRow (ν : ℝ) (x : E) (i j a : I) : ℝ := (gammaJet ν x a a j i).2.rate-(gammaJet ν x j a a i).2.rate+
    ∑ k,
      ((gammaReal ν x a a k).1*(gammaReal ν x k j i).2+
        (gammaReal ν x a a k).2*(gammaReal ν x k j i).1)-
      ((gammaReal ν x a j k).1*(gammaReal ν x k a i).2+
        (gammaReal ν x a j k).2*(gammaReal ν x k a i).1)

def ricciEvenReal (ν : ℝ) (x : E) (i j : I) : ℝ :=
  ∑ a,ricciEvenRow ν x i j a

def ricciOddReal (ν : ℝ) (x : E) (i j : I) : ℝ :=
  ∑ a,ricciOddRow ν x i j a

theorem ricciEvenReal_eq (ν : ℝ) (x : E) (i j : I) :
    (reducedRicci ν i j).even.value x=ricciEvenReal ν x i j := by
  simp only [reducedRicci,ReducedExpr.sum,even_add,odd_add,even_sub,odd_sub,
    value_add,value_sub,even_times_value,odd_times_value,even_diff_value,odd_diff_value,
    gammaSimple_even_real,gammaSimple_odd_real,gammaRate_even,gammaRate_odd,
    ricciEvenReal,ricciEvenRow,Fin.sum_univ_five,add_assoc]

theorem ricciOddReal_eq (ν : ℝ) (x : E) (i j : I) :
    (reducedRicci ν i j).odd.value x=ricciOddReal ν x i j := by
  simp only [reducedRicci,ReducedExpr.sum,even_add,odd_add,even_sub,odd_sub,
    value_add,value_sub,even_times_value,odd_times_value,even_diff_value,odd_diff_value,
    gammaSimple_even_real,gammaSimple_odd_real,gammaRate_even,gammaRate_odd,
    ricciOddReal,ricciOddRow,Fin.sum_univ_five,add_assoc]

macro "ricci_contract" : tactic => `(tactic|
  simp only [reducedRicci,ReducedExpr.sum,even_add,odd_add,even_sub,odd_sub,
    value_add,value_sub,even_times_value,odd_times_value,even_diff_value,odd_diff_value,
    gammaSimple_even_real,gammaSimple_odd_real,gammaRate_even,gammaRate_odd])
private theorem ricci_even_00_row0 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 0 0 0 = (0:ℝ) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_00_row1 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 0 0 1 = (((((-ν) * (ν + (-(1:ℝ)))) * ((x 1) + (-(x 2)))) * ((((((((5:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((3:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-(((3:ℝ) * (ν ^ (5:ℕ))) * (x 1))) + ((((2:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (3:ℕ))) + (-((ν ^ (5:ℕ)) * (x 2)))))) + (((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) + ((((12:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((-((((6:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((6:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) + ((((8:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ))))))) + ((((-((((22:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + (((4:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((4:ℝ) * (ν ^ (4:ℕ)))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2)) + ((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((((10:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + ((-((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + (-(((10:ℝ) * (ν ^ (3:ℕ))) * (x 1)))))))) + (((((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (3:ℕ))) + (-(((14:ℝ) * (ν ^ (3:ℕ))) * (x 2)))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) + (((((12:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + ((((10:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + ((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((-((((16:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + ((-(((10:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + (-((8:ℝ) * (ν ^ (2:ℕ)))))))) + ((((((5:ℝ) * ν) * ((x 1) ^ (3:ℕ))) + ((((9:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((((4:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ))) + ((-(((7:ℝ) * ν) * (x 1))) + (((2:ℝ) * ν) * ((x 2) ^ (3:ℕ)))))) + (((-(((13:ℝ) * ν) * (x 2))) + ((4:ℝ) * ((x 1) ^ (2:ℕ)))) + ((-(((2:ℝ) * (x 1)) * (x 2))) + (((2:ℝ) * ((x 2) ^ (2:ℕ))) + (-(4:ℝ))))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_00_row2 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 0 0 2 = ((((ν * (ν + (-(1:ℝ)))) * ((x 1) + (-(x 2)))) * ((((((((3:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((3:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-((ν ^ (5:ℕ)) * (x 1))) + ((((4:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (3:ℕ))) + (-(((3:ℝ) * (ν ^ (5:ℕ))) * (x 2)))))) + (((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) + ((((4:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((-((((6:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((4:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) + ((((16:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ))))))) + ((((-((((22:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + (((6:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((4:ℝ) * (ν ^ (4:ℕ)))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2)) + (-((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))))) + (((((6:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + ((((16:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((-((((14:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-(((14:ℝ) * (ν ^ (3:ℕ))) * (x 1)))))))) + (((((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (3:ℕ))) + (-(((10:ℝ) * (ν ^ (3:ℕ))) * (x 2)))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + ((((10:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((-(((10:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((((16:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((-((((16:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((8:ℝ) * (ν ^ (2:ℕ)))))))) + ((((((3:ℝ) * ν) * ((x 1) ^ (3:ℕ))) + ((ν * ((x 1) ^ (2:ℕ))) * (x 2))) + (((((12:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ))) + ((-(((13:ℝ) * ν) * (x 1))) + (((4:ℝ) * ν) * ((x 2) ^ (3:ℕ)))))) + (((-(((7:ℝ) * ν) * (x 2))) + ((2:ℝ) * ((x 1) ^ (2:ℕ)))) + ((-(((2:ℝ) * (x 1)) * (x 2))) + (((4:ℝ) * ((x 2) ^ (2:ℕ))) + (-(4:ℝ))))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_00_row3 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 0 0 3 = (((((-ν) * (ν + (-(1:ℝ)))) * (((x 1) + (-(x 2))) ^ (2:ℕ))) * (((((ν ^ (3:ℕ)) * ((x 1) ^ (2:ℕ))) + ((-((((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + (-(((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))) + ((ν ^ (3:ℕ)) + (((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + (-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))))))) + (((-(((4:ℝ) * (ν ^ (2:ℕ))) * (x 2))) + ((ν * ((x 1) ^ (2:ℕ))) + (-((((2:ℝ) * ν) * (x 1)) * (x 2))))) + ((-(((2:ℝ) * ν) * ((x 2) ^ (2:ℕ)))) + ((-((3:ℝ) * ν)) + (-((2:ℝ) * (x 2)))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_00_row4 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 0 0 4 = (((((ν * (ν + (-(1:ℝ)))) * (((x 1) + (-(x 2))) ^ (2:ℕ))) * ((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 2)) + (1:ℝ)))) * (((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-(ν ^ (3:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) + (((3:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((3:ℝ) * ν) + ((2:ℝ) * (x 1)))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_00_sum1 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (0:ℝ) + (((((-ν) * (ν + (-(1:ℝ)))) * ((x 1) + (-(x 2)))) * ((((((((5:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((3:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-(((3:ℝ) * (ν ^ (5:ℕ))) * (x 1))) + ((((2:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (3:ℕ))) + (-((ν ^ (5:ℕ)) * (x 2)))))) + (((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) + ((((12:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((-((((6:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((6:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) + ((((8:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ))))))) + ((((-((((22:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + (((4:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((4:ℝ) * (ν ^ (4:ℕ)))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2)) + ((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((((10:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + ((-((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + (-(((10:ℝ) * (ν ^ (3:ℕ))) * (x 1)))))))) + (((((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (3:ℕ))) + (-(((14:ℝ) * (ν ^ (3:ℕ))) * (x 2)))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) + (((((12:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + ((((10:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + ((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((-((((16:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + ((-(((10:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + (-((8:ℝ) * (ν ^ (2:ℕ)))))))) + ((((((5:ℝ) * ν) * ((x 1) ^ (3:ℕ))) + ((((9:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((((4:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ))) + ((-(((7:ℝ) * ν) * (x 1))) + (((2:ℝ) * ν) * ((x 2) ^ (3:ℕ)))))) + (((-(((13:ℝ) * ν) * (x 2))) + ((4:ℝ) * ((x 1) ^ (2:ℕ)))) + ((-(((2:ℝ) * (x 1)) * (x 2))) + (((2:ℝ) * ((x 2) ^ (2:ℕ))) + (-(4:ℝ))))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) = (((((-ν) * (ν + (-(1:ℝ)))) * ((x 1) + (-(x 2)))) * ((((((((5:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((3:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-(((3:ℝ) * (ν ^ (5:ℕ))) * (x 1))) + ((((2:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (3:ℕ))) + (-((ν ^ (5:ℕ)) * (x 2)))))) + (((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) + ((((12:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((-((((6:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((6:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) + ((((8:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ))))))) + ((((-((((22:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + (((4:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((4:ℝ) * (ν ^ (4:ℕ)))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2)) + ((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((((10:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + ((-((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + (-(((10:ℝ) * (ν ^ (3:ℕ))) * (x 1)))))))) + (((((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (3:ℕ))) + (-(((14:ℝ) * (ν ^ (3:ℕ))) * (x 2)))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) + (((((12:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + ((((10:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + ((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((-((((16:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + ((-(((10:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + (-((8:ℝ) * (ν ^ (2:ℕ)))))))) + ((((((5:ℝ) * ν) * ((x 1) ^ (3:ℕ))) + ((((9:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((((4:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ))) + ((-(((7:ℝ) * ν) * (x 1))) + (((2:ℝ) * ν) * ((x 2) ^ (3:ℕ)))))) + (((-(((13:ℝ) * ν) * (x 2))) + ((4:ℝ) * ((x 1) ^ (2:ℕ)))) + ((-(((2:ℝ) * (x 1)) * (x 2))) + (((2:ℝ) * ((x 2) ^ (2:ℕ))) + (-(4:ℝ))))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_00_sum2 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (((((-ν) * (ν + (-(1:ℝ)))) * ((x 1) + (-(x 2)))) * ((((((((5:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((3:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-(((3:ℝ) * (ν ^ (5:ℕ))) * (x 1))) + ((((2:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (3:ℕ))) + (-((ν ^ (5:ℕ)) * (x 2)))))) + (((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) + ((((12:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((-((((6:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((6:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) + ((((8:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ))))))) + ((((-((((22:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + (((4:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((4:ℝ) * (ν ^ (4:ℕ)))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2)) + ((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((((10:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + ((-((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + (-(((10:ℝ) * (ν ^ (3:ℕ))) * (x 1)))))))) + (((((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (3:ℕ))) + (-(((14:ℝ) * (ν ^ (3:ℕ))) * (x 2)))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) + (((((12:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + ((((10:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + ((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((-((((16:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + ((-(((10:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + (-((8:ℝ) * (ν ^ (2:ℕ)))))))) + ((((((5:ℝ) * ν) * ((x 1) ^ (3:ℕ))) + ((((9:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((((4:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ))) + ((-(((7:ℝ) * ν) * (x 1))) + (((2:ℝ) * ν) * ((x 2) ^ (3:ℕ)))))) + (((-(((13:ℝ) * ν) * (x 2))) + ((4:ℝ) * ((x 1) ^ (2:ℕ)))) + ((-(((2:ℝ) * (x 1)) * (x 2))) + (((2:ℝ) * ((x 2) ^ (2:ℕ))) + (-(4:ℝ))))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) + ((((ν * (ν + (-(1:ℝ)))) * ((x 1) + (-(x 2)))) * ((((((((3:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((3:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-((ν ^ (5:ℕ)) * (x 1))) + ((((4:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (3:ℕ))) + (-(((3:ℝ) * (ν ^ (5:ℕ))) * (x 2)))))) + (((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) + ((((4:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((-((((6:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((4:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) + ((((16:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ))))))) + ((((-((((22:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + (((6:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((4:ℝ) * (ν ^ (4:ℕ)))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2)) + (-((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))))) + (((((6:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + ((((16:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((-((((14:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-(((14:ℝ) * (ν ^ (3:ℕ))) * (x 1)))))))) + (((((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (3:ℕ))) + (-(((10:ℝ) * (ν ^ (3:ℕ))) * (x 2)))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + ((((10:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((-(((10:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((((16:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((-((((16:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((8:ℝ) * (ν ^ (2:ℕ)))))))) + ((((((3:ℝ) * ν) * ((x 1) ^ (3:ℕ))) + ((ν * ((x 1) ^ (2:ℕ))) * (x 2))) + (((((12:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ))) + ((-(((13:ℝ) * ν) * (x 1))) + (((4:ℝ) * ν) * ((x 2) ^ (3:ℕ)))))) + (((-(((7:ℝ) * ν) * (x 2))) + ((2:ℝ) * ((x 1) ^ (2:ℕ)))) + ((-(((2:ℝ) * (x 1)) * (x 2))) + (((4:ℝ) * ((x 2) ^ (2:ℕ))) + (-(4:ℝ))))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) = (((((-ν) * (ν + (-(1:ℝ)))) * (((x 1) + (-(x 2))) ^ (2:ℕ))) * ((((((ν ^ (5:ℕ)) * ((x 1) ^ (2:ℕ))) + (((ν ^ (5:ℕ)) * (x 1)) * (x 2))) + (((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ))) + ((-(ν ^ (5:ℕ))) + ((((4:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))))) + ((((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (((ν ^ (4:ℕ)) * (x 1)) + ((ν ^ (4:ℕ)) * (x 2)))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + ((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + ((((10:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)))))) + ((((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + (((2:ℝ) * (ν ^ (3:ℕ))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + ((((6:ℝ) * (ν ^ (2:ℕ))) * (x 1)) + (((6:ℝ) * (ν ^ (2:ℕ))) * (x 2))))) + (((ν * ((x 1) ^ (2:ℕ))) + (((((5:ℝ) * ν) * (x 1)) * (x 2)) + (ν * ((x 2) ^ (2:ℕ))))) + (((3:ℝ) * ν) + ((x 1) + (x 2))))))) / (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_00_sum3 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (((((-ν) * (ν + (-(1:ℝ)))) * (((x 1) + (-(x 2))) ^ (2:ℕ))) * ((((((ν ^ (5:ℕ)) * ((x 1) ^ (2:ℕ))) + (((ν ^ (5:ℕ)) * (x 1)) * (x 2))) + (((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ))) + ((-(ν ^ (5:ℕ))) + ((((4:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))))) + ((((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (((ν ^ (4:ℕ)) * (x 1)) + ((ν ^ (4:ℕ)) * (x 2)))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + ((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + ((((10:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)))))) + ((((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + (((2:ℝ) * (ν ^ (3:ℕ))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + ((((6:ℝ) * (ν ^ (2:ℕ))) * (x 1)) + (((6:ℝ) * (ν ^ (2:ℕ))) * (x 2))))) + (((ν * ((x 1) ^ (2:ℕ))) + (((((5:ℝ) * ν) * (x 1)) * (x 2)) + (ν * ((x 2) ^ (2:ℕ))))) + (((3:ℝ) * ν) + ((x 1) + (x 2))))))) / (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ))) + (((((-ν) * (ν + (-(1:ℝ)))) * (((x 1) + (-(x 2))) ^ (2:ℕ))) * (((((ν ^ (3:ℕ)) * ((x 1) ^ (2:ℕ))) + ((-((((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + (-(((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))) + ((ν ^ (3:ℕ)) + (((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + (-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))))))) + (((-(((4:ℝ) * (ν ^ (2:ℕ))) * (x 2))) + ((ν * ((x 1) ^ (2:ℕ))) + (-((((2:ℝ) * ν) * (x 1)) * (x 2))))) + ((-(((2:ℝ) * ν) * ((x 2) ^ (2:ℕ)))) + ((-((3:ℝ) * ν)) + (-((2:ℝ) * (x 2)))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) = ((((((-ν) * (ν + (-(1:ℝ)))) * (((x 1) + (-(x 2))) ^ (2:ℕ))) * ((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 2)) + (1:ℝ)))) * (((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-(ν ^ (3:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) + (((3:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((3:ℝ) * ν) + ((2:ℝ) * (x 1)))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_00_sum4 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ((((((-ν) * (ν + (-(1:ℝ)))) * (((x 1) + (-(x 2))) ^ (2:ℕ))) * ((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 2)) + (1:ℝ)))) * (((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-(ν ^ (3:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) + (((3:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((3:ℝ) * ν) + ((2:ℝ) * (x 1)))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) + (((((ν * (ν + (-(1:ℝ)))) * (((x 1) + (-(x 2))) ^ (2:ℕ))) * ((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 2)) + (1:ℝ)))) * (((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-(ν ^ (3:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) + (((3:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((3:ℝ) * ν) + ((2:ℝ) * (x 1)))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) = (0:ℝ) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_00 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 0 0).even.value x=0 := by
  rw [ricciEvenReal_eq]
  simp only [ricciEvenReal,Fin.sum_univ_five,← add_assoc]
  rw [ricci_even_00_row0 hν hν1 hx, ricci_even_00_row1 hν hν1 hx, ricci_even_00_row2 hν hν1 hx, ricci_even_00_row3 hν hν1 hx, ricci_even_00_row4 hν hν1 hx]
  rw [ricci_even_00_sum1 hν hν1 hx, ricci_even_00_sum2 hν hν1 hx, ricci_even_00_sum3 hν hν1 hx, ricci_even_00_sum4 hν hν1 hx]

private theorem ricci_even_01 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 0 1).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_02 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 0 2).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_03 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 0 3).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_04 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 0 4).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_10 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 1 0).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_11_row0 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 1 1 0 = ((ν * (((((((5:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + ((-((((5:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (-(((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-(((3:ℝ) * (ν ^ (3:ℕ))) * (x 1)))))) + (((-(((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((ν ^ (3:ℕ)) * (x 2))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + ((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + (-((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + ((-((4:ℝ) * (ν ^ (2:ℕ)))) + (((5:ℝ) * ν) * ((x 1) ^ (3:ℕ))))) + ((((((3:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2)) + (((2:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((((4:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((4:ℝ) * ν) * (x 1)) * (x 2)))))) + (((-(((7:ℝ) * ν) * (x 1))) + ((((2:ℝ) * ν) * ((x 2) ^ (2:ℕ))) + (-(((5:ℝ) * ν) * (x 2))))) + ((((4:ℝ) * ((x 1) ^ (2:ℕ))) + (-(((2:ℝ) * (x 1)) * (x 2)))) + (((2:ℝ) * ((x 2) ^ (2:ℕ))) + (-(4:ℝ)))))))) / ((((((2:ℝ) * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((ν * (x 1)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_11_row1 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 1 1 1 = (0:ℝ) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_11_row2 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 1 1 2 = ((ν * (((((ν ^ (4:ℕ)) * (x 1)) + ((-((ν ^ (4:ℕ)) * (x 2))) + ((ν ^ (3:ℕ)) * ((x 1) ^ (2:ℕ))))) + (((-((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + (ν ^ (3:ℕ))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))))) + (((-(((2:ℝ) * (ν ^ (2:ℕ))) * (x 1))) + ((-(((2:ℝ) * (ν ^ (2:ℕ))) * (x 2))) + (ν * ((x 1) ^ (2:ℕ))))) + (((-((((4:ℝ) * ν) * (x 1)) * (x 2))) + (-((3:ℝ) * ν))) + ((-(x 1)) + (-(x 2))))))) / (((((2:ℝ) * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((ν * (x 1)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_11_row3 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 1 1 3 = (((-ν) * ((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))) + ((((3:ℝ) * ν) * ((x 1) ^ (3:ℕ))) + ((-((((5:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((4:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + (((-(ν * (x 1))) + ((-(ν * (x 2))) + ((2:ℝ) * ((x 1) ^ (2:ℕ))))) + ((-(((2:ℝ) * (x 1)) * (x 2))) + (((2:ℝ) * ((x 2) ^ (2:ℕ))) + (-(2:ℝ))))))) / ((((((2:ℝ) * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((ν * (x 1)) + (1:ℝ))) * ((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_11_row4 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 1 1 4 = ((ν * ((((((ν ^ (4:ℕ)) * ((x 1) ^ (2:ℕ))) + ((-((((2:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + ((ν ^ (4:ℕ)) * ((x 2) ^ (2:ℕ))))) + (((ν ^ (3:ℕ)) * ((x 1) ^ (3:ℕ))) + ((-((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))))) + (((-((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + (((ν ^ (3:ℕ)) * (x 1)) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((ν ^ (3:ℕ)) * (x 2)) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) + (-((((6:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) + (ν * ((x 1) ^ (3:ℕ))))) + ((-((((7:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((-(((2:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + ((((4:ℝ) * ν) * (x 1)) * (x 2))))) + (((((5:ℝ) * ν) * (x 1)) + ((-(((2:ℝ) * ν) * ((x 2) ^ (2:ℕ)))) + (ν * (x 2)))) + ((-((x 1) ^ (2:ℕ))) + ((-((x 2) ^ (2:ℕ))) + (2:ℝ))))))) / ((((((2:ℝ) * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((ν * (x 1)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_11_sum1 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ((ν * (((((((5:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + ((-((((5:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (-(((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-(((3:ℝ) * (ν ^ (3:ℕ))) * (x 1)))))) + (((-(((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((ν ^ (3:ℕ)) * (x 2))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + ((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + (-((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + ((-((4:ℝ) * (ν ^ (2:ℕ)))) + (((5:ℝ) * ν) * ((x 1) ^ (3:ℕ))))) + ((((((3:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2)) + (((2:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((((4:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((4:ℝ) * ν) * (x 1)) * (x 2)))))) + (((-(((7:ℝ) * ν) * (x 1))) + ((((2:ℝ) * ν) * ((x 2) ^ (2:ℕ))) + (-(((5:ℝ) * ν) * (x 2))))) + ((((4:ℝ) * ((x 1) ^ (2:ℕ))) + (-(((2:ℝ) * (x 1)) * (x 2)))) + (((2:ℝ) * ((x 2) ^ (2:ℕ))) + (-(4:ℝ)))))))) / ((((((2:ℝ) * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((ν * (x 1)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) + (0:ℝ) = ((ν * (((((((5:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + ((-((((5:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (-(((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-(((3:ℝ) * (ν ^ (3:ℕ))) * (x 1)))))) + (((-(((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((ν ^ (3:ℕ)) * (x 2))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + ((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + (-((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + ((-((4:ℝ) * (ν ^ (2:ℕ)))) + (((5:ℝ) * ν) * ((x 1) ^ (3:ℕ))))) + ((((((3:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2)) + (((2:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((((4:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((4:ℝ) * ν) * (x 1)) * (x 2)))))) + (((-(((7:ℝ) * ν) * (x 1))) + ((((2:ℝ) * ν) * ((x 2) ^ (2:ℕ))) + (-(((5:ℝ) * ν) * (x 2))))) + ((((4:ℝ) * ((x 1) ^ (2:ℕ))) + (-(((2:ℝ) * (x 1)) * (x 2)))) + (((2:ℝ) * ((x 2) ^ (2:ℕ))) + (-(4:ℝ)))))))) / ((((((2:ℝ) * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((ν * (x 1)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_11_sum2 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ((ν * (((((((5:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + ((-((((5:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (-(((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-(((3:ℝ) * (ν ^ (3:ℕ))) * (x 1)))))) + (((-(((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((ν ^ (3:ℕ)) * (x 2))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + ((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + (-((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + ((-((4:ℝ) * (ν ^ (2:ℕ)))) + (((5:ℝ) * ν) * ((x 1) ^ (3:ℕ))))) + ((((((3:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2)) + (((2:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((((4:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((4:ℝ) * ν) * (x 1)) * (x 2)))))) + (((-(((7:ℝ) * ν) * (x 1))) + ((((2:ℝ) * ν) * ((x 2) ^ (2:ℕ))) + (-(((5:ℝ) * ν) * (x 2))))) + ((((4:ℝ) * ((x 1) ^ (2:ℕ))) + (-(((2:ℝ) * (x 1)) * (x 2)))) + (((2:ℝ) * ((x 2) ^ (2:ℕ))) + (-(4:ℝ)))))))) / ((((((2:ℝ) * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((ν * (x 1)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) + ((ν * (((((ν ^ (4:ℕ)) * (x 1)) + ((-((ν ^ (4:ℕ)) * (x 2))) + ((ν ^ (3:ℕ)) * ((x 1) ^ (2:ℕ))))) + (((-((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + (ν ^ (3:ℕ))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))))) + (((-(((2:ℝ) * (ν ^ (2:ℕ))) * (x 1))) + ((-(((2:ℝ) * (ν ^ (2:ℕ))) * (x 2))) + (ν * ((x 1) ^ (2:ℕ))))) + (((-((((4:ℝ) * ν) * (x 1)) * (x 2))) + (-((3:ℝ) * ν))) + ((-(x 1)) + (-(x 2))))))) / (((((2:ℝ) * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((ν * (x 1)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) = ((ν * ((((((ν ^ (4:ℕ)) * ((x 1) ^ (2:ℕ))) + ((-((((2:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + ((ν ^ (4:ℕ)) * ((x 2) ^ (2:ℕ))))) + (((((6:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((10:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-(((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + ((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + (-(((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ)))) + ((-((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))))) + ((((-((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((4:ℝ) * (ν ^ (2:ℕ)))))) + (((((6:ℝ) * ν) * ((x 1) ^ (3:ℕ))) + (-((((2:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((((2:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + ((((8:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((-((((4:ℝ) * ν) * (x 1)) * (x 2))) + (-(((10:ℝ) * ν) * (x 1)))) + ((((2:ℝ) * ν) * ((x 2) ^ (2:ℕ))) + (-(((2:ℝ) * ν) * (x 2))))) + ((((3:ℝ) * ((x 1) ^ (2:ℕ))) + (-(((2:ℝ) * (x 1)) * (x 2)))) + (((3:ℝ) * ((x 2) ^ (2:ℕ))) + (-(4:ℝ)))))))) / ((((((2:ℝ) * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((ν * (x 1)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_11_sum3 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ((ν * ((((((ν ^ (4:ℕ)) * ((x 1) ^ (2:ℕ))) + ((-((((2:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + ((ν ^ (4:ℕ)) * ((x 2) ^ (2:ℕ))))) + (((((6:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((10:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-(((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + ((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + (-(((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ)))) + ((-((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))))) + ((((-((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((4:ℝ) * (ν ^ (2:ℕ)))))) + (((((6:ℝ) * ν) * ((x 1) ^ (3:ℕ))) + (-((((2:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((((2:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + ((((8:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((-((((4:ℝ) * ν) * (x 1)) * (x 2))) + (-(((10:ℝ) * ν) * (x 1)))) + ((((2:ℝ) * ν) * ((x 2) ^ (2:ℕ))) + (-(((2:ℝ) * ν) * (x 2))))) + ((((3:ℝ) * ((x 1) ^ (2:ℕ))) + (-(((2:ℝ) * (x 1)) * (x 2)))) + (((3:ℝ) * ((x 2) ^ (2:ℕ))) + (-(4:ℝ)))))))) / ((((((2:ℝ) * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((ν * (x 1)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) + (((-ν) * ((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))) + ((((3:ℝ) * ν) * ((x 1) ^ (3:ℕ))) + ((-((((5:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((4:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + (((-(ν * (x 1))) + ((-(ν * (x 2))) + ((2:ℝ) * ((x 1) ^ (2:ℕ))))) + ((-(((2:ℝ) * (x 1)) * (x 2))) + (((2:ℝ) * ((x 2) ^ (2:ℕ))) + (-(2:ℝ))))))) / ((((((2:ℝ) * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((ν * (x 1)) + (1:ℝ))) * ((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))))) = (((-ν) * ((((((ν ^ (4:ℕ)) * ((x 1) ^ (2:ℕ))) + ((-((((2:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + ((ν ^ (4:ℕ)) * ((x 2) ^ (2:ℕ))))) + (((ν ^ (3:ℕ)) * ((x 1) ^ (3:ℕ))) + ((-((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))))) + (((-((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + (((ν ^ (3:ℕ)) * (x 1)) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((ν ^ (3:ℕ)) * (x 2)) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) + (-((((6:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) + (ν * ((x 1) ^ (3:ℕ))))) + ((-((((7:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((-(((2:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + ((((4:ℝ) * ν) * (x 1)) * (x 2))))) + (((((5:ℝ) * ν) * (x 1)) + ((-(((2:ℝ) * ν) * ((x 2) ^ (2:ℕ)))) + (ν * (x 2)))) + ((-((x 1) ^ (2:ℕ))) + ((-((x 2) ^ (2:ℕ))) + (2:ℝ))))))) / ((((((2:ℝ) * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((ν * (x 1)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_11_sum4 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (((-ν) * ((((((ν ^ (4:ℕ)) * ((x 1) ^ (2:ℕ))) + ((-((((2:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + ((ν ^ (4:ℕ)) * ((x 2) ^ (2:ℕ))))) + (((ν ^ (3:ℕ)) * ((x 1) ^ (3:ℕ))) + ((-((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))))) + (((-((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + (((ν ^ (3:ℕ)) * (x 1)) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((ν ^ (3:ℕ)) * (x 2)) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) + (-((((6:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) + (ν * ((x 1) ^ (3:ℕ))))) + ((-((((7:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((-(((2:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + ((((4:ℝ) * ν) * (x 1)) * (x 2))))) + (((((5:ℝ) * ν) * (x 1)) + ((-(((2:ℝ) * ν) * ((x 2) ^ (2:ℕ)))) + (ν * (x 2)))) + ((-((x 1) ^ (2:ℕ))) + ((-((x 2) ^ (2:ℕ))) + (2:ℝ))))))) / ((((((2:ℝ) * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((ν * (x 1)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) + ((ν * ((((((ν ^ (4:ℕ)) * ((x 1) ^ (2:ℕ))) + ((-((((2:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + ((ν ^ (4:ℕ)) * ((x 2) ^ (2:ℕ))))) + (((ν ^ (3:ℕ)) * ((x 1) ^ (3:ℕ))) + ((-((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))))) + (((-((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + (((ν ^ (3:ℕ)) * (x 1)) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((ν ^ (3:ℕ)) * (x 2)) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) + (-((((6:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) + (ν * ((x 1) ^ (3:ℕ))))) + ((-((((7:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((-(((2:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + ((((4:ℝ) * ν) * (x 1)) * (x 2))))) + (((((5:ℝ) * ν) * (x 1)) + ((-(((2:ℝ) * ν) * ((x 2) ^ (2:ℕ)))) + (ν * (x 2)))) + ((-((x 1) ^ (2:ℕ))) + ((-((x 2) ^ (2:ℕ))) + (2:ℝ))))))) / ((((((2:ℝ) * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((ν * (x 1)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) = (0:ℝ) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_11 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 1 1).even.value x=0 := by
  rw [ricciEvenReal_eq]
  simp only [ricciEvenReal,Fin.sum_univ_five,← add_assoc]
  rw [ricci_even_11_row0 hν hν1 hx, ricci_even_11_row1 hν hν1 hx, ricci_even_11_row2 hν hν1 hx, ricci_even_11_row3 hν hν1 hx, ricci_even_11_row4 hν hν1 hx]
  rw [ricci_even_11_sum1 hν hν1 hx, ricci_even_11_sum2 hν hν1 hx, ricci_even_11_sum3 hν hν1 hx, ricci_even_11_sum4 hν hν1 hx]

private theorem ricci_even_12_row0 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 1 2 0 = (((-ν) * ((((((-(ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((2:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * (x 2)) + ((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ))))) + (((-(((2:ℝ) * (ν ^ (5:ℕ))) * (x 2))) + (-(((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((((8:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)))))) + ((((-(((2:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((2:ℝ) * (ν ^ (4:ℕ))) * (x 2))) + ((-((2:ℝ) * (ν ^ (4:ℕ)))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((-((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + ((-(((8:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + (((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))))) + ((((-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (((((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + (-(((6:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))))) + ((((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((12:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2)))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (((4:ℝ) * (ν ^ (2:ℕ))) * (x 2))))) + ((((-((4:ℝ) * (ν ^ (2:ℕ)))) + (ν * ((x 1) ^ (2:ℕ)))) + (((((6:ℝ) * ν) * (x 1)) * (x 2)) + (-(((8:ℝ) * ν) * (x 1))))) + (((((3:ℝ) * ν) * ((x 2) ^ (2:ℕ))) + (-(((2:ℝ) * ν) * (x 2)))) + (((2:ℝ) * (x 2)) + (-(2:ℝ)))))))) / (((((x 1) + (-(x 2))) * ((x 2) + (-(1:ℝ)))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_12_row1 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 1 2 1 = (0:ℝ) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_12_row2 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 1 2 2 = (0:ℝ) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_12_row3 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 1 2 3 = (ν / (((x 1) + (-(x 2))) * ((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_12_row4 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 1 2 4 = (((ν * ((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 2)) + (1:ℝ)))) * (((((-(ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-((ν ^ (3:ℕ)) * (x 2))))) + (((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + ((-(((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((ν ^ (2:ℕ)) * (x 2))))) + (((-(ν ^ (2:ℕ))) + ((ν * ((x 1) ^ (2:ℕ))) + ((((2:ℝ) * ν) * (x 1)) * (x 2)))) + (((-(((4:ℝ) * ν) * (x 1))) + (ν * (x 2))) + ((x 2) + (-(1:ℝ))))))) / (((((x 1) + (-(x 2))) * ((x 2) + (-(1:ℝ)))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_12_sum1 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (((-ν) * ((((((-(ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((2:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * (x 2)) + ((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ))))) + (((-(((2:ℝ) * (ν ^ (5:ℕ))) * (x 2))) + (-(((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((((8:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)))))) + ((((-(((2:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((2:ℝ) * (ν ^ (4:ℕ))) * (x 2))) + ((-((2:ℝ) * (ν ^ (4:ℕ)))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((-((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + ((-(((8:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + (((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))))) + ((((-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (((((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + (-(((6:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))))) + ((((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((12:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2)))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (((4:ℝ) * (ν ^ (2:ℕ))) * (x 2))))) + ((((-((4:ℝ) * (ν ^ (2:ℕ)))) + (ν * ((x 1) ^ (2:ℕ)))) + (((((6:ℝ) * ν) * (x 1)) * (x 2)) + (-(((8:ℝ) * ν) * (x 1))))) + (((((3:ℝ) * ν) * ((x 2) ^ (2:ℕ))) + (-(((2:ℝ) * ν) * (x 2)))) + (((2:ℝ) * (x 2)) + (-(2:ℝ)))))))) / (((((x 1) + (-(x 2))) * ((x 2) + (-(1:ℝ)))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) + (0:ℝ) = (((-ν) * ((((((-(ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((2:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * (x 2)) + ((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ))))) + (((-(((2:ℝ) * (ν ^ (5:ℕ))) * (x 2))) + (-(((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((((8:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)))))) + ((((-(((2:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((2:ℝ) * (ν ^ (4:ℕ))) * (x 2))) + ((-((2:ℝ) * (ν ^ (4:ℕ)))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((-((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + ((-(((8:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + (((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))))) + ((((-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (((((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + (-(((6:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))))) + ((((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((12:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2)))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (((4:ℝ) * (ν ^ (2:ℕ))) * (x 2))))) + ((((-((4:ℝ) * (ν ^ (2:ℕ)))) + (ν * ((x 1) ^ (2:ℕ)))) + (((((6:ℝ) * ν) * (x 1)) * (x 2)) + (-(((8:ℝ) * ν) * (x 1))))) + (((((3:ℝ) * ν) * ((x 2) ^ (2:ℕ))) + (-(((2:ℝ) * ν) * (x 2)))) + (((2:ℝ) * (x 2)) + (-(2:ℝ)))))))) / (((((x 1) + (-(x 2))) * ((x 2) + (-(1:ℝ)))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_12_sum2 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (((-ν) * ((((((-(ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((2:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * (x 2)) + ((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ))))) + (((-(((2:ℝ) * (ν ^ (5:ℕ))) * (x 2))) + (-(((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((((8:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)))))) + ((((-(((2:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((2:ℝ) * (ν ^ (4:ℕ))) * (x 2))) + ((-((2:ℝ) * (ν ^ (4:ℕ)))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((-((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + ((-(((8:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + (((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))))) + ((((-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (((((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + (-(((6:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))))) + ((((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((12:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2)))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (((4:ℝ) * (ν ^ (2:ℕ))) * (x 2))))) + ((((-((4:ℝ) * (ν ^ (2:ℕ)))) + (ν * ((x 1) ^ (2:ℕ)))) + (((((6:ℝ) * ν) * (x 1)) * (x 2)) + (-(((8:ℝ) * ν) * (x 1))))) + (((((3:ℝ) * ν) * ((x 2) ^ (2:ℕ))) + (-(((2:ℝ) * ν) * (x 2)))) + (((2:ℝ) * (x 2)) + (-(2:ℝ)))))))) / (((((x 1) + (-(x 2))) * ((x 2) + (-(1:ℝ)))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) + (0:ℝ) = (((-ν) * ((((((-(ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((2:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * (x 2)) + ((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ))))) + (((-(((2:ℝ) * (ν ^ (5:ℕ))) * (x 2))) + (-(((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((((8:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)))))) + ((((-(((2:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((2:ℝ) * (ν ^ (4:ℕ))) * (x 2))) + ((-((2:ℝ) * (ν ^ (4:ℕ)))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((-((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + ((-(((8:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + (((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))))) + ((((-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (((((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + (-(((6:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))))) + ((((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((12:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2)))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (((4:ℝ) * (ν ^ (2:ℕ))) * (x 2))))) + ((((-((4:ℝ) * (ν ^ (2:ℕ)))) + (ν * ((x 1) ^ (2:ℕ)))) + (((((6:ℝ) * ν) * (x 1)) * (x 2)) + (-(((8:ℝ) * ν) * (x 1))))) + (((((3:ℝ) * ν) * ((x 2) ^ (2:ℕ))) + (-(((2:ℝ) * ν) * (x 2)))) + (((2:ℝ) * (x 2)) + (-(2:ℝ)))))))) / (((((x 1) + (-(x 2))) * ((x 2) + (-(1:ℝ)))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_12_sum3 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (((-ν) * ((((((-(ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((2:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * (x 2)) + ((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ))))) + (((-(((2:ℝ) * (ν ^ (5:ℕ))) * (x 2))) + (-(((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((((8:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)))))) + ((((-(((2:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((2:ℝ) * (ν ^ (4:ℕ))) * (x 2))) + ((-((2:ℝ) * (ν ^ (4:ℕ)))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((-((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + ((-(((8:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + (((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))))) + ((((-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (((((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + (-(((6:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))))) + ((((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((12:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2)))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (((4:ℝ) * (ν ^ (2:ℕ))) * (x 2))))) + ((((-((4:ℝ) * (ν ^ (2:ℕ)))) + (ν * ((x 1) ^ (2:ℕ)))) + (((((6:ℝ) * ν) * (x 1)) * (x 2)) + (-(((8:ℝ) * ν) * (x 1))))) + (((((3:ℝ) * ν) * ((x 2) ^ (2:ℕ))) + (-(((2:ℝ) * ν) * (x 2)))) + (((2:ℝ) * (x 2)) + (-(2:ℝ)))))))) / (((((x 1) + (-(x 2))) * ((x 2) + (-(1:ℝ)))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) + (ν / (((x 1) + (-(x 2))) * ((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))))) = ((((-ν) * ((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 2)) + (1:ℝ)))) * (((((-(ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-((ν ^ (3:ℕ)) * (x 2))))) + (((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + ((-(((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((ν ^ (2:ℕ)) * (x 2))))) + (((-(ν ^ (2:ℕ))) + ((ν * ((x 1) ^ (2:ℕ))) + ((((2:ℝ) * ν) * (x 1)) * (x 2)))) + (((-(((4:ℝ) * ν) * (x 1))) + (ν * (x 2))) + ((x 2) + (-(1:ℝ))))))) / (((((x 1) + (-(x 2))) * ((x 2) + (-(1:ℝ)))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_12_sum4 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ((((-ν) * ((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 2)) + (1:ℝ)))) * (((((-(ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-((ν ^ (3:ℕ)) * (x 2))))) + (((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + ((-(((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((ν ^ (2:ℕ)) * (x 2))))) + (((-(ν ^ (2:ℕ))) + ((ν * ((x 1) ^ (2:ℕ))) + ((((2:ℝ) * ν) * (x 1)) * (x 2)))) + (((-(((4:ℝ) * ν) * (x 1))) + (ν * (x 2))) + ((x 2) + (-(1:ℝ))))))) / (((((x 1) + (-(x 2))) * ((x 2) + (-(1:ℝ)))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) + (((ν * ((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 2)) + (1:ℝ)))) * (((((-(ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-((ν ^ (3:ℕ)) * (x 2))))) + (((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + ((-(((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((ν ^ (2:ℕ)) * (x 2))))) + (((-(ν ^ (2:ℕ))) + ((ν * ((x 1) ^ (2:ℕ))) + ((((2:ℝ) * ν) * (x 1)) * (x 2)))) + (((-(((4:ℝ) * ν) * (x 1))) + (ν * (x 2))) + ((x 2) + (-(1:ℝ))))))) / (((((x 1) + (-(x 2))) * ((x 2) + (-(1:ℝ)))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) = (0:ℝ) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_12 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 1 2).even.value x=0 := by
  rw [ricciEvenReal_eq]
  simp only [ricciEvenReal,Fin.sum_univ_five,← add_assoc]
  rw [ricci_even_12_row0 hν hν1 hx, ricci_even_12_row1 hν hν1 hx, ricci_even_12_row2 hν hν1 hx, ricci_even_12_row3 hν hν1 hx, ricci_even_12_row4 hν hν1 hx]
  rw [ricci_even_12_sum1 hν hν1 hx, ricci_even_12_sum2 hν hν1 hx, ricci_even_12_sum3 hν hν1 hx, ricci_even_12_sum4 hν hν1 hx]

private theorem ricci_even_13 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 1 3).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_14 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 1 4).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_20 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 2 0).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_21_row0 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 2 1 0 = (((((-(2:ℝ)) * ν) * ((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 2)) + (1:ℝ)))) * (((((-(ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-((ν ^ (3:ℕ)) * (x 2))))) + (((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + ((-(((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((ν ^ (2:ℕ)) * (x 2))))) + (((-(ν ^ (2:ℕ))) + ((ν * ((x 1) ^ (2:ℕ))) + ((((2:ℝ) * ν) * (x 1)) * (x 2)))) + (((-(((4:ℝ) * ν) * (x 1))) + (ν * (x 2))) + ((x 2) + (-(1:ℝ))))))) / (((((x 1) + (-(x 2))) * ((x 2) + (-(1:ℝ)))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_21_row1 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 2 1 1 = (0:ℝ) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_21_row2 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 2 1 2 = (0:ℝ) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_21_row3 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 2 1 3 = (ν / (((x 1) + (-(x 2))) * ((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_21_row4 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 2 1 4 = ((ν * (((((((-(2:ℝ)) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((4:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * (x 2)) + (-((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ)))))) + (((-((ν ^ (5:ℕ)) * (x 2))) + (-(((4:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + ((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))))) + (((-(((4:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((ν ^ (4:ℕ)) * (x 2)) + (-(ν ^ (4:ℕ))))) + ((((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 1))))))) + ((((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + ((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((12:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2)))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * (x 2))))) + (((-((2:ℝ) * (ν ^ (2:ℕ)))) + ((((2:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + (-(((4:ℝ) * ν) * (x 1))))) + (((((3:ℝ) * ν) * ((x 2) ^ (2:ℕ))) + (-(ν * (x 2)))) + ((x 2) + (-(1:ℝ)))))))) / (((((x 1) + (-(x 2))) * ((x 2) + (-(1:ℝ)))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_21_sum1 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (((((-(2:ℝ)) * ν) * ((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 2)) + (1:ℝ)))) * (((((-(ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-((ν ^ (3:ℕ)) * (x 2))))) + (((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + ((-(((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((ν ^ (2:ℕ)) * (x 2))))) + (((-(ν ^ (2:ℕ))) + ((ν * ((x 1) ^ (2:ℕ))) + ((((2:ℝ) * ν) * (x 1)) * (x 2)))) + (((-(((4:ℝ) * ν) * (x 1))) + (ν * (x 2))) + ((x 2) + (-(1:ℝ))))))) / (((((x 1) + (-(x 2))) * ((x 2) + (-(1:ℝ)))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) + (0:ℝ) = (((((-(2:ℝ)) * ν) * ((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 2)) + (1:ℝ)))) * (((((-(ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-((ν ^ (3:ℕ)) * (x 2))))) + (((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + ((-(((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((ν ^ (2:ℕ)) * (x 2))))) + (((-(ν ^ (2:ℕ))) + ((ν * ((x 1) ^ (2:ℕ))) + ((((2:ℝ) * ν) * (x 1)) * (x 2)))) + (((-(((4:ℝ) * ν) * (x 1))) + (ν * (x 2))) + ((x 2) + (-(1:ℝ))))))) / (((((x 1) + (-(x 2))) * ((x 2) + (-(1:ℝ)))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_21_sum2 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (((((-(2:ℝ)) * ν) * ((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 2)) + (1:ℝ)))) * (((((-(ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-((ν ^ (3:ℕ)) * (x 2))))) + (((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + ((-(((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((ν ^ (2:ℕ)) * (x 2))))) + (((-(ν ^ (2:ℕ))) + ((ν * ((x 1) ^ (2:ℕ))) + ((((2:ℝ) * ν) * (x 1)) * (x 2)))) + (((-(((4:ℝ) * ν) * (x 1))) + (ν * (x 2))) + ((x 2) + (-(1:ℝ))))))) / (((((x 1) + (-(x 2))) * ((x 2) + (-(1:ℝ)))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) + (0:ℝ) = (((((-(2:ℝ)) * ν) * ((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 2)) + (1:ℝ)))) * (((((-(ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-((ν ^ (3:ℕ)) * (x 2))))) + (((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + ((-(((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((ν ^ (2:ℕ)) * (x 2))))) + (((-(ν ^ (2:ℕ))) + ((ν * ((x 1) ^ (2:ℕ))) + ((((2:ℝ) * ν) * (x 1)) * (x 2)))) + (((-(((4:ℝ) * ν) * (x 1))) + (ν * (x 2))) + ((x 2) + (-(1:ℝ))))))) / (((((x 1) + (-(x 2))) * ((x 2) + (-(1:ℝ)))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_21_sum3 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (((((-(2:ℝ)) * ν) * ((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 2)) + (1:ℝ)))) * (((((-(ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-((ν ^ (3:ℕ)) * (x 2))))) + (((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + ((-(((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((ν ^ (2:ℕ)) * (x 2))))) + (((-(ν ^ (2:ℕ))) + ((ν * ((x 1) ^ (2:ℕ))) + ((((2:ℝ) * ν) * (x 1)) * (x 2)))) + (((-(((4:ℝ) * ν) * (x 1))) + (ν * (x 2))) + ((x 2) + (-(1:ℝ))))))) / (((((x 1) + (-(x 2))) * ((x 2) + (-(1:ℝ)))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) + (ν / (((x 1) + (-(x 2))) * ((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))))) = (((-ν) * (((((((-(2:ℝ)) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((4:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * (x 2)) + (-((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ)))))) + (((-((ν ^ (5:ℕ)) * (x 2))) + (-(((4:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + ((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))))) + (((-(((4:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((ν ^ (4:ℕ)) * (x 2)) + (-(ν ^ (4:ℕ))))) + ((((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 1))))))) + ((((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + ((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((12:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2)))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * (x 2))))) + (((-((2:ℝ) * (ν ^ (2:ℕ)))) + ((((2:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + (-(((4:ℝ) * ν) * (x 1))))) + (((((3:ℝ) * ν) * ((x 2) ^ (2:ℕ))) + (-(ν * (x 2)))) + ((x 2) + (-(1:ℝ)))))))) / (((((x 1) + (-(x 2))) * ((x 2) + (-(1:ℝ)))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_21_sum4 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (((-ν) * (((((((-(2:ℝ)) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((4:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * (x 2)) + (-((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ)))))) + (((-((ν ^ (5:ℕ)) * (x 2))) + (-(((4:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + ((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))))) + (((-(((4:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((ν ^ (4:ℕ)) * (x 2)) + (-(ν ^ (4:ℕ))))) + ((((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 1))))))) + ((((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + ((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((12:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2)))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * (x 2))))) + (((-((2:ℝ) * (ν ^ (2:ℕ)))) + ((((2:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + (-(((4:ℝ) * ν) * (x 1))))) + (((((3:ℝ) * ν) * ((x 2) ^ (2:ℕ))) + (-(ν * (x 2)))) + ((x 2) + (-(1:ℝ)))))))) / (((((x 1) + (-(x 2))) * ((x 2) + (-(1:ℝ)))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) + ((ν * (((((((-(2:ℝ)) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((4:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * (x 2)) + (-((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ)))))) + (((-((ν ^ (5:ℕ)) * (x 2))) + (-(((4:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + ((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))))) + (((-(((4:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((ν ^ (4:ℕ)) * (x 2)) + (-(ν ^ (4:ℕ))))) + ((((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 1))))))) + ((((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + ((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((12:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2)))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * (x 2))))) + (((-((2:ℝ) * (ν ^ (2:ℕ)))) + ((((2:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + (-(((4:ℝ) * ν) * (x 1))))) + (((((3:ℝ) * ν) * ((x 2) ^ (2:ℕ))) + (-(ν * (x 2)))) + ((x 2) + (-(1:ℝ)))))))) / (((((x 1) + (-(x 2))) * ((x 2) + (-(1:ℝ)))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) = (0:ℝ) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_21 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 2 1).even.value x=0 := by
  rw [ricciEvenReal_eq]
  simp only [ricciEvenReal,Fin.sum_univ_five,← add_assoc]
  rw [ricci_even_21_row0 hν hν1 hx, ricci_even_21_row1 hν hν1 hx, ricci_even_21_row2 hν hν1 hx, ricci_even_21_row3 hν hν1 hx, ricci_even_21_row4 hν hν1 hx]
  rw [ricci_even_21_sum1 hν hν1 hx, ricci_even_21_sum2 hν hν1 hx, ricci_even_21_sum3 hν hν1 hx, ricci_even_21_sum4 hν hν1 hx]

private theorem ricci_even_22_row0 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 2 2 0 = ((ν * (((((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + ((-((((7:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (-(((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))))) + (((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-((ν ^ (3:ℕ)) * (x 1)))))) + (((-(((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-(((3:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))))) + (((-((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-(((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + (-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))))))) + ((((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + ((-((4:ℝ) * (ν ^ (2:ℕ)))) + (((3:ℝ) * ν) * ((x 1) ^ (3:ℕ))))) + ((((ν * ((x 1) ^ (2:ℕ))) * (x 2)) + (((4:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((((8:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((8:ℝ) * ν) * (x 1)) * (x 2)))))) + (((-(((13:ℝ) * ν) * (x 1))) + ((((4:ℝ) * ν) * ((x 2) ^ (2:ℕ))) + (ν * (x 2)))) + ((((2:ℝ) * ((x 1) ^ (2:ℕ))) + (-(((2:ℝ) * (x 1)) * (x 2)))) + (((4:ℝ) * ((x 2) ^ (2:ℕ))) + (-(4:ℝ)))))))) / ((((((2:ℝ) * ((x 1) + (-(x 2)))) * ((x 2) + (-(1:ℝ)))) * ((x 2) + (1:ℝ))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_22_row1 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 2 2 1 = (((-ν) * (((((ν ^ (4:ℕ)) * (x 1)) + ((-((ν ^ (4:ℕ)) * (x 2))) + ((ν ^ (3:ℕ)) * ((x 1) ^ (2:ℕ))))) + (((-((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + (ν ^ (3:ℕ))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))))) + (((-(((2:ℝ) * (ν ^ (2:ℕ))) * (x 1))) + ((-(((2:ℝ) * (ν ^ (2:ℕ))) * (x 2))) + (ν * ((x 1) ^ (2:ℕ))))) + (((-((((4:ℝ) * ν) * (x 1)) * (x 2))) + (-((3:ℝ) * ν))) + ((-(x 1)) + (-(x 2))))))) / (((((2:ℝ) * ((x 2) + (-(1:ℝ)))) * ((x 2) + (1:ℝ))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_22_row2 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 2 2 2 = (0:ℝ) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_22_row3 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 2 2 3 = (((-ν) * (((((ν ^ (2:ℕ)) * ((x 1) ^ (2:ℕ))) + (-((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2)))) + (((ν ^ (2:ℕ)) * ((x 2) ^ (2:ℕ))) + ((ν * ((x 1) ^ (3:ℕ))) + (-((ν * ((x 1) ^ (2:ℕ))) * (x 2)))))) + ((((((2:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ))) + ((-(ν * (x 1))) + (-(ν * (x 2))))) + (((x 1) ^ (2:ℕ)) + (((x 2) ^ (2:ℕ)) + (-(2:ℝ))))))) / ((((((2:ℝ) * ((x 1) + (-(x 2)))) * ((x 2) + (-(1:ℝ)))) * ((x 2) + (1:ℝ))) * ((ν * (x 2)) + (1:ℝ))) * ((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_22_row4 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 2 2 4 = ((ν * (((((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + (((2:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((ν ^ (3:ℕ)) * ((x 1) ^ (3:ℕ))) + ((-((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))))) + (((-((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + (((ν ^ (3:ℕ)) * (x 1)) + (((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((ν ^ (3:ℕ)) * (x 2)) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) + (-((((6:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) + (ν * ((x 1) ^ (3:ℕ))))) + ((-((((7:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((-(((4:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + ((((8:ℝ) * ν) * (x 1)) * (x 2))))) + (((((5:ℝ) * ν) * (x 1)) + ((-(((4:ℝ) * ν) * ((x 2) ^ (2:ℕ)))) + (ν * (x 2)))) + (((-((2:ℝ) * ((x 1) ^ (2:ℕ)))) + (((2:ℝ) * (x 1)) * (x 2))) + ((-((2:ℝ) * ((x 2) ^ (2:ℕ)))) + (2:ℝ))))))) / ((((((2:ℝ) * ((x 1) + (-(x 2)))) * ((x 2) + (-(1:ℝ)))) * ((x 2) + (1:ℝ))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_22_sum1 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ((ν * (((((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + ((-((((7:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (-(((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))))) + (((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-((ν ^ (3:ℕ)) * (x 1)))))) + (((-(((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-(((3:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))))) + (((-((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-(((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + (-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))))))) + ((((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + ((-((4:ℝ) * (ν ^ (2:ℕ)))) + (((3:ℝ) * ν) * ((x 1) ^ (3:ℕ))))) + ((((ν * ((x 1) ^ (2:ℕ))) * (x 2)) + (((4:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((((8:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((8:ℝ) * ν) * (x 1)) * (x 2)))))) + (((-(((13:ℝ) * ν) * (x 1))) + ((((4:ℝ) * ν) * ((x 2) ^ (2:ℕ))) + (ν * (x 2)))) + ((((2:ℝ) * ((x 1) ^ (2:ℕ))) + (-(((2:ℝ) * (x 1)) * (x 2)))) + (((4:ℝ) * ((x 2) ^ (2:ℕ))) + (-(4:ℝ)))))))) / ((((((2:ℝ) * ((x 1) + (-(x 2)))) * ((x 2) + (-(1:ℝ)))) * ((x 2) + (1:ℝ))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) + (((-ν) * (((((ν ^ (4:ℕ)) * (x 1)) + ((-((ν ^ (4:ℕ)) * (x 2))) + ((ν ^ (3:ℕ)) * ((x 1) ^ (2:ℕ))))) + (((-((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + (ν ^ (3:ℕ))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))))) + (((-(((2:ℝ) * (ν ^ (2:ℕ))) * (x 1))) + ((-(((2:ℝ) * (ν ^ (2:ℕ))) * (x 2))) + (ν * ((x 1) ^ (2:ℕ))))) + (((-((((4:ℝ) * ν) * (x 1)) * (x 2))) + (-((3:ℝ) * ν))) + ((-(x 1)) + (-(x 2))))))) / (((((2:ℝ) * ((x 2) + (-(1:ℝ)))) * ((x 2) + (1:ℝ))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) = ((ν * ((((((-(ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((2:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)) + (-((ν ^ (4:ℕ)) * ((x 2) ^ (2:ℕ)))))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-(((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + ((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + (-(((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-(((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))))))) + ((((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((4:ℝ) * (ν ^ (2:ℕ)))))) + (((((2:ℝ) * ν) * ((x 1) ^ (3:ℕ))) + ((((6:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((4:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + ((((4:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((-((((8:ℝ) * ν) * (x 1)) * (x 2))) + (-(((10:ℝ) * ν) * (x 1)))) + ((((4:ℝ) * ν) * ((x 2) ^ (2:ℕ))) + (-(((2:ℝ) * ν) * (x 2))))) + ((((3:ℝ) * ((x 1) ^ (2:ℕ))) + (-(((2:ℝ) * (x 1)) * (x 2)))) + (((3:ℝ) * ((x 2) ^ (2:ℕ))) + (-(4:ℝ)))))))) / ((((((2:ℝ) * ((x 1) + (-(x 2)))) * ((x 2) + (-(1:ℝ)))) * ((x 2) + (1:ℝ))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_22_sum2 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ((ν * ((((((-(ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((2:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)) + (-((ν ^ (4:ℕ)) * ((x 2) ^ (2:ℕ)))))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-(((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + ((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + (-(((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-(((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))))))) + ((((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((4:ℝ) * (ν ^ (2:ℕ)))))) + (((((2:ℝ) * ν) * ((x 1) ^ (3:ℕ))) + ((((6:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((4:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + ((((4:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((-((((8:ℝ) * ν) * (x 1)) * (x 2))) + (-(((10:ℝ) * ν) * (x 1)))) + ((((4:ℝ) * ν) * ((x 2) ^ (2:ℕ))) + (-(((2:ℝ) * ν) * (x 2))))) + ((((3:ℝ) * ((x 1) ^ (2:ℕ))) + (-(((2:ℝ) * (x 1)) * (x 2)))) + (((3:ℝ) * ((x 2) ^ (2:ℕ))) + (-(4:ℝ)))))))) / ((((((2:ℝ) * ((x 1) + (-(x 2)))) * ((x 2) + (-(1:ℝ)))) * ((x 2) + (1:ℝ))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) + (0:ℝ) = ((ν * ((((((-(ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((2:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)) + (-((ν ^ (4:ℕ)) * ((x 2) ^ (2:ℕ)))))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-(((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + ((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + (-(((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-(((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))))))) + ((((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((4:ℝ) * (ν ^ (2:ℕ)))))) + (((((2:ℝ) * ν) * ((x 1) ^ (3:ℕ))) + ((((6:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((4:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + ((((4:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((-((((8:ℝ) * ν) * (x 1)) * (x 2))) + (-(((10:ℝ) * ν) * (x 1)))) + ((((4:ℝ) * ν) * ((x 2) ^ (2:ℕ))) + (-(((2:ℝ) * ν) * (x 2))))) + ((((3:ℝ) * ((x 1) ^ (2:ℕ))) + (-(((2:ℝ) * (x 1)) * (x 2)))) + (((3:ℝ) * ((x 2) ^ (2:ℕ))) + (-(4:ℝ)))))))) / ((((((2:ℝ) * ((x 1) + (-(x 2)))) * ((x 2) + (-(1:ℝ)))) * ((x 2) + (1:ℝ))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_22_sum3 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ((ν * ((((((-(ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((2:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)) + (-((ν ^ (4:ℕ)) * ((x 2) ^ (2:ℕ)))))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-(((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + ((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + (-(((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-(((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))))))) + ((((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((4:ℝ) * (ν ^ (2:ℕ)))))) + (((((2:ℝ) * ν) * ((x 1) ^ (3:ℕ))) + ((((6:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((4:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + ((((4:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((-((((8:ℝ) * ν) * (x 1)) * (x 2))) + (-(((10:ℝ) * ν) * (x 1)))) + ((((4:ℝ) * ν) * ((x 2) ^ (2:ℕ))) + (-(((2:ℝ) * ν) * (x 2))))) + ((((3:ℝ) * ((x 1) ^ (2:ℕ))) + (-(((2:ℝ) * (x 1)) * (x 2)))) + (((3:ℝ) * ((x 2) ^ (2:ℕ))) + (-(4:ℝ)))))))) / ((((((2:ℝ) * ((x 1) + (-(x 2)))) * ((x 2) + (-(1:ℝ)))) * ((x 2) + (1:ℝ))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) + (((-ν) * (((((ν ^ (2:ℕ)) * ((x 1) ^ (2:ℕ))) + (-((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2)))) + (((ν ^ (2:ℕ)) * ((x 2) ^ (2:ℕ))) + ((ν * ((x 1) ^ (3:ℕ))) + (-((ν * ((x 1) ^ (2:ℕ))) * (x 2)))))) + ((((((2:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ))) + ((-(ν * (x 1))) + (-(ν * (x 2))))) + (((x 1) ^ (2:ℕ)) + (((x 2) ^ (2:ℕ)) + (-(2:ℝ))))))) / ((((((2:ℝ) * ((x 1) + (-(x 2)))) * ((x 2) + (-(1:ℝ)))) * ((x 2) + (1:ℝ))) * ((ν * (x 2)) + (1:ℝ))) * ((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))))) = (((-ν) * (((((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + (((2:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((ν ^ (3:ℕ)) * ((x 1) ^ (3:ℕ))) + ((-((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))))) + (((-((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + (((ν ^ (3:ℕ)) * (x 1)) + (((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((ν ^ (3:ℕ)) * (x 2)) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) + (-((((6:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) + (ν * ((x 1) ^ (3:ℕ))))) + ((-((((7:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((-(((4:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + ((((8:ℝ) * ν) * (x 1)) * (x 2))))) + (((((5:ℝ) * ν) * (x 1)) + ((-(((4:ℝ) * ν) * ((x 2) ^ (2:ℕ)))) + (ν * (x 2)))) + (((-((2:ℝ) * ((x 1) ^ (2:ℕ)))) + (((2:ℝ) * (x 1)) * (x 2))) + ((-((2:ℝ) * ((x 2) ^ (2:ℕ)))) + (2:ℝ))))))) / ((((((2:ℝ) * ((x 1) + (-(x 2)))) * ((x 2) + (-(1:ℝ)))) * ((x 2) + (1:ℝ))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_22_sum4 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (((-ν) * (((((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + (((2:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((ν ^ (3:ℕ)) * ((x 1) ^ (3:ℕ))) + ((-((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))))) + (((-((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + (((ν ^ (3:ℕ)) * (x 1)) + (((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((ν ^ (3:ℕ)) * (x 2)) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) + (-((((6:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) + (ν * ((x 1) ^ (3:ℕ))))) + ((-((((7:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((-(((4:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + ((((8:ℝ) * ν) * (x 1)) * (x 2))))) + (((((5:ℝ) * ν) * (x 1)) + ((-(((4:ℝ) * ν) * ((x 2) ^ (2:ℕ)))) + (ν * (x 2)))) + (((-((2:ℝ) * ((x 1) ^ (2:ℕ)))) + (((2:ℝ) * (x 1)) * (x 2))) + ((-((2:ℝ) * ((x 2) ^ (2:ℕ)))) + (2:ℝ))))))) / ((((((2:ℝ) * ((x 1) + (-(x 2)))) * ((x 2) + (-(1:ℝ)))) * ((x 2) + (1:ℝ))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) + ((ν * (((((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + (((2:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((ν ^ (3:ℕ)) * ((x 1) ^ (3:ℕ))) + ((-((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))))) + (((-((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + (((ν ^ (3:ℕ)) * (x 1)) + (((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((ν ^ (3:ℕ)) * (x 2)) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) + (-((((6:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) + (ν * ((x 1) ^ (3:ℕ))))) + ((-((((7:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((-(((4:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + ((((8:ℝ) * ν) * (x 1)) * (x 2))))) + (((((5:ℝ) * ν) * (x 1)) + ((-(((4:ℝ) * ν) * ((x 2) ^ (2:ℕ)))) + (ν * (x 2)))) + (((-((2:ℝ) * ((x 1) ^ (2:ℕ)))) + (((2:ℝ) * (x 1)) * (x 2))) + ((-((2:ℝ) * ((x 2) ^ (2:ℕ)))) + (2:ℝ))))))) / ((((((2:ℝ) * ((x 1) + (-(x 2)))) * ((x 2) + (-(1:ℝ)))) * ((x 2) + (1:ℝ))) * ((ν * (x 2)) + (1:ℝ))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) = (0:ℝ) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_22 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 2 2).even.value x=0 := by
  rw [ricciEvenReal_eq]
  simp only [ricciEvenReal,Fin.sum_univ_five,← add_assoc]
  rw [ricci_even_22_row0 hν hν1 hx, ricci_even_22_row1 hν hν1 hx, ricci_even_22_row2 hν hν1 hx, ricci_even_22_row3 hν hν1 hx, ricci_even_22_row4 hν hν1 hx]
  rw [ricci_even_22_sum1 hν hν1 hx, ricci_even_22_sum2 hν hν1 hx, ricci_even_22_sum3 hν hν1 hx, ricci_even_22_sum4 hν hν1 hx]

private theorem ricci_even_23 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 2 3).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_24 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 2 4).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_30 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 3 0).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_31 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 3 1).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_32 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 3 2).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_33_row0 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 3 3 0 = (((((ν * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((ν * (x 1)) + (1:ℝ))) * (((((ν ^ (3:ℕ)) * ((x 1) ^ (2:ℕ))) + ((-((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + (-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 1))))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * (x 2)) + (ν ^ (3:ℕ))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))))) + ((((-(((2:ℝ) * (ν ^ (2:ℕ))) * (x 1))) + (-(((2:ℝ) * (ν ^ (2:ℕ))) * (x 2)))) + ((ν * ((x 1) ^ (2:ℕ))) + (-((((4:ℝ) * ν) * (x 1)) * (x 2))))) + (((((2:ℝ) * ν) * (x 1)) + (-(((2:ℝ) * ν) * (x 2)))) + ((-((3:ℝ) * ν)) + (-((2:ℝ) * (x 2)))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_33_row1 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 3 3 1 = ((((((-ν) * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((ν * (x 1)) + (1:ℝ))) * ((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))) + ((((3:ℝ) * ν) * ((x 1) ^ (3:ℕ))) + ((-((((5:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((4:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + (((-(ν * (x 1))) + ((-(ν * (x 2))) + ((2:ℝ) * ((x 1) ^ (2:ℕ))))) + ((-(((2:ℝ) * (x 1)) * (x 2))) + (((2:ℝ) * ((x 2) ^ (2:ℕ))) + (-(2:ℝ))))))) / (((2:ℝ) * ((x 1) + (-(x 2)))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_33_row2 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 3 3 2 = (((((ν * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((ν * (x 1)) + (1:ℝ))) * (((((ν ^ (2:ℕ)) * ((x 1) ^ (2:ℕ))) + (-((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2)))) + (((ν ^ (2:ℕ)) * ((x 2) ^ (2:ℕ))) + ((ν * ((x 1) ^ (3:ℕ))) + (-((ν * ((x 1) ^ (2:ℕ))) * (x 2)))))) + ((((((2:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ))) + ((-(ν * (x 1))) + (-(ν * (x 2))))) + (((x 1) ^ (2:ℕ)) + (((x 2) ^ (2:ℕ)) + (-(2:ℝ))))))) / (((2:ℝ) * ((x 1) + (-(x 2)))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_33_row3 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 3 3 3 = (0:ℝ) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_33_row4 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 3 3 4 = (((((ν * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((ν * (x 1)) + (1:ℝ))) * (((((ν ^ (4:ℕ)) * (x 1)) + ((-((ν ^ (4:ℕ)) * (x 2))) + (((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)) + (-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2)))) + ((-(ν ^ (3:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ)))))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) + ((((3:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + (-(((2:ℝ) * ν) * (x 1))))) + (((((2:ℝ) * ν) * (x 2)) + ((3:ℝ) * ν)) + ((x 1) + (x 2)))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_33_sum1 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (((((ν * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((ν * (x 1)) + (1:ℝ))) * (((((ν ^ (3:ℕ)) * ((x 1) ^ (2:ℕ))) + ((-((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + (-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 1))))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * (x 2)) + (ν ^ (3:ℕ))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))))) + ((((-(((2:ℝ) * (ν ^ (2:ℕ))) * (x 1))) + (-(((2:ℝ) * (ν ^ (2:ℕ))) * (x 2)))) + ((ν * ((x 1) ^ (2:ℕ))) + (-((((4:ℝ) * ν) * (x 1)) * (x 2))))) + (((((2:ℝ) * ν) * (x 1)) + (-(((2:ℝ) * ν) * (x 2)))) + ((-((3:ℝ) * ν)) + (-((2:ℝ) * (x 2)))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) + ((((((-ν) * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((ν * (x 1)) + (1:ℝ))) * ((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))) + ((((3:ℝ) * ν) * ((x 1) ^ (3:ℕ))) + ((-((((5:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((4:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + (((-(ν * (x 1))) + ((-(ν * (x 2))) + ((2:ℝ) * ((x 1) ^ (2:ℕ))))) + ((-(((2:ℝ) * (x 1)) * (x 2))) + (((2:ℝ) * ((x 2) ^ (2:ℕ))) + (-(2:ℝ))))))) / (((2:ℝ) * ((x 1) + (-(x 2)))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) = ((((((-ν) * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((ν * (x 1)) + (1:ℝ))) * ((((((ν ^ (4:ℕ)) * ((x 1) ^ (2:ℕ))) + ((-((((2:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + ((ν ^ (4:ℕ)) * ((x 2) ^ (2:ℕ))))) + ((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + ((-((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((ν ^ (3:ℕ)) * ((x 1) ^ (2:ℕ)))))) + ((((((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + ((-((((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + (-((ν ^ (3:ℕ)) * (x 1))))) + ((((ν ^ (3:ℕ)) * ((x 2) ^ (2:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ)))) + ((-((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + ((ν ^ (2:ℕ)) * ((x 2) ^ (2:ℕ))))) + (((-(ν ^ (2:ℕ))) + (((3:ℝ) * ν) * ((x 1) ^ (3:ℕ)))) + ((-((((2:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + (-(ν * ((x 1) ^ (2:ℕ))))))) + ((((((2:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ))) + (((((2:ℝ) * ν) * (x 1)) * (x 2)) + (-(ν * (x 1))))) + (((-(ν * ((x 2) ^ (2:ℕ)))) + (-(((2:ℝ) * ν) * (x 2)))) + (((x 1) ^ (2:ℕ)) + (-(1:ℝ)))))))) / (((x 1) + (-(x 2))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_33_sum2 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ((((((-ν) * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((ν * (x 1)) + (1:ℝ))) * ((((((ν ^ (4:ℕ)) * ((x 1) ^ (2:ℕ))) + ((-((((2:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + ((ν ^ (4:ℕ)) * ((x 2) ^ (2:ℕ))))) + ((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + ((-((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((ν ^ (3:ℕ)) * ((x 1) ^ (2:ℕ)))))) + ((((((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + ((-((((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + (-((ν ^ (3:ℕ)) * (x 1))))) + ((((ν ^ (3:ℕ)) * ((x 2) ^ (2:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ)))) + ((-((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + ((ν ^ (2:ℕ)) * ((x 2) ^ (2:ℕ))))) + (((-(ν ^ (2:ℕ))) + (((3:ℝ) * ν) * ((x 1) ^ (3:ℕ)))) + ((-((((2:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + (-(ν * ((x 1) ^ (2:ℕ))))))) + ((((((2:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ))) + (((((2:ℝ) * ν) * (x 1)) * (x 2)) + (-(ν * (x 1))))) + (((-(ν * ((x 2) ^ (2:ℕ)))) + (-(((2:ℝ) * ν) * (x 2)))) + (((x 1) ^ (2:ℕ)) + (-(1:ℝ)))))))) / (((x 1) + (-(x 2))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) + (((((ν * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((ν * (x 1)) + (1:ℝ))) * (((((ν ^ (2:ℕ)) * ((x 1) ^ (2:ℕ))) + (-((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2)))) + (((ν ^ (2:ℕ)) * ((x 2) ^ (2:ℕ))) + ((ν * ((x 1) ^ (3:ℕ))) + (-((ν * ((x 1) ^ (2:ℕ))) * (x 2)))))) + ((((((2:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ))) + ((-(ν * (x 1))) + (-(ν * (x 2))))) + (((x 1) ^ (2:ℕ)) + (((x 2) ^ (2:ℕ)) + (-(2:ℝ))))))) / (((2:ℝ) * ((x 1) + (-(x 2)))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (2:ℕ)))) = ((((((-ν) * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((ν * (x 1)) + (1:ℝ))) * (((((ν ^ (4:ℕ)) * (x 1)) + ((-((ν ^ (4:ℕ)) * (x 2))) + (((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)) + (-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2)))) + ((-(ν ^ (3:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ)))))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) + ((((3:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + (-(((2:ℝ) * ν) * (x 1))))) + (((((2:ℝ) * ν) * (x 2)) + ((3:ℝ) * ν)) + ((x 1) + (x 2)))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_33_sum3 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ((((((-ν) * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((ν * (x 1)) + (1:ℝ))) * (((((ν ^ (4:ℕ)) * (x 1)) + ((-((ν ^ (4:ℕ)) * (x 2))) + (((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)) + (-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2)))) + ((-(ν ^ (3:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ)))))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) + ((((3:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + (-(((2:ℝ) * ν) * (x 1))))) + (((((2:ℝ) * ν) * (x 2)) + ((3:ℝ) * ν)) + ((x 1) + (x 2)))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) + (0:ℝ) = ((((((-ν) * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((ν * (x 1)) + (1:ℝ))) * (((((ν ^ (4:ℕ)) * (x 1)) + ((-((ν ^ (4:ℕ)) * (x 2))) + (((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)) + (-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2)))) + ((-(ν ^ (3:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ)))))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) + ((((3:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + (-(((2:ℝ) * ν) * (x 1))))) + (((((2:ℝ) * ν) * (x 2)) + ((3:ℝ) * ν)) + ((x 1) + (x 2)))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_33_sum4 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ((((((-ν) * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((ν * (x 1)) + (1:ℝ))) * (((((ν ^ (4:ℕ)) * (x 1)) + ((-((ν ^ (4:ℕ)) * (x 2))) + (((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)) + (-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2)))) + ((-(ν ^ (3:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ)))))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) + ((((3:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + (-(((2:ℝ) * ν) * (x 1))))) + (((((2:ℝ) * ν) * (x 2)) + ((3:ℝ) * ν)) + ((x 1) + (x 2)))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) + (((((ν * ((x 1) + (-(1:ℝ)))) * ((x 1) + (1:ℝ))) * ((ν * (x 1)) + (1:ℝ))) * (((((ν ^ (4:ℕ)) * (x 1)) + ((-((ν ^ (4:ℕ)) * (x 2))) + (((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)) + (-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2)))) + ((-(ν ^ (3:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ)))))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) + ((((3:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + (-(((2:ℝ) * ν) * (x 1))))) + (((((2:ℝ) * ν) * (x 2)) + ((3:ℝ) * ν)) + ((x 1) + (x 2)))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) = (0:ℝ) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_33 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 3 3).even.value x=0 := by
  rw [ricciEvenReal_eq]
  simp only [ricciEvenReal,Fin.sum_univ_five,← add_assoc]
  rw [ricci_even_33_row0 hν hν1 hx, ricci_even_33_row1 hν hν1 hx, ricci_even_33_row2 hν hν1 hx, ricci_even_33_row3 hν hν1 hx, ricci_even_33_row4 hν hν1 hx]
  rw [ricci_even_33_sum1 hν hν1 hx, ricci_even_33_sum2 hν hν1 hx, ricci_even_33_sum3 hν hν1 hx, ricci_even_33_sum4 hν hν1 hx]

private theorem ricci_even_34 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 3 4).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_40 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 4 0).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_41 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 4 1).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_42 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 4 2).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_43 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 4 3).even.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_even_44_row0 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 4 4 0 = ((((ν * ((x 2) + (1:ℝ))) * (((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-(ν ^ (3:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) + (((3:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((3:ℝ) * ν) + ((2:ℝ) * (x 1)))))) * ((((((ν ^ (4:ℕ)) * ((x 2) ^ (2:ℕ))) + (-((ν ^ (4:ℕ)) * (x 2)))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + ((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + (-((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)))))) + (((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + (((2:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + ((-(ν ^ (3:ℕ))) + ((-((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((6:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))))))) + ((((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + (-(((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)))) + ((((3:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + ((ν ^ (2:ℕ)) + (-((((4:ℝ) * ν) * (x 1)) * (x 2)))))) + (((((4:ℝ) * ν) * (x 1)) + (ν * ((x 2) ^ (2:ℕ)))) + ((-ν) + ((-(x 2)) + (1:ℝ))))))) / (((2:ℝ) * (ν + (-(1:ℝ)))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_44_row1 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 4 4 1 = ((((-ν) * ((x 2) + (1:ℝ))) * ((((((((((ν ^ (8:ℕ)) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-(((ν ^ (8:ℕ)) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-((((2:ℝ) * (ν ^ (8:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((((2:ℝ) * (ν ^ (8:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))))) + ((((ν ^ (8:ℕ)) * ((x 2) ^ (4:ℕ))) + (-((ν ^ (8:ℕ)) * ((x 2) ^ (3:ℕ))))) + (((((5:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + ((-((((5:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + (-((((11:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))))))) + (((((((14:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((2:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-((ν ^ (7:ℕ)) * ((x 1) ^ (2:ℕ)))) + (((((4:ℝ) * (ν ^ (7:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ))) + (-((((10:ℝ) * (ν ^ (7:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ))))))) + ((((((5:ℝ) * (ν ^ (7:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (((ν ^ (7:ℕ)) * (x 1)) * (x 2))) + ((((3:ℝ) * (ν ^ (7:ℕ))) * ((x 2) ^ (4:ℕ))) + ((-((ν ^ (7:ℕ)) * ((x 2) ^ (3:ℕ)))) + (-(((2:ℝ) * (ν ^ (7:ℕ))) * ((x 2) ^ (2:ℕ))))))))) + ((((((((10:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2)) + (((10:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (5:ℕ)))) + ((-((((16:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((((36:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2))) + (-((((6:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ))))))) + ((((((61:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((12:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)))) + ((-(((11:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ)))) + (((((4:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ))) + (-((((37:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))))))) + (((((((35:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + ((((17:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((-(((3:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ)))) + (((((12:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ))) + (-((((26:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ))))))) + (((-((((13:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((((8:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * (x 2))) + ((-((ν ^ (6:ℕ)) * (x 1))) + ((((5:ℝ) * (ν ^ (6:ℕ))) * ((x 2) ^ (4:ℕ))) + ((ν ^ (6:ℕ)) * ((x 2) ^ (3:ℕ))))))))) + (((((((ν ^ (6:ℕ)) * ((x 2) ^ (2:ℕ))) + (-(((3:ℝ) * (ν ^ (6:ℕ))) * (x 2)))) + (((((4:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (6:ℕ))) * (x 2)) + (((4:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (6:ℕ))))) + (((-((((12:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (5:ℕ))) * ((x 2) ^ (2:ℕ)))) + (-((((6:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2)))) + ((((30:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (5:ℕ))) + (((((24:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((62:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2))))))) + ((((((2:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (4:ℕ))) + (-((((18:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ))))) + (((((44:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + ((-((((37:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + (-(((29:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))))))) + ((((((12:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ))) + (-((((48:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ))))) + (((((78:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (((((69:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + (-(((15:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))))))))) + ((((((((16:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ))) + (-((((42:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ))))) + ((-((((12:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((((ν ^ (5:ℕ)) * (x 1)) * (x 2)) + ((ν ^ (5:ℕ)) * (x 1))))) + (((((7:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (4:ℕ))) + (-(((6:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (3:ℕ))))) + ((-(((8:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((5:ℝ) * (ν ^ (5:ℕ))) * (x 2)) + (-((2:ℝ) * (ν ^ (5:ℕ)))))))) + ((((-((((4:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (6:ℕ))) * (x 2))) + (((12:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (6:ℕ)))) + (((((12:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (5:ℕ))) * ((x 2) ^ (2:ℕ))) + ((-((((18:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2))) + (((18:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (5:ℕ)))))) + (((-((((20:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + (-((((30:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2)))) + ((((30:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) + ((-((((18:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((((64:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))))))) + (((((((-((((62:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + (-(((40:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))))) + (((((12:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ))) + (-((((32:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))))) + ((((((61:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + ((((20:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((-(((13:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ)))) + (((((16:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ))) + (-((((40:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))))))) + (((((((14:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + ((((68:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + ((-(((14:ℝ) * (ν ^ (4:ℕ))) * (x 1))) + ((((7:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (4:ℕ))) + (-(((20:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (3:ℕ))))))) + (((-(((21:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + (-(((4:ℝ) * (ν ^ (4:ℕ))) * (x 2)))) + (((2:ℝ) * (ν ^ (4:ℕ))) + ((-((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2))) + (((22:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (5:ℕ)))))))) + ((((((((28:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((54:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2)))) + ((((6:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) + ((-((((6:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ)))) + (-((((17:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))))) + (((-((((17:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + (((16:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ)))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ))) + ((-((((13:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((((44:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))))) + (((((((6:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + (-(((49:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((((12:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ))) + ((-((((20:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((((27:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((((35:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (((14:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + ((((5:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (4:ℕ))) + ((-(((19:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (3:ℕ)))) + (-(((24:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))))))) + ((((((((6:ℝ) * (ν ^ (3:ℕ))) * (x 2)) + (-((4:ℝ) * (ν ^ (3:ℕ))))) + (((((6:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2)) + ((((10:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) + ((((19:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((-((((46:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + (-(((13:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))))) + ((-((((3:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((-(((ν ^ (2:ℕ)) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((7:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))))) + ((((((21:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ)))) + ((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((((ν ^ (2:ℕ)) * (x 1)) * ((x 2) ^ (2:ℕ))) + ((((20:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))))) + (((-(((13:ℝ) * (ν ^ (2:ℕ))) * (x 1))) + (((3:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (4:ℕ)))) + ((-(((5:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((-(((7:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + (-(((3:ℝ) * (ν ^ (2:ℕ))) * (x 2)))))))) + ((((((4:ℝ) * (ν ^ (2:ℕ))) + ((((3:ℝ) * ν) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((-(((3:ℝ) * ν) * ((x 1) ^ (3:ℕ)))) + (((((8:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((5:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2)))))) + (((-(((3:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (-((((8:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ))))) + ((-((((5:ℝ) * ν) * (x 1)) * (x 2))) + ((((13:ℝ) * ν) * (x 1)) + (ν * ((x 2) ^ (4:ℕ))))))) + ((((((2:ℝ) * ν) * ((x 2) ^ (3:ℕ))) + (-(((2:ℝ) * ν) * ((x 2) ^ (2:ℕ))))) + ((ν * (x 2)) + ((-((2:ℝ) * ν)) + (((x 1) ^ (2:ℕ)) * (x 2))))) + (((-((x 1) ^ (2:ℕ))) + ((x 2) ^ (3:ℕ))) + ((-((x 2) ^ (2:ℕ))) + ((-((2:ℝ) * (x 2))) + (2:ℝ)))))))))) / ((((2:ℝ) * (ν + (-(1:ℝ)))) * ((x 1) + (-(x 2)))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_44_row2 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 4 4 2 = (((ν * ((x 2) + (1:ℝ))) * (((((((((((2:ℝ) * (ν ^ (8:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((2:ℝ) * (ν ^ (8:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-((((4:ℝ) * (ν ^ (8:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + (((((4:ℝ) * (ν ^ (8:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (((2:ℝ) * (ν ^ (8:ℕ))) * ((x 2) ^ (4:ℕ)))))) + (((-(((2:ℝ) * (ν ^ (8:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((((9:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((((9:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((-((((19:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((((25:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))))) + ((((-((((4:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (-(((2:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((((8:ℝ) * (ν ^ (7:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ))) + ((-((((20:ℝ) * (ν ^ (7:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((((9:ℝ) * (ν ^ (7:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((((3:ℝ) * (ν ^ (7:ℕ))) * (x 1)) * (x 2)) + (((6:ℝ) * (ν ^ (7:ℕ))) * ((x 2) ^ (4:ℕ)))) + ((-(((3:ℝ) * (ν ^ (7:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((-(((3:ℝ) * (ν ^ (7:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((6:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2))))))) + (((((((6:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (5:ℕ))) + (-((((4:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ))))) + ((-((((32:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2))) + ((-((((18:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((((77:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((-((((16:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + (-(((11:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ))))) + (((((8:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ))) + ((-((((65:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((((48:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))))) + (((((((15:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + (-(((6:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((((24:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ))) + ((-((((40:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + (-((((9:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))))))) + ((((((14:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * (x 2)) + (-((ν ^ (6:ℕ)) * (x 1)))) + ((((10:ℝ) * (ν ^ (6:ℕ))) * ((x 2) ^ (4:ℕ))) + ((-((ν ^ (6:ℕ)) * ((x 2) ^ (3:ℕ)))) + (-(((2:ℝ) * (ν ^ (6:ℕ))) * ((x 2) ^ (2:ℕ)))))))))) + ((((((-(((3:ℝ) * (ν ^ (6:ℕ))) * (x 2))) + ((((4:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (6:ℕ))) * (x 2))) + ((((4:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (6:ℕ))) + ((-((((12:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (5:ℕ))) * ((x 2) ^ (2:ℕ)))) + (-((((18:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2)))))) + (((((18:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (5:ℕ))) + ((((60:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((((50:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2))) + ((-(((6:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (4:ℕ)))) + (-((((54:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ)))))))) + (((((((72:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((13:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)))) + ((-(((29:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ)))) + (((((24:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ))) + (-((((92:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ))))))) + ((((((61:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + ((((71:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((-(((16:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ)))) + (((((32:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ))) + (-((((48:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ))))))))) + (((((-((((16:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((((3:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * (x 2))) + (((ν ^ (5:ℕ)) * (x 1)) + ((((14:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (4:ℕ))) + (-(((4:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (3:ℕ))))))) + (((-(((9:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((5:ℝ) * (ν ^ (5:ℕ))) * (x 2))) + ((-((2:ℝ) * (ν ^ (5:ℕ)))) + ((-((((4:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (6:ℕ))) * (x 2))) + (((12:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (6:ℕ))))))) + (((((((12:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (5:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((30:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2)))) + ((((6:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (5:ℕ))) + (((((16:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((18:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2)))))) + (((((6:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) + (-((((54:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ))))) + (((((92:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + ((-((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + (-(((44:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))))))))))) + ((((((((((24:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ))) + (-((((76:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ))))) + (((((20:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (((((40:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + (-(((8:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))))))) + ((((((32:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ))) + (-((((42:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ))))) + ((-((((14:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + (((((58:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)) + (-(((14:ℝ) * (ν ^ (4:ℕ))) * (x 1))))))) + ((((((14:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (4:ℕ))) + (-(((8:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (3:ℕ))))) + ((-(((16:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-(((4:ℝ) * (ν ^ (4:ℕ))) * (x 2))) + ((2:ℝ) * (ν ^ (4:ℕ)))))) + (((-((((6:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2))) + (((18:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (5:ℕ)))) + (((((40:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ))) + ((-((((50:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2))) + (-(((18:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))))))))) + (((((-((((18:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ)))) + (-(((ν ^ (3:ℕ)) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((((39:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + ((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ)))))) + (((-((((41:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((((9:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((((44:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + ((-(((44:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((((24:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ))))))) + ((((-((((22:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + (-((((13:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))))) + (((((25:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + ((((14:ℝ) * (ν ^ (3:ℕ))) * (x 1)) + (((10:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (4:ℕ)))))) + (((-(((5:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (3:ℕ)))) + (-(((19:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))) + ((((6:ℝ) * (ν ^ (3:ℕ))) * (x 2)) + ((-((4:ℝ) * (ν ^ (3:ℕ)))) + ((((6:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2)))))))) + ((((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) + ((((23:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((((22:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((-(((25:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ)))) + (-((((11:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ))))))) + (((-((((22:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((37:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((20:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ))) + (-((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))))))) + ((((-((((23:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((((22:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + ((-(((13:ℝ) * (ν ^ (2:ℕ))) * (x 1))) + ((((6:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (4:ℕ))) + ((ν ^ (2:ℕ)) * ((x 2) ^ (3:ℕ)))))) + (((-(((8:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + (-(((3:ℝ) * (ν ^ (2:ℕ))) * (x 2)))) + (((4:ℝ) * (ν ^ (2:ℕ))) + (((((7:ℝ) * ν) * ((x 1) ^ (3:ℕ))) * (x 2)) + (-(((7:ℝ) * ν) * ((x 1) ^ (3:ℕ))))))))) + ((((((ν * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + ((((5:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((-(((6:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((((2:ℝ) * ν) * (x 1)) * ((x 2) ^ (3:ℕ))) + (-((((16:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ))))))) + ((((ν * (x 1)) * (x 2)) + (((13:ℝ) * ν) * (x 1))) + ((((2:ℝ) * ν) * ((x 2) ^ (4:ℕ))) + ((((4:ℝ) * ν) * ((x 2) ^ (3:ℕ))) + (-(((5:ℝ) * ν) * ((x 2) ^ (2:ℕ)))))))) + ((((ν * (x 2)) + (-((2:ℝ) * ν))) + ((((2:ℝ) * ((x 1) ^ (2:ℕ))) * (x 2)) + ((-((2:ℝ) * ((x 1) ^ (2:ℕ)))) + (-(((2:ℝ) * (x 1)) * ((x 2) ^ (2:ℕ))))))) + (((((2:ℝ) * (x 1)) * (x 2)) + ((2:ℝ) * ((x 2) ^ (3:ℕ)))) + ((-((2:ℝ) * ((x 2) ^ (2:ℕ)))) + ((-((2:ℝ) * (x 2))) + (2:ℝ)))))))))) / ((((2:ℝ) * (ν + (-(1:ℝ)))) * ((x 1) + (-(x 2)))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_44_row3 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 4 4 3 = ((((-ν) * ((x 2) + (1:ℝ))) * (((((((((ν ^ (6:ℕ)) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-(((ν ^ (6:ℕ)) * (x 1)) * (x 2)))) + ((-((ν ^ (6:ℕ)) * ((x 2) ^ (3:ℕ)))) + ((ν ^ (6:ℕ)) * ((x 2) ^ (2:ℕ))))) + ((((((5:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((5:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-((((2:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((((5:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((-((((2:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * (x 2))) + (-((ν ^ (5:ℕ)) * (x 1)))) + ((-(((3:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ))))) + (((((2:ℝ) * (ν ^ (5:ℕ))) * (x 2)) + ((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2))) + ((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) + (-((((16:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))))))) + ((((((((15:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + ((((4:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((-(((3:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ)))) + (-((((6:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))))) + ((((((10:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-(((ν ^ (4:ℕ)) * (x 1)) * (x 2)))) + ((-(((3:ℝ) * (ν ^ (4:ℕ))) * (x 1))) + (-(((4:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (3:ℕ))))))) + ((((-(((2:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((ν ^ (4:ℕ)) * (x 2))) + ((ν ^ (4:ℕ)) + (-((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2))))) + (((((6:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) + (-((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)))) + ((-(((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ)))) + ((((15:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))))))) + ((((((-((((10:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((-((((6:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((((10:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))))) + ((((((14:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)))) + ((-(((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (3:ℕ)))) + (-(((3:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))))) + ((((-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (-(ν ^ (3:ℕ)))) + ((-((((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + (((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))))) + ((((((5:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-(((13:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))))) + ((-((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((((5:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))))))) + ((((((((3:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2)) + (((10:ℝ) * (ν ^ (2:ℕ))) * (x 1))) + ((-(((3:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))) + (-(((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((-((3:ℝ) * (ν ^ (2:ℕ)))) + (-((((5:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((((5:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + ((ν * (x 1)) * ((x 2) ^ (2:ℕ)))))) + (((((((4:ℝ) * ν) * (x 1)) * (x 2)) + (-(((5:ℝ) * ν) * (x 1)))) + ((-(ν * ((x 2) ^ (3:ℕ)))) + (-(((2:ℝ) * ν) * ((x 2) ^ (2:ℕ)))))) + ((((3:ℝ) * ν) + (-((x 1) * (x 2)))) + ((x 1) + ((-((x 2) ^ (2:ℕ))) + (x 2))))))))) / (((2:ℝ) * (ν + (-(1:ℝ)))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_44_row4 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciEvenRow ν x 4 4 4 = (0:ℝ) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciEvenRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_44_sum1 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ((((ν * ((x 2) + (1:ℝ))) * (((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-(ν ^ (3:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) + (((3:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((3:ℝ) * ν) + ((2:ℝ) * (x 1)))))) * ((((((ν ^ (4:ℕ)) * ((x 2) ^ (2:ℕ))) + (-((ν ^ (4:ℕ)) * (x 2)))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + ((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + (-((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)))))) + (((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + (((2:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + ((-(ν ^ (3:ℕ))) + ((-((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((6:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))))))) + ((((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + (-(((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)))) + ((((3:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + ((ν ^ (2:ℕ)) + (-((((4:ℝ) * ν) * (x 1)) * (x 2)))))) + (((((4:ℝ) * ν) * (x 1)) + (ν * ((x 2) ^ (2:ℕ)))) + ((-ν) + ((-(x 2)) + (1:ℝ))))))) / (((2:ℝ) * (ν + (-(1:ℝ)))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) + ((((-ν) * ((x 2) + (1:ℝ))) * ((((((((((ν ^ (8:ℕ)) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-(((ν ^ (8:ℕ)) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-((((2:ℝ) * (ν ^ (8:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((((2:ℝ) * (ν ^ (8:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))))) + ((((ν ^ (8:ℕ)) * ((x 2) ^ (4:ℕ))) + (-((ν ^ (8:ℕ)) * ((x 2) ^ (3:ℕ))))) + (((((5:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + ((-((((5:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + (-((((11:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))))))) + (((((((14:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((2:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-((ν ^ (7:ℕ)) * ((x 1) ^ (2:ℕ)))) + (((((4:ℝ) * (ν ^ (7:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ))) + (-((((10:ℝ) * (ν ^ (7:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ))))))) + ((((((5:ℝ) * (ν ^ (7:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (((ν ^ (7:ℕ)) * (x 1)) * (x 2))) + ((((3:ℝ) * (ν ^ (7:ℕ))) * ((x 2) ^ (4:ℕ))) + ((-((ν ^ (7:ℕ)) * ((x 2) ^ (3:ℕ)))) + (-(((2:ℝ) * (ν ^ (7:ℕ))) * ((x 2) ^ (2:ℕ))))))))) + ((((((((10:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2)) + (((10:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (5:ℕ)))) + ((-((((16:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((((36:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2))) + (-((((6:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ))))))) + ((((((61:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((12:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)))) + ((-(((11:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ)))) + (((((4:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ))) + (-((((37:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))))))) + (((((((35:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + ((((17:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((-(((3:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ)))) + (((((12:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ))) + (-((((26:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ))))))) + (((-((((13:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((((8:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * (x 2))) + ((-((ν ^ (6:ℕ)) * (x 1))) + ((((5:ℝ) * (ν ^ (6:ℕ))) * ((x 2) ^ (4:ℕ))) + ((ν ^ (6:ℕ)) * ((x 2) ^ (3:ℕ))))))))) + (((((((ν ^ (6:ℕ)) * ((x 2) ^ (2:ℕ))) + (-(((3:ℝ) * (ν ^ (6:ℕ))) * (x 2)))) + (((((4:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (6:ℕ))) * (x 2)) + (((4:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (6:ℕ))))) + (((-((((12:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (5:ℕ))) * ((x 2) ^ (2:ℕ)))) + (-((((6:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2)))) + ((((30:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (5:ℕ))) + (((((24:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((62:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2))))))) + ((((((2:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (4:ℕ))) + (-((((18:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ))))) + (((((44:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + ((-((((37:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + (-(((29:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))))))) + ((((((12:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ))) + (-((((48:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ))))) + (((((78:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (((((69:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + (-(((15:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))))))))) + ((((((((16:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ))) + (-((((42:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ))))) + ((-((((12:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((((ν ^ (5:ℕ)) * (x 1)) * (x 2)) + ((ν ^ (5:ℕ)) * (x 1))))) + (((((7:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (4:ℕ))) + (-(((6:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (3:ℕ))))) + ((-(((8:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((5:ℝ) * (ν ^ (5:ℕ))) * (x 2)) + (-((2:ℝ) * (ν ^ (5:ℕ)))))))) + ((((-((((4:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (6:ℕ))) * (x 2))) + (((12:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (6:ℕ)))) + (((((12:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (5:ℕ))) * ((x 2) ^ (2:ℕ))) + ((-((((18:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2))) + (((18:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (5:ℕ)))))) + (((-((((20:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + (-((((30:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2)))) + ((((30:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) + ((-((((18:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((((64:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))))))) + (((((((-((((62:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + (-(((40:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))))) + (((((12:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ))) + (-((((32:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))))) + ((((((61:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + ((((20:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((-(((13:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ)))) + (((((16:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ))) + (-((((40:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))))))) + (((((((14:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + ((((68:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + ((-(((14:ℝ) * (ν ^ (4:ℕ))) * (x 1))) + ((((7:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (4:ℕ))) + (-(((20:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (3:ℕ))))))) + (((-(((21:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + (-(((4:ℝ) * (ν ^ (4:ℕ))) * (x 2)))) + (((2:ℝ) * (ν ^ (4:ℕ))) + ((-((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2))) + (((22:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (5:ℕ)))))))) + ((((((((28:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((54:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2)))) + ((((6:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) + ((-((((6:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ)))) + (-((((17:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))))) + (((-((((17:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + (((16:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ)))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ))) + ((-((((13:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((((44:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))))) + (((((((6:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + (-(((49:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((((12:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ))) + ((-((((20:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((((27:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((((35:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (((14:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + ((((5:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (4:ℕ))) + ((-(((19:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (3:ℕ)))) + (-(((24:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))))))) + ((((((((6:ℝ) * (ν ^ (3:ℕ))) * (x 2)) + (-((4:ℝ) * (ν ^ (3:ℕ))))) + (((((6:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2)) + ((((10:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) + ((((19:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((-((((46:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + (-(((13:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))))) + ((-((((3:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((-(((ν ^ (2:ℕ)) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((7:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))))) + ((((((21:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ)))) + ((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((((ν ^ (2:ℕ)) * (x 1)) * ((x 2) ^ (2:ℕ))) + ((((20:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))))) + (((-(((13:ℝ) * (ν ^ (2:ℕ))) * (x 1))) + (((3:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (4:ℕ)))) + ((-(((5:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((-(((7:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + (-(((3:ℝ) * (ν ^ (2:ℕ))) * (x 2)))))))) + ((((((4:ℝ) * (ν ^ (2:ℕ))) + ((((3:ℝ) * ν) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((-(((3:ℝ) * ν) * ((x 1) ^ (3:ℕ)))) + (((((8:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((5:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2)))))) + (((-(((3:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (-((((8:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ))))) + ((-((((5:ℝ) * ν) * (x 1)) * (x 2))) + ((((13:ℝ) * ν) * (x 1)) + (ν * ((x 2) ^ (4:ℕ))))))) + ((((((2:ℝ) * ν) * ((x 2) ^ (3:ℕ))) + (-(((2:ℝ) * ν) * ((x 2) ^ (2:ℕ))))) + ((ν * (x 2)) + ((-((2:ℝ) * ν)) + (((x 1) ^ (2:ℕ)) * (x 2))))) + (((-((x 1) ^ (2:ℕ))) + ((x 2) ^ (3:ℕ))) + ((-((x 2) ^ (2:ℕ))) + ((-((2:ℝ) * (x 2))) + (2:ℝ)))))))))) / ((((2:ℝ) * (ν + (-(1:ℝ)))) * ((x 1) + (-(x 2)))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) = (((ν * ((x 2) + (1:ℝ))) * ((((((((((-(ν ^ (8:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (((ν ^ (8:ℕ)) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((((2:ℝ) * (ν ^ (8:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ))) + (-((((2:ℝ) * (ν ^ (8:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + (((-((ν ^ (8:ℕ)) * ((x 2) ^ (4:ℕ)))) + ((ν ^ (8:ℕ)) * ((x 2) ^ (3:ℕ)))) + ((-((((2:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((((2:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + ((((8:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ))))))) + ((((-((((11:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((2:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((ν ^ (7:ℕ)) * ((x 1) ^ (2:ℕ))) + ((-((((4:ℝ) * (ν ^ (7:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ)))) + ((((10:ℝ) * (ν ^ (7:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))))) + (((-((((6:ℝ) * (ν ^ (7:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + (-(((3:ℝ) * (ν ^ (7:ℕ))) * ((x 2) ^ (4:ℕ))))) + ((((2:ℝ) * (ν ^ (7:ℕ))) * ((x 2) ^ (3:ℕ))) + (((ν ^ (7:ℕ)) * ((x 2) ^ (2:ℕ))) + (-((((4:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2)))))))) + (((((-(((4:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (5:ℕ)))) + ((((12:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((((4:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2)) + ((((4:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ))))) + (((-((((26:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((16:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((((6:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ))) + ((-((((4:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ)))) + ((((28:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ))))))) + ((((-((((35:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + (-((((8:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((((3:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-((((12:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ)))) + ((((22:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))))) + ((((((6:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((10:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * (x 2)))) + ((((2:ℝ) * (ν ^ (6:ℕ))) * (x 1)) + ((-(((5:ℝ) * (ν ^ (6:ℕ))) * ((x 2) ^ (4:ℕ)))) + (((2:ℝ) * (ν ^ (6:ℕ))) * ((x 2) ^ (3:ℕ))))))))) + (((((((ν ^ (6:ℕ)) * ((x 2) ^ (2:ℕ))) + (((2:ℝ) * (ν ^ (6:ℕ))) * (x 2))) + (((((8:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (5:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((20:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2))))) + (((-(((12:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (5:ℕ)))) + ((((4:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((((44:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2)) + ((-(((8:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (4:ℕ)))) + ((((12:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ))))))) + ((((-((((32:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((10:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((((26:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) + ((-((((12:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ)))) + ((((36:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))))) + (((-((((33:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + (-((((54:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((((15:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-((((16:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ)))) + ((((30:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))))))) + (((((-((((4:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * (x 2))) + (-(((2:ℝ) * (ν ^ (5:ℕ))) * (x 1)))) + ((-(((7:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (4:ℕ)))) + (((6:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (3:ℕ))))) + (((((11:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (2:ℕ))) + (-(((4:ℝ) * (ν ^ (5:ℕ))) * (x 2)))) + (((2:ℝ) * (ν ^ (5:ℕ))) + ((-((((8:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (5:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((4:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2)))))) + ((((-(((20:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (5:ℕ)))) + ((((28:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((((12:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2))) + ((((8:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) + ((((12:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ)))))) + (((-((((8:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((20:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((((24:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) + ((-((((12:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ)))) + ((((20:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))))))))) + (((((((-((((43:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + (-((((26:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((((13:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) + (-((((16:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ)))))) + ((((((26:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ))) + ((((16:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((-((((62:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + ((((12:ℝ) * (ν ^ (4:ℕ))) * (x 1)) + (-(((7:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (4:ℕ)))))))) + ((((((12:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (3:ℕ))) + (((15:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((6:ℝ) * (ν ^ (4:ℕ))) * (x 2)) + ((-((2:ℝ) * (ν ^ (4:ℕ)))) + (-((((12:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2)))))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (5:ℕ))) + (-((((12:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((((20:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2)) + ((-(((16:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ)))) + ((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ)))))))) + ((((((((34:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((14:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)))) + ((((24:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ)))))) + ((((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ))) + ((((7:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((((54:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((31:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + (-((((12:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ)))))))) + (((((((10:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ))) + (-((((10:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))))) + ((-((((16:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + ((-(((12:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + (-(((5:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (4:ℕ))))))) + (((((10:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (3:ℕ))) + (((23:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-(((8:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (((4:ℝ) * (ν ^ (3:ℕ))) + (-((((24:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2))))))))) + ((((((((16:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((((12:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))))) + ((((((15:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((12:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-(((3:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ)))) + (-((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))))))) + (((((((18:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((38:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2)))) + ((((10:ℝ) * (ν ^ (2:ℕ))) * (x 1)) + ((-(((3:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (4:ℕ)))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))))) + (((((7:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (((6:ℝ) * (ν ^ (2:ℕ))) * (x 2))) + ((-((4:ℝ) * (ν ^ (2:ℕ)))) + ((-((((14:ℝ) * ν) * ((x 1) ^ (3:ℕ))) * (x 2))) + (((14:ℝ) * ν) * ((x 1) ^ (3:ℕ)))))))) + ((((((((5:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((6:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((ν * ((x 1) ^ (2:ℕ))) + ((-((((2:ℝ) * ν) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((((8:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((((4:ℝ) * ν) * (x 1)) * (x 2)) + (-(((10:ℝ) * ν) * (x 1)))) + ((-(ν * ((x 2) ^ (4:ℕ)))) + ((-(((2:ℝ) * ν) * ((x 2) ^ (3:ℕ)))) + (((5:ℝ) * ν) * ((x 2) ^ (2:ℕ))))))) + ((((-(((4:ℝ) * ν) * (x 2))) + ((2:ℝ) * ν)) + ((-(((3:ℝ) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((3:ℝ) * ((x 1) ^ (2:ℕ))) + (((2:ℝ) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + (((-(((2:ℝ) * (x 1)) * (x 2))) + (-((x 2) ^ (3:ℕ)))) + (((x 2) ^ (2:ℕ)) + (((2:ℝ) * (x 2)) + (-(2:ℝ))))))))))) / ((((2:ℝ) * (ν + (-(1:ℝ)))) * ((x 1) + (-(x 2)))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_44_sum2 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (((ν * ((x 2) + (1:ℝ))) * ((((((((((-(ν ^ (8:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (((ν ^ (8:ℕ)) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((((2:ℝ) * (ν ^ (8:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ))) + (-((((2:ℝ) * (ν ^ (8:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + (((-((ν ^ (8:ℕ)) * ((x 2) ^ (4:ℕ)))) + ((ν ^ (8:ℕ)) * ((x 2) ^ (3:ℕ)))) + ((-((((2:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((((2:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + ((((8:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ))))))) + ((((-((((11:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((2:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((ν ^ (7:ℕ)) * ((x 1) ^ (2:ℕ))) + ((-((((4:ℝ) * (ν ^ (7:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ)))) + ((((10:ℝ) * (ν ^ (7:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))))) + (((-((((6:ℝ) * (ν ^ (7:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + (-(((3:ℝ) * (ν ^ (7:ℕ))) * ((x 2) ^ (4:ℕ))))) + ((((2:ℝ) * (ν ^ (7:ℕ))) * ((x 2) ^ (3:ℕ))) + (((ν ^ (7:ℕ)) * ((x 2) ^ (2:ℕ))) + (-((((4:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2)))))))) + (((((-(((4:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (5:ℕ)))) + ((((12:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((((4:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2)) + ((((4:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ))))) + (((-((((26:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((16:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((((6:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ))) + ((-((((4:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ)))) + ((((28:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ))))))) + ((((-((((35:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + (-((((8:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((((3:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-((((12:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ)))) + ((((22:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))))) + ((((((6:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((10:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * (x 2)))) + ((((2:ℝ) * (ν ^ (6:ℕ))) * (x 1)) + ((-(((5:ℝ) * (ν ^ (6:ℕ))) * ((x 2) ^ (4:ℕ)))) + (((2:ℝ) * (ν ^ (6:ℕ))) * ((x 2) ^ (3:ℕ))))))))) + (((((((ν ^ (6:ℕ)) * ((x 2) ^ (2:ℕ))) + (((2:ℝ) * (ν ^ (6:ℕ))) * (x 2))) + (((((8:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (5:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((20:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2))))) + (((-(((12:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (5:ℕ)))) + ((((4:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((((44:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2)) + ((-(((8:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (4:ℕ)))) + ((((12:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ))))))) + ((((-((((32:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((10:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((((26:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) + ((-((((12:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ)))) + ((((36:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))))) + (((-((((33:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + (-((((54:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((((15:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-((((16:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ)))) + ((((30:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))))))) + (((((-((((4:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * (x 2))) + (-(((2:ℝ) * (ν ^ (5:ℕ))) * (x 1)))) + ((-(((7:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (4:ℕ)))) + (((6:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (3:ℕ))))) + (((((11:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (2:ℕ))) + (-(((4:ℝ) * (ν ^ (5:ℕ))) * (x 2)))) + (((2:ℝ) * (ν ^ (5:ℕ))) + ((-((((8:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (5:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((4:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2)))))) + ((((-(((20:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (5:ℕ)))) + ((((28:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((((12:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2))) + ((((8:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) + ((((12:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ)))))) + (((-((((8:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((20:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((((24:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) + ((-((((12:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ)))) + ((((20:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))))))))) + (((((((-((((43:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + (-((((26:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((((13:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) + (-((((16:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ)))))) + ((((((26:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ))) + ((((16:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((-((((62:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + ((((12:ℝ) * (ν ^ (4:ℕ))) * (x 1)) + (-(((7:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (4:ℕ)))))))) + ((((((12:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (3:ℕ))) + (((15:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((6:ℝ) * (ν ^ (4:ℕ))) * (x 2)) + ((-((2:ℝ) * (ν ^ (4:ℕ)))) + (-((((12:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2)))))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (5:ℕ))) + (-((((12:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((((20:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2)) + ((-(((16:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ)))) + ((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ)))))))) + ((((((((34:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((14:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)))) + ((((24:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ)))))) + ((((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ))) + ((((7:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((((54:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((31:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + (-((((12:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ)))))))) + (((((((10:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ))) + (-((((10:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))))) + ((-((((16:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + ((-(((12:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + (-(((5:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (4:ℕ))))))) + (((((10:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (3:ℕ))) + (((23:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-(((8:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (((4:ℝ) * (ν ^ (3:ℕ))) + (-((((24:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2))))))))) + ((((((((16:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((((12:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))))) + ((((((15:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((12:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-(((3:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ)))) + (-((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))))))) + (((((((18:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((38:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2)))) + ((((10:ℝ) * (ν ^ (2:ℕ))) * (x 1)) + ((-(((3:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (4:ℕ)))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))))) + (((((7:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (((6:ℝ) * (ν ^ (2:ℕ))) * (x 2))) + ((-((4:ℝ) * (ν ^ (2:ℕ)))) + ((-((((14:ℝ) * ν) * ((x 1) ^ (3:ℕ))) * (x 2))) + (((14:ℝ) * ν) * ((x 1) ^ (3:ℕ)))))))) + ((((((((5:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((6:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((ν * ((x 1) ^ (2:ℕ))) + ((-((((2:ℝ) * ν) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((((8:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((((4:ℝ) * ν) * (x 1)) * (x 2)) + (-(((10:ℝ) * ν) * (x 1)))) + ((-(ν * ((x 2) ^ (4:ℕ)))) + ((-(((2:ℝ) * ν) * ((x 2) ^ (3:ℕ)))) + (((5:ℝ) * ν) * ((x 2) ^ (2:ℕ))))))) + ((((-(((4:ℝ) * ν) * (x 2))) + ((2:ℝ) * ν)) + ((-(((3:ℝ) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((3:ℝ) * ((x 1) ^ (2:ℕ))) + (((2:ℝ) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + (((-(((2:ℝ) * (x 1)) * (x 2))) + (-((x 2) ^ (3:ℕ)))) + (((x 2) ^ (2:ℕ)) + (((2:ℝ) * (x 2)) + (-(2:ℝ))))))))))) / ((((2:ℝ) * (ν + (-(1:ℝ)))) * ((x 1) + (-(x 2)))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) + (((ν * ((x 2) + (1:ℝ))) * (((((((((((2:ℝ) * (ν ^ (8:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((2:ℝ) * (ν ^ (8:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-((((4:ℝ) * (ν ^ (8:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + (((((4:ℝ) * (ν ^ (8:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (((2:ℝ) * (ν ^ (8:ℕ))) * ((x 2) ^ (4:ℕ)))))) + (((-(((2:ℝ) * (ν ^ (8:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((((9:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((((9:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((-((((19:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((((25:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))))) + ((((-((((4:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (-(((2:ℝ) * (ν ^ (7:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((((8:ℝ) * (ν ^ (7:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ))) + ((-((((20:ℝ) * (ν ^ (7:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((((9:ℝ) * (ν ^ (7:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((((3:ℝ) * (ν ^ (7:ℕ))) * (x 1)) * (x 2)) + (((6:ℝ) * (ν ^ (7:ℕ))) * ((x 2) ^ (4:ℕ)))) + ((-(((3:ℝ) * (ν ^ (7:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((-(((3:ℝ) * (ν ^ (7:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((6:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2))))))) + (((((((6:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (5:ℕ))) + (-((((4:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ))))) + ((-((((32:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2))) + ((-((((18:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((((77:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((-((((16:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + (-(((11:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (3:ℕ))))) + (((((8:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ))) + ((-((((65:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((((48:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))))) + (((((((15:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + (-(((6:ℝ) * (ν ^ (6:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((((24:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ))) + ((-((((40:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + (-((((9:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))))))) + ((((((14:ℝ) * (ν ^ (6:ℕ))) * (x 1)) * (x 2)) + (-((ν ^ (6:ℕ)) * (x 1)))) + ((((10:ℝ) * (ν ^ (6:ℕ))) * ((x 2) ^ (4:ℕ))) + ((-((ν ^ (6:ℕ)) * ((x 2) ^ (3:ℕ)))) + (-(((2:ℝ) * (ν ^ (6:ℕ))) * ((x 2) ^ (2:ℕ)))))))))) + ((((((-(((3:ℝ) * (ν ^ (6:ℕ))) * (x 2))) + ((((4:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (6:ℕ))) * (x 2))) + ((((4:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (6:ℕ))) + ((-((((12:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (5:ℕ))) * ((x 2) ^ (2:ℕ)))) + (-((((18:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2)))))) + (((((18:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (5:ℕ))) + ((((60:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((((50:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2))) + ((-(((6:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (4:ℕ)))) + (-((((54:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ)))))))) + (((((((72:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((13:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)))) + ((-(((29:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (3:ℕ)))) + (((((24:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ))) + (-((((92:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ))))))) + ((((((61:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + ((((71:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((-(((16:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ)))) + (((((32:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ))) + (-((((48:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ))))))))) + (((((-((((16:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((((3:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * (x 2))) + (((ν ^ (5:ℕ)) * (x 1)) + ((((14:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (4:ℕ))) + (-(((4:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (3:ℕ))))))) + (((-(((9:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((5:ℝ) * (ν ^ (5:ℕ))) * (x 2))) + ((-((2:ℝ) * (ν ^ (5:ℕ)))) + ((-((((4:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (6:ℕ))) * (x 2))) + (((12:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (6:ℕ))))))) + (((((((12:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (5:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((30:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2)))) + ((((6:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (5:ℕ))) + (((((16:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((18:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2)))))) + (((((6:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) + (-((((54:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ))))) + (((((92:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + ((-((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + (-(((44:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))))))))))) + ((((((((((24:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ))) + (-((((76:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ))))) + (((((20:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (((((40:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + (-(((8:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))))))) + ((((((32:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ))) + (-((((42:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ))))) + ((-((((14:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + (((((58:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)) + (-(((14:ℝ) * (ν ^ (4:ℕ))) * (x 1))))))) + ((((((14:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (4:ℕ))) + (-(((8:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (3:ℕ))))) + ((-(((16:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-(((4:ℝ) * (ν ^ (4:ℕ))) * (x 2))) + ((2:ℝ) * (ν ^ (4:ℕ)))))) + (((-((((6:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (5:ℕ))) * (x 2))) + (((18:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (5:ℕ)))) + (((((40:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) * ((x 2) ^ (2:ℕ))) + ((-((((50:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2))) + (-(((18:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))))))))) + (((((-((((18:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (3:ℕ)))) + (-(((ν ^ (3:ℕ)) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((((39:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + ((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (4:ℕ)))))) + (((-((((41:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((((9:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((((44:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + ((-(((44:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((((24:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ))))))) + ((((-((((22:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + (-((((13:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))))) + (((((25:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + ((((14:ℝ) * (ν ^ (3:ℕ))) * (x 1)) + (((10:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (4:ℕ)))))) + (((-(((5:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (3:ℕ)))) + (-(((19:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))) + ((((6:ℝ) * (ν ^ (3:ℕ))) * (x 2)) + ((-((4:ℝ) * (ν ^ (3:ℕ)))) + ((((6:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2)))))))) + ((((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (4:ℕ))) + ((((23:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((((22:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((-(((25:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ)))) + (-((((11:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (3:ℕ))))))) + (((-((((22:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((((37:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((20:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + (((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (4:ℕ))) + (-((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))))))) + ((((-((((23:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((((22:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + ((-(((13:ℝ) * (ν ^ (2:ℕ))) * (x 1))) + ((((6:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (4:ℕ))) + ((ν ^ (2:ℕ)) * ((x 2) ^ (3:ℕ)))))) + (((-(((8:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + (-(((3:ℝ) * (ν ^ (2:ℕ))) * (x 2)))) + (((4:ℝ) * (ν ^ (2:ℕ))) + (((((7:ℝ) * ν) * ((x 1) ^ (3:ℕ))) * (x 2)) + (-(((7:ℝ) * ν) * ((x 1) ^ (3:ℕ))))))))) + ((((((ν * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + ((((5:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((-(((6:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((((2:ℝ) * ν) * (x 1)) * ((x 2) ^ (3:ℕ))) + (-((((16:ℝ) * ν) * (x 1)) * ((x 2) ^ (2:ℕ))))))) + ((((ν * (x 1)) * (x 2)) + (((13:ℝ) * ν) * (x 1))) + ((((2:ℝ) * ν) * ((x 2) ^ (4:ℕ))) + ((((4:ℝ) * ν) * ((x 2) ^ (3:ℕ))) + (-(((5:ℝ) * ν) * ((x 2) ^ (2:ℕ)))))))) + ((((ν * (x 2)) + (-((2:ℝ) * ν))) + ((((2:ℝ) * ((x 1) ^ (2:ℕ))) * (x 2)) + ((-((2:ℝ) * ((x 1) ^ (2:ℕ)))) + (-(((2:ℝ) * (x 1)) * ((x 2) ^ (2:ℕ))))))) + (((((2:ℝ) * (x 1)) * (x 2)) + ((2:ℝ) * ((x 2) ^ (3:ℕ)))) + ((-((2:ℝ) * ((x 2) ^ (2:ℕ)))) + ((-((2:ℝ) * (x 2))) + (2:ℝ)))))))))) / ((((2:ℝ) * (ν + (-(1:ℝ)))) * ((x 1) + (-(x 2)))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) = (((ν * ((x 2) + (1:ℝ))) * (((((((((ν ^ (6:ℕ)) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-(((ν ^ (6:ℕ)) * (x 1)) * (x 2)))) + ((-((ν ^ (6:ℕ)) * ((x 2) ^ (3:ℕ)))) + ((ν ^ (6:ℕ)) * ((x 2) ^ (2:ℕ))))) + ((((((5:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((5:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-((((2:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((((5:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((-((((2:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * (x 2))) + (-((ν ^ (5:ℕ)) * (x 1)))) + ((-(((3:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ))))) + (((((2:ℝ) * (ν ^ (5:ℕ))) * (x 2)) + ((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2))) + ((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) + (-((((16:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))))))) + ((((((((15:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + ((((4:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((-(((3:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ)))) + (-((((6:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))))) + ((((((10:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-(((ν ^ (4:ℕ)) * (x 1)) * (x 2)))) + ((-(((3:ℝ) * (ν ^ (4:ℕ))) * (x 1))) + (-(((4:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (3:ℕ))))))) + ((((-(((2:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((ν ^ (4:ℕ)) * (x 2))) + ((ν ^ (4:ℕ)) + (-((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2))))) + (((((6:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) + (-((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)))) + ((-(((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ)))) + ((((15:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))))))) + ((((((-((((10:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((-((((6:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((((10:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))))) + ((((((14:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)))) + ((-(((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (3:ℕ)))) + (-(((3:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))))) + ((((-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (-(ν ^ (3:ℕ)))) + ((-((((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + (((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))))) + ((((((5:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-(((13:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))))) + ((-((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((((5:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))))))) + ((((((((3:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2)) + (((10:ℝ) * (ν ^ (2:ℕ))) * (x 1))) + ((-(((3:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))) + (-(((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((-((3:ℝ) * (ν ^ (2:ℕ)))) + (-((((5:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((((5:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + ((ν * (x 1)) * ((x 2) ^ (2:ℕ)))))) + (((((((4:ℝ) * ν) * (x 1)) * (x 2)) + (-(((5:ℝ) * ν) * (x 1)))) + ((-(ν * ((x 2) ^ (3:ℕ)))) + (-(((2:ℝ) * ν) * ((x 2) ^ (2:ℕ)))))) + ((((3:ℝ) * ν) + (-((x 1) * (x 2)))) + ((x 1) + ((-((x 2) ^ (2:ℕ))) + (x 2))))))))) / (((2:ℝ) * (ν + (-(1:ℝ)))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_44_sum3 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (((ν * ((x 2) + (1:ℝ))) * (((((((((ν ^ (6:ℕ)) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-(((ν ^ (6:ℕ)) * (x 1)) * (x 2)))) + ((-((ν ^ (6:ℕ)) * ((x 2) ^ (3:ℕ)))) + ((ν ^ (6:ℕ)) * ((x 2) ^ (2:ℕ))))) + ((((((5:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((5:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-((((2:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((((5:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((-((((2:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * (x 2))) + (-((ν ^ (5:ℕ)) * (x 1)))) + ((-(((3:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ))))) + (((((2:ℝ) * (ν ^ (5:ℕ))) * (x 2)) + ((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2))) + ((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) + (-((((16:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))))))) + ((((((((15:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + ((((4:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((-(((3:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ)))) + (-((((6:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))))) + ((((((10:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-(((ν ^ (4:ℕ)) * (x 1)) * (x 2)))) + ((-(((3:ℝ) * (ν ^ (4:ℕ))) * (x 1))) + (-(((4:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (3:ℕ))))))) + ((((-(((2:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((ν ^ (4:ℕ)) * (x 2))) + ((ν ^ (4:ℕ)) + (-((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2))))) + (((((6:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) + (-((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)))) + ((-(((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ)))) + ((((15:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))))))) + ((((((-((((10:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((-((((6:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((((10:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))))) + ((((((14:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)))) + ((-(((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (3:ℕ)))) + (-(((3:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))))) + ((((-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (-(ν ^ (3:ℕ)))) + ((-((((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + (((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))))) + ((((((5:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-(((13:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))))) + ((-((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((((5:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))))))) + ((((((((3:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2)) + (((10:ℝ) * (ν ^ (2:ℕ))) * (x 1))) + ((-(((3:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))) + (-(((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((-((3:ℝ) * (ν ^ (2:ℕ)))) + (-((((5:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((((5:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + ((ν * (x 1)) * ((x 2) ^ (2:ℕ)))))) + (((((((4:ℝ) * ν) * (x 1)) * (x 2)) + (-(((5:ℝ) * ν) * (x 1)))) + ((-(ν * ((x 2) ^ (3:ℕ)))) + (-(((2:ℝ) * ν) * ((x 2) ^ (2:ℕ)))))) + ((((3:ℝ) * ν) + (-((x 1) * (x 2)))) + ((x 1) + ((-((x 2) ^ (2:ℕ))) + (x 2))))))))) / (((2:ℝ) * (ν + (-(1:ℝ)))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) + ((((-ν) * ((x 2) + (1:ℝ))) * (((((((((ν ^ (6:ℕ)) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-(((ν ^ (6:ℕ)) * (x 1)) * (x 2)))) + ((-((ν ^ (6:ℕ)) * ((x 2) ^ (3:ℕ)))) + ((ν ^ (6:ℕ)) * ((x 2) ^ (2:ℕ))))) + ((((((5:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-((((5:ℝ) * (ν ^ (5:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((-((((2:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((((5:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((-((((2:ℝ) * (ν ^ (5:ℕ))) * (x 1)) * (x 2))) + (-((ν ^ (5:ℕ)) * (x 1)))) + ((-(((3:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (3:ℕ)))) + ((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ))))) + (((((2:ℝ) * (ν ^ (5:ℕ))) * (x 2)) + ((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2))) + ((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (4:ℕ))) + (-((((16:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))))))) + ((((((((15:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + ((((4:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((-(((3:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ)))) + (-((((6:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))))) + ((((((10:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-(((ν ^ (4:ℕ)) * (x 1)) * (x 2)))) + ((-(((3:ℝ) * (ν ^ (4:ℕ))) * (x 1))) + (-(((4:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (3:ℕ))))))) + ((((-(((2:ℝ) * (ν ^ (4:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((ν ^ (4:ℕ)) * (x 2))) + ((ν ^ (4:ℕ)) + (-((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) * (x 2))))) + (((((6:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ))) + (-((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)))) + ((-(((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ)))) + ((((15:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))))))) + ((((((-((((10:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((-((((6:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((((10:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))))) + ((((((14:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 1)))) + ((-(((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (3:ℕ)))) + (-(((3:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))))))) + ((((-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (-(ν ^ (3:ℕ)))) + ((-((((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + (((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))))) + ((((((5:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))) + (-(((13:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))))) + ((-((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (3:ℕ)))) + ((((5:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))))))) + ((((((((3:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2)) + (((10:ℝ) * (ν ^ (2:ℕ))) * (x 1))) + ((-(((3:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (3:ℕ)))) + (-(((2:ℝ) * (ν ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))))) + (((-((3:ℝ) * (ν ^ (2:ℕ)))) + (-((((5:ℝ) * ν) * ((x 1) ^ (2:ℕ))) * (x 2)))) + ((((5:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + ((ν * (x 1)) * ((x 2) ^ (2:ℕ)))))) + (((((((4:ℝ) * ν) * (x 1)) * (x 2)) + (-(((5:ℝ) * ν) * (x 1)))) + ((-(ν * ((x 2) ^ (3:ℕ)))) + (-(((2:ℝ) * ν) * ((x 2) ^ (2:ℕ)))))) + ((((3:ℝ) * ν) + (-((x 1) * (x 2)))) + ((x 1) + ((-((x 2) ^ (2:ℕ))) + (x 2))))))))) / (((2:ℝ) * (ν + (-(1:ℝ)))) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) = (0:ℝ) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_44_sum4 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (0:ℝ) + (0:ℝ) = (0:ℝ) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_even_44 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 4 4).even.value x=0 := by
  rw [ricciEvenReal_eq]
  simp only [ricciEvenReal,Fin.sum_univ_five,← add_assoc]
  rw [ricci_even_44_row0 hν hν1 hx, ricci_even_44_row1 hν hν1 hx, ricci_even_44_row2 hν hν1 hx, ricci_even_44_row3 hν hν1 hx, ricci_even_44_row4 hν hν1 hx]
  rw [ricci_even_44_sum1 hν hν1 hx, ricci_even_44_sum2 hν hν1 hx, ricci_even_44_sum3 hν hν1 hx, ricci_even_44_sum4 hν hν1 hx]

private theorem ricci_even_row_0 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : (reducedRicci ν 0 j).even.value x=0 := by
  fin_cases j
  · exact ricci_even_00 hν hν1 hx
  · exact ricci_even_01 hν hν1 hx
  · exact ricci_even_02 hν hν1 hx
  · exact ricci_even_03 hν hν1 hx
  · exact ricci_even_04 hν hν1 hx

private theorem ricci_even_row_1 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : (reducedRicci ν 1 j).even.value x=0 := by
  fin_cases j
  · exact ricci_even_10 hν hν1 hx
  · exact ricci_even_11 hν hν1 hx
  · exact ricci_even_12 hν hν1 hx
  · exact ricci_even_13 hν hν1 hx
  · exact ricci_even_14 hν hν1 hx

private theorem ricci_even_row_2 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : (reducedRicci ν 2 j).even.value x=0 := by
  fin_cases j
  · exact ricci_even_20 hν hν1 hx
  · exact ricci_even_21 hν hν1 hx
  · exact ricci_even_22 hν hν1 hx
  · exact ricci_even_23 hν hν1 hx
  · exact ricci_even_24 hν hν1 hx

private theorem ricci_even_row_3 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : (reducedRicci ν 3 j).even.value x=0 := by
  fin_cases j
  · exact ricci_even_30 hν hν1 hx
  · exact ricci_even_31 hν hν1 hx
  · exact ricci_even_32 hν hν1 hx
  · exact ricci_even_33 hν hν1 hx
  · exact ricci_even_34 hν hν1 hx

private theorem ricci_even_row_4 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : (reducedRicci ν 4 j).even.value x=0 := by
  fin_cases j
  · exact ricci_even_40 hν hν1 hx
  · exact ricci_even_41 hν hν1 hx
  · exact ricci_even_42 hν hν1 hx
  · exact ricci_even_43 hν hν1 hx
  · exact ricci_even_44 hν hν1 hx

theorem reducedRicci_even_zero {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (i j : I) : (reducedRicci ν i j).even.value x=0 := by
  fin_cases i
  · exact ricci_even_row_0 hν hν1 hx j
  · exact ricci_even_row_1 hν hν1 hx j
  · exact ricci_even_row_2 hν hν1 hx j
  · exact ricci_even_row_3 hν hν1 hx j
  · exact ricci_even_row_4 hν hν1 hx j

private theorem ricci_odd_00 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 0 0).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_01 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 0 1).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_02 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 0 2).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_03 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 0 3).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_04_row0 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciOddRow ν x 0 4 0 = (((((((-ν) * (ν + (-(1:ℝ)))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * (((x 1) + (-(x 2))) ^ (2:ℕ))) * ((x 2) + (1:ℝ))) * (((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-(ν ^ (3:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) + (((3:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((3:ℝ) * ν) + ((2:ℝ) * (x 1)))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciOddRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_odd_04_row1 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciOddRow ν x 0 4 1 = ((((((ν + (-(1:ℝ))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((x 2) + (1:ℝ))) * (((((((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ))) + (-((ν ^ (5:ℕ)) * (x 2)))) + ((((5:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((3:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))))) + ((((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)))) + ((-(((3:ℝ) * (ν ^ (4:ℕ))) * (x 1))) + (((2:ℝ) * (ν ^ (4:ℕ))) * (x 2))))) + ((((-(ν ^ (4:ℕ))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ)))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + ((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((-((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((6:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((-((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + ((-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))))) + (((((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (-((2:ℝ) * (ν ^ (3:ℕ))))) + ((((5:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) + ((((5:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + (((-(((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + (((ν ^ (2:ℕ)) * (x 1)) + (-(((5:ℝ) * (ν ^ (2:ℕ))) * (x 2))))))) + ((((-((2:ℝ) * (ν ^ (2:ℕ)))) + (((4:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((((2:ℝ) * ν) * (x 1)) * (x 2)) + (-(((4:ℝ) * ν) * (x 1))))) + (((ν * ((x 2) ^ (2:ℕ))) + (-(ν * (x 2)))) + ((-((2:ℝ) * ν)) + ((x 2) + (-(1:ℝ))))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciOddRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_odd_04_row2 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciOddRow ν x 0 4 2 = ((((((-(ν + (-(1:ℝ)))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((x 2) + (1:ℝ))) * ((((((((2:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (2:ℕ))) + (-(((2:ℝ) * (ν ^ (5:ℕ))) * (x 2)))) + ((((3:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((3:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))))) + ((((((8:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((8:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)))) + ((-((ν ^ (4:ℕ)) * (x 1))) + (((3:ℝ) * (ν ^ (4:ℕ))) * (x 2))))) + ((((-((2:ℝ) * (ν ^ (4:ℕ)))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ)))) + ((-((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((-((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-(((8:ℝ) * (ν ^ (3:ℕ))) * (x 1))))))) + (((((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + (-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 2)))) + ((((3:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) + ((((5:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + (((-(((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((-((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + (((3:ℝ) * (ν ^ (2:ℕ))) * (x 1))))) + (((((ν ^ (2:ℕ)) * (x 2)) + (-((4:ℝ) * (ν ^ (2:ℕ))))) + ((((2:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + ((((6:ℝ) * ν) * (x 1)) * (x 2)))) + (((-(((8:ℝ) * ν) * (x 1))) + (((2:ℝ) * ν) * ((x 2) ^ (2:ℕ)))) + ((-(((2:ℝ) * ν) * (x 2))) + (((2:ℝ) * (x 2)) + (-(2:ℝ))))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciOddRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_odd_04_row3 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciOddRow ν x 0 4 3 = ((((((ν + (-(1:ℝ))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((x 2) + (1:ℝ))) * (((((ν ^ (3:ℕ)) * ((x 2) ^ (2:ℕ))) + ((-((ν ^ (3:ℕ)) * (x 2))) + ((ν ^ (2:ℕ)) * ((x 1) ^ (3:ℕ))))) + (((-((((3:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((-((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + ((ν ^ (2:ℕ)) * (x 1))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * (x 2)) + (-(ν ^ (2:ℕ)))) + ((-(((2:ℝ) * ν) * (x 1))) + (ν * ((x 2) ^ (2:ℕ))))) + (((-(ν * (x 2))) + ((2:ℝ) * ν)) + ((x 2) + (-(1:ℝ))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciOddRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_odd_04_row4 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciOddRow ν x 0 4 4 = (0:ℝ) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciOddRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_odd_04_sum1 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (((((((-ν) * (ν + (-(1:ℝ)))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * (((x 1) + (-(x 2))) ^ (2:ℕ))) * ((x 2) + (1:ℝ))) * (((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-(ν ^ (3:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) + (((3:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((3:ℝ) * ν) + ((2:ℝ) * (x 1)))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) + ((((((ν + (-(1:ℝ))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((x 2) + (1:ℝ))) * (((((((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ))) + (-((ν ^ (5:ℕ)) * (x 2)))) + ((((5:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((3:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))))) + ((((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)))) + ((-(((3:ℝ) * (ν ^ (4:ℕ))) * (x 1))) + (((2:ℝ) * (ν ^ (4:ℕ))) * (x 2))))) + ((((-(ν ^ (4:ℕ))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ)))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + ((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((-((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((6:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((-((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + ((-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))))) + (((((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (-((2:ℝ) * (ν ^ (3:ℕ))))) + ((((5:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) + ((((5:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + (((-(((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + (((ν ^ (2:ℕ)) * (x 1)) + (-(((5:ℝ) * (ν ^ (2:ℕ))) * (x 2))))))) + ((((-((2:ℝ) * (ν ^ (2:ℕ)))) + (((4:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((((2:ℝ) * ν) * (x 1)) * (x 2)) + (-(((4:ℝ) * ν) * (x 1))))) + (((ν * ((x 2) ^ (2:ℕ))) + (-(ν * (x 2)))) + ((-((2:ℝ) * ν)) + ((x 2) + (-(1:ℝ))))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) = ((((((ν + (-(1:ℝ))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((x 2) + (1:ℝ))) * (((((((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ))) + (-((ν ^ (5:ℕ)) * (x 2)))) + ((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) + ((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))))) + (((-((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + (-(((2:ℝ) * (ν ^ (4:ℕ))) * (x 1)))) + (((ν ^ (4:ℕ)) * (x 2)) + (-(ν ^ (4:ℕ)))))) + (((((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + ((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (-((2:ℝ) * (ν ^ (3:ℕ)))))))) + (((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) + ((((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((-(((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))))) + (((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + (-(((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)))) + ((-(((2:ℝ) * (ν ^ (2:ℕ))) * (x 2))) + (-((2:ℝ) * (ν ^ (2:ℕ))))))) + ((((((2:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + ((((4:ℝ) * ν) * (x 1)) * (x 2))) + ((-(((4:ℝ) * ν) * (x 1))) + (ν * ((x 2) ^ (2:ℕ))))) + (((-(ν * (x 2))) + (-((2:ℝ) * ν))) + ((x 2) + (-(1:ℝ)))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_odd_04_sum2 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ((((((ν + (-(1:ℝ))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((x 2) + (1:ℝ))) * (((((((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ))) + (-((ν ^ (5:ℕ)) * (x 2)))) + ((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) + ((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))))) + (((-((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2))) + (-(((2:ℝ) * (ν ^ (4:ℕ))) * (x 1)))) + (((ν ^ (4:ℕ)) * (x 2)) + (-(ν ^ (4:ℕ)))))) + (((((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + ((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + ((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (-((2:ℝ) * (ν ^ (3:ℕ)))))))) + (((((((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) + ((((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((-(((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))))) + (((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + (-(((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)))) + ((-(((2:ℝ) * (ν ^ (2:ℕ))) * (x 2))) + (-((2:ℝ) * (ν ^ (2:ℕ))))))) + ((((((2:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + ((((4:ℝ) * ν) * (x 1)) * (x 2))) + ((-(((4:ℝ) * ν) * (x 1))) + (ν * ((x 2) ^ (2:ℕ))))) + (((-(ν * (x 2))) + (-((2:ℝ) * ν))) + ((x 2) + (-(1:ℝ)))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) + ((((((-(ν + (-(1:ℝ)))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((x 2) + (1:ℝ))) * ((((((((2:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (2:ℕ))) + (-(((2:ℝ) * (ν ^ (5:ℕ))) * (x 2)))) + ((((3:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((3:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))))) + ((((((8:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((8:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)))) + ((-((ν ^ (4:ℕ)) * (x 1))) + (((3:ℝ) * (ν ^ (4:ℕ))) * (x 2))))) + ((((-((2:ℝ) * (ν ^ (4:ℕ)))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ)))) + ((-((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((-((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-(((8:ℝ) * (ν ^ (3:ℕ))) * (x 1))))))) + (((((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + (-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 2)))) + ((((3:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) + ((((5:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + (((-(((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((-((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + (((3:ℝ) * (ν ^ (2:ℕ))) * (x 1))))) + (((((ν ^ (2:ℕ)) * (x 2)) + (-((4:ℝ) * (ν ^ (2:ℕ))))) + ((((2:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + ((((6:ℝ) * ν) * (x 1)) * (x 2)))) + (((-(((8:ℝ) * ν) * (x 1))) + (((2:ℝ) * ν) * ((x 2) ^ (2:ℕ)))) + ((-(((2:ℝ) * ν) * (x 2))) + (((2:ℝ) * (x 2)) + (-(2:ℝ))))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) = ((((((-(ν + (-(1:ℝ)))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((x 2) + (1:ℝ))) * (((((ν ^ (3:ℕ)) * ((x 2) ^ (2:ℕ))) + ((-((ν ^ (3:ℕ)) * (x 2))) + ((ν ^ (2:ℕ)) * ((x 1) ^ (3:ℕ))))) + (((-((((3:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((-((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + ((ν ^ (2:ℕ)) * (x 1))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * (x 2)) + (-(ν ^ (2:ℕ)))) + ((-(((2:ℝ) * ν) * (x 1))) + (ν * ((x 2) ^ (2:ℕ))))) + (((-(ν * (x 2))) + ((2:ℝ) * ν)) + ((x 2) + (-(1:ℝ))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_odd_04_sum3 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ((((((-(ν + (-(1:ℝ)))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((x 2) + (1:ℝ))) * (((((ν ^ (3:ℕ)) * ((x 2) ^ (2:ℕ))) + ((-((ν ^ (3:ℕ)) * (x 2))) + ((ν ^ (2:ℕ)) * ((x 1) ^ (3:ℕ))))) + (((-((((3:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((-((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + ((ν ^ (2:ℕ)) * (x 1))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * (x 2)) + (-(ν ^ (2:ℕ)))) + ((-(((2:ℝ) * ν) * (x 1))) + (ν * ((x 2) ^ (2:ℕ))))) + (((-(ν * (x 2))) + ((2:ℝ) * ν)) + ((x 2) + (-(1:ℝ))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) + ((((((ν + (-(1:ℝ))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((x 2) + (1:ℝ))) * (((((ν ^ (3:ℕ)) * ((x 2) ^ (2:ℕ))) + ((-((ν ^ (3:ℕ)) * (x 2))) + ((ν ^ (2:ℕ)) * ((x 1) ^ (3:ℕ))))) + (((-((((3:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((-((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + ((ν ^ (2:ℕ)) * (x 1))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * (x 2)) + (-(ν ^ (2:ℕ)))) + ((-(((2:ℝ) * ν) * (x 1))) + (ν * ((x 2) ^ (2:ℕ))))) + (((-(ν * (x 2))) + ((2:ℝ) * ν)) + ((x 2) + (-(1:ℝ))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) = (0:ℝ) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_odd_04_sum4 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (0:ℝ) + (0:ℝ) = (0:ℝ) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_odd_04 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 0 4).odd.value x=0 := by
  rw [ricciOddReal_eq]
  simp only [ricciOddReal,Fin.sum_univ_five,← add_assoc]
  rw [ricci_odd_04_row0 hν hν1 hx, ricci_odd_04_row1 hν hν1 hx, ricci_odd_04_row2 hν hν1 hx, ricci_odd_04_row3 hν hν1 hx, ricci_odd_04_row4 hν hν1 hx]
  rw [ricci_odd_04_sum1 hν hν1 hx, ricci_odd_04_sum2 hν hν1 hx, ricci_odd_04_sum3 hν hν1 hx, ricci_odd_04_sum4 hν hν1 hx]

private theorem ricci_odd_10 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 1 0).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_11 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 1 1).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_12 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 1 2).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_13 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 1 3).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_14 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 1 4).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_20 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 2 0).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_21 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 2 1).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_22 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 2 2).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_23 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 2 3).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_24 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 2 4).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_30 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 3 0).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_31 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 3 1).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_32 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 3 2).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_33 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 3 3).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_34 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 3 4).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_40_row0 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciOddRow ν x 4 0 0 = (0:ℝ) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciOddRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_odd_40_row1 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciOddRow ν x 4 0 1 = ((((((ν + (-(1:ℝ))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((x 2) + (1:ℝ))) * (((((((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ))) + (-((ν ^ (5:ℕ)) * (x 2)))) + ((((5:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((3:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))))) + ((((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)))) + ((-(((3:ℝ) * (ν ^ (4:ℕ))) * (x 1))) + (((2:ℝ) * (ν ^ (4:ℕ))) * (x 2))))) + ((((-(ν ^ (4:ℕ))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ)))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + ((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((-((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((6:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((-((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + ((-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))))) + (((((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (-((2:ℝ) * (ν ^ (3:ℕ))))) + ((((5:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) + ((((5:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + (((-(((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + (((ν ^ (2:ℕ)) * (x 1)) + (-(((5:ℝ) * (ν ^ (2:ℕ))) * (x 2))))))) + ((((-((2:ℝ) * (ν ^ (2:ℕ)))) + (((4:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((((2:ℝ) * ν) * (x 1)) * (x 2)) + (-(((4:ℝ) * ν) * (x 1))))) + (((ν * ((x 2) ^ (2:ℕ))) + (-(ν * (x 2)))) + ((-((2:ℝ) * ν)) + ((x 2) + (-(1:ℝ))))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciOddRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_odd_40_row2 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciOddRow ν x 4 0 2 = ((((((-(ν + (-(1:ℝ)))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((x 2) + (1:ℝ))) * ((((((((2:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (2:ℕ))) + (-(((2:ℝ) * (ν ^ (5:ℕ))) * (x 2)))) + ((((3:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((3:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))))) + ((((((8:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((8:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)))) + ((-((ν ^ (4:ℕ)) * (x 1))) + (((3:ℝ) * (ν ^ (4:ℕ))) * (x 2))))) + ((((-((2:ℝ) * (ν ^ (4:ℕ)))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ)))) + ((-((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((-((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-(((8:ℝ) * (ν ^ (3:ℕ))) * (x 1))))))) + (((((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + (-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 2)))) + ((((3:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) + ((((5:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + (((-(((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((-((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + (((3:ℝ) * (ν ^ (2:ℕ))) * (x 1))))) + (((((ν ^ (2:ℕ)) * (x 2)) + (-((4:ℝ) * (ν ^ (2:ℕ))))) + ((((2:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + ((((6:ℝ) * ν) * (x 1)) * (x 2)))) + (((-(((8:ℝ) * ν) * (x 1))) + (((2:ℝ) * ν) * ((x 2) ^ (2:ℕ)))) + ((-(((2:ℝ) * ν) * (x 2))) + (((2:ℝ) * (x 2)) + (-(2:ℝ))))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciOddRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_odd_40_row3 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciOddRow ν x 4 0 3 = ((((((ν + (-(1:ℝ))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((x 2) + (1:ℝ))) * (((((ν ^ (3:ℕ)) * ((x 2) ^ (2:ℕ))) + ((-((ν ^ (3:ℕ)) * (x 2))) + ((ν ^ (2:ℕ)) * ((x 1) ^ (3:ℕ))))) + (((-((((3:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((-((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + ((ν ^ (2:ℕ)) * (x 1))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * (x 2)) + (-(ν ^ (2:ℕ)))) + ((-(((2:ℝ) * ν) * (x 1))) + (ν * ((x 2) ^ (2:ℕ))))) + (((-(ν * (x 2))) + ((2:ℝ) * ν)) + ((x 2) + (-(1:ℝ))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciOddRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_odd_40_row4 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ricciOddRow ν x 4 0 4 = (((((((-ν) * (ν + (-(1:ℝ)))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * (((x 1) + (-(x 2))) ^ (2:ℕ))) * ((x 2) + (1:ℝ))) * (((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-(ν ^ (3:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) + (((3:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((3:ℝ) * ν) + ((2:ℝ) * (x 1)))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  simp [ricciOddRow,Fin.sum_univ_five,gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_odd_40_sum1 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (0:ℝ) + ((((((ν + (-(1:ℝ))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((x 2) + (1:ℝ))) * (((((((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ))) + (-((ν ^ (5:ℕ)) * (x 2)))) + ((((5:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((3:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))))) + ((((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)))) + ((-(((3:ℝ) * (ν ^ (4:ℕ))) * (x 1))) + (((2:ℝ) * (ν ^ (4:ℕ))) * (x 2))))) + ((((-(ν ^ (4:ℕ))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ)))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + ((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((-((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((6:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((-((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + ((-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))))) + (((((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (-((2:ℝ) * (ν ^ (3:ℕ))))) + ((((5:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) + ((((5:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + (((-(((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + (((ν ^ (2:ℕ)) * (x 1)) + (-(((5:ℝ) * (ν ^ (2:ℕ))) * (x 2))))))) + ((((-((2:ℝ) * (ν ^ (2:ℕ)))) + (((4:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((((2:ℝ) * ν) * (x 1)) * (x 2)) + (-(((4:ℝ) * ν) * (x 1))))) + (((ν * ((x 2) ^ (2:ℕ))) + (-(ν * (x 2)))) + ((-((2:ℝ) * ν)) + ((x 2) + (-(1:ℝ))))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) = ((((((ν + (-(1:ℝ))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((x 2) + (1:ℝ))) * (((((((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ))) + (-((ν ^ (5:ℕ)) * (x 2)))) + ((((5:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((3:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))))) + ((((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)))) + ((-(((3:ℝ) * (ν ^ (4:ℕ))) * (x 1))) + (((2:ℝ) * (ν ^ (4:ℕ))) * (x 2))))) + ((((-(ν ^ (4:ℕ))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ)))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + ((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((-((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((6:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((-((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + ((-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))))) + (((((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (-((2:ℝ) * (ν ^ (3:ℕ))))) + ((((5:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) + ((((5:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + (((-(((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + (((ν ^ (2:ℕ)) * (x 1)) + (-(((5:ℝ) * (ν ^ (2:ℕ))) * (x 2))))))) + ((((-((2:ℝ) * (ν ^ (2:ℕ)))) + (((4:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((((2:ℝ) * ν) * (x 1)) * (x 2)) + (-(((4:ℝ) * ν) * (x 1))))) + (((ν * ((x 2) ^ (2:ℕ))) + (-(ν * (x 2)))) + ((-((2:ℝ) * ν)) + ((x 2) + (-(1:ℝ))))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_odd_40_sum2 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ((((((ν + (-(1:ℝ))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((x 2) + (1:ℝ))) * (((((((ν ^ (5:ℕ)) * ((x 2) ^ (2:ℕ))) + (-((ν ^ (5:ℕ)) * (x 2)))) + ((((5:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((3:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))))) + ((((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)))) + ((-(((3:ℝ) * (ν ^ (4:ℕ))) * (x 1))) + (((2:ℝ) * (ν ^ (4:ℕ))) * (x 2))))) + ((((-(ν ^ (4:ℕ))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ)))) + (((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + ((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((-((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((6:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((-((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + ((-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))))))) + (((((-(((2:ℝ) * (ν ^ (3:ℕ))) * (x 2))) + (-((2:ℝ) * (ν ^ (3:ℕ))))) + ((((5:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) + ((((5:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + (((-(((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + (((ν ^ (2:ℕ)) * (x 1)) + (-(((5:ℝ) * (ν ^ (2:ℕ))) * (x 2))))))) + ((((-((2:ℝ) * (ν ^ (2:ℕ)))) + (((4:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((((2:ℝ) * ν) * (x 1)) * (x 2)) + (-(((4:ℝ) * ν) * (x 1))))) + (((ν * ((x 2) ^ (2:ℕ))) + (-(ν * (x 2)))) + ((-((2:ℝ) * ν)) + ((x 2) + (-(1:ℝ))))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) + ((((((-(ν + (-(1:ℝ)))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((x 2) + (1:ℝ))) * ((((((((2:ℝ) * (ν ^ (5:ℕ))) * ((x 2) ^ (2:ℕ))) + (-(((2:ℝ) * (ν ^ (5:ℕ))) * (x 2)))) + ((((3:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((3:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))))) + ((((((8:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ))) + (-((((8:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)))) + ((-((ν ^ (4:ℕ)) * (x 1))) + (((3:ℝ) * (ν ^ (4:ℕ))) * (x 2))))) + ((((-((2:ℝ) * (ν ^ (4:ℕ)))) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (4:ℕ)))) + ((-((((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2))) + ((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((-((((8:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + (((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ)))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2)) + (-(((8:ℝ) * (ν ^ (3:ℕ))) * (x 1))))))) + (((((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ))) + (-(((4:ℝ) * (ν ^ (3:ℕ))) * (x 2)))) + ((((3:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))) + ((((5:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)))) + (((-(((8:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ)))) + ((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((-((((8:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + (((3:ℝ) * (ν ^ (2:ℕ))) * (x 1))))) + (((((ν ^ (2:ℕ)) * (x 2)) + (-((4:ℝ) * (ν ^ (2:ℕ))))) + ((((2:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + ((((6:ℝ) * ν) * (x 1)) * (x 2)))) + (((-(((8:ℝ) * ν) * (x 1))) + (((2:ℝ) * ν) * ((x 2) ^ (2:ℕ)))) + ((-(((2:ℝ) * ν) * (x 2))) + (((2:ℝ) * (x 2)) + (-(2:ℝ))))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) = ((((((ν + (-(1:ℝ))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((x 2) + (1:ℝ))) * (((((((-(ν ^ (5:ℕ))) * ((x 2) ^ (2:ℕ))) + ((ν ^ (5:ℕ)) * (x 2))) + ((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)) + (-(((2:ℝ) * (ν ^ (4:ℕ))) * (x 1)))) + ((-((ν ^ (4:ℕ)) * (x 2))) + (ν ^ (4:ℕ))))) + (((((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + (-((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((-((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + (((4:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + ((-(((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((2:ℝ) * (ν ^ (3:ℕ))) * (x 2)))))) + (((((-((2:ℝ) * (ν ^ (3:ℕ)))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ)))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + (-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2)) + (-(((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)))) + ((-(((6:ℝ) * (ν ^ (2:ℕ))) * (x 2))) + ((2:ℝ) * (ν ^ (2:ℕ)))))) + ((((((2:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + (-((((4:ℝ) * ν) * (x 1)) * (x 2)))) + ((((4:ℝ) * ν) * (x 1)) + (-(ν * ((x 2) ^ (2:ℕ)))))) + (((ν * (x 2)) + (-((2:ℝ) * ν))) + ((-(x 2)) + (1:ℝ))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_odd_40_sum3 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ((((((ν + (-(1:ℝ))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((x 2) + (1:ℝ))) * (((((((-(ν ^ (5:ℕ))) * ((x 2) ^ (2:ℕ))) + ((ν ^ (5:ℕ)) * (x 2))) + ((((2:ℝ) * (ν ^ (4:ℕ))) * ((x 1) ^ (3:ℕ))) + (-((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((((4:ℝ) * (ν ^ (4:ℕ))) * (x 1)) * (x 2)) + (-(((2:ℝ) * (ν ^ (4:ℕ))) * (x 1)))) + ((-((ν ^ (4:ℕ)) * (x 2))) + (ν ^ (4:ℕ))))) + (((((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (3:ℕ))) * (x 2)) + (-((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * ((x 2) ^ (2:ℕ))))) + (((((4:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2)) + (((2:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))))) + (((-((((8:ℝ) * (ν ^ (3:ℕ))) * (x 1)) * (x 2))) + (((4:ℝ) * (ν ^ (3:ℕ))) * (x 1))) + ((-(((2:ℝ) * (ν ^ (3:ℕ))) * ((x 2) ^ (2:ℕ)))) + (((2:ℝ) * (ν ^ (3:ℕ))) * (x 2)))))) + (((((-((2:ℝ) * (ν ^ (3:ℕ)))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ)))) + ((((4:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) + (-((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))))) + ((((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2)) + (-(((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)))) + ((-(((6:ℝ) * (ν ^ (2:ℕ))) * (x 2))) + ((2:ℝ) * (ν ^ (2:ℕ)))))) + ((((((2:ℝ) * ν) * ((x 1) ^ (2:ℕ))) + (-((((4:ℝ) * ν) * (x 1)) * (x 2)))) + ((((4:ℝ) * ν) * (x 1)) + (-(ν * ((x 2) ^ (2:ℕ)))))) + (((ν * (x 2)) + (-((2:ℝ) * ν))) + ((-(x 2)) + (1:ℝ))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) + ((((((ν + (-(1:ℝ))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * ((x 1) + (-(x 2)))) * ((x 2) + (1:ℝ))) * (((((ν ^ (3:ℕ)) * ((x 2) ^ (2:ℕ))) + ((-((ν ^ (3:ℕ)) * (x 2))) + ((ν ^ (2:ℕ)) * ((x 1) ^ (3:ℕ))))) + (((-((((3:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (2:ℕ))) * (x 2))) + ((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * ((x 2) ^ (2:ℕ)))) + ((-((((2:ℝ) * (ν ^ (2:ℕ))) * (x 1)) * (x 2))) + ((ν ^ (2:ℕ)) * (x 1))))) + ((((((2:ℝ) * (ν ^ (2:ℕ))) * (x 2)) + (-(ν ^ (2:ℕ)))) + ((-(((2:ℝ) * ν) * (x 1))) + (ν * ((x 2) ^ (2:ℕ))))) + (((-(ν * (x 2))) + ((2:ℝ) * ν)) + ((x 2) + (-(1:ℝ))))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (3:ℕ)))) = ((((((ν * (ν + (-(1:ℝ)))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * (((x 1) + (-(x 2))) ^ (2:ℕ))) * ((x 2) + (1:ℝ))) * (((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-(ν ^ (3:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) + (((3:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((3:ℝ) * ν) + ((2:ℝ) * (x 1)))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_odd_40_sum4 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : ((((((ν * (ν + (-(1:ℝ)))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * (((x 1) + (-(x 2))) ^ (2:ℕ))) * ((x 2) + (1:ℝ))) * (((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-(ν ^ (3:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) + (((3:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((3:ℝ) * ν) + ((2:ℝ) * (x 1)))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) + (((((((-ν) * (ν + (-(1:ℝ)))) * ((ν ^ (2:ℕ)) + (1:ℝ))) * (((x 1) + (-(x 2))) ^ (2:ℕ))) * ((x 2) + (1:ℝ))) * (((((3:ℝ) * (ν ^ (3:ℕ))) * ((x 1) ^ (2:ℕ))) + ((-(ν ^ (3:ℕ))) + (((2:ℝ) * (ν ^ (2:ℕ))) * ((x 1) ^ (3:ℕ))))) + (((((4:ℝ) * (ν ^ (2:ℕ))) * (x 1)) + (((3:ℝ) * ν) * ((x 1) ^ (2:ℕ)))) + (((3:ℝ) * ν) + ((2:ℝ) * (x 1)))))) / ((2:ℝ) * (((ν ^ (2:ℕ)) + ((((2:ℝ) * ν) * (x 1)) + (1:ℝ))) ^ (4:ℕ)))) = (0:ℝ) := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hF1r : 1+ν*x 1*2+ν^2≠0 := by
    rw [show 1+ν*x 1*2+ν^2=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2r : 1+ν*x 2*2+ν^2≠0 := by
    rw [show 1+ν*x 2*2+ν^2=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  have hx1 : 1-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x1m))
  have hx2 : 1-x 2≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.x2m))
  have hd' : x 2-x 1≠0 := sub_ne_zero.mpr (Ne.symm (sub_ne_zero.mp h.diff))
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,← inv_pow]
  all_goals field_simp [hν.ne',h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,hF1r,hF2r,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals try field_simp [hF1n,hF2n,hF1r,hF2r,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff,hx1,hx2,hd']
  all_goals ring

private theorem ricci_odd_40 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 4 0).odd.value x=0 := by
  rw [ricciOddReal_eq]
  simp only [ricciOddReal,Fin.sum_univ_five,← add_assoc]
  rw [ricci_odd_40_row0 hν hν1 hx, ricci_odd_40_row1 hν hν1 hx, ricci_odd_40_row2 hν hν1 hx, ricci_odd_40_row3 hν hν1 hx, ricci_odd_40_row4 hν hν1 hx]
  rw [ricci_odd_40_sum1 hν hν1 hx, ricci_odd_40_sum2 hν hν1 hx, ricci_odd_40_sum3 hν hν1 hx, ricci_odd_40_sum4 hν hν1 hx]

private theorem ricci_odd_41 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 4 1).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_42 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 4 2).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_43 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 4 3).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_44 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) : (reducedRicci ν 4 4).odd.value x=0 := by
  have h := denominators hν hν1 hx
  have hF1n : ν*(ν+2*x 1)+1≠0 := by
    rw [show ν*(ν+2*x 1)+1=ν^2+2*ν*x 1+1 by ring]
    exact h.F1
  have hF2n : ν*(ν+2*x 2)+1≠0 := by
    rw [show ν*(ν+2*x 2)+1=ν^2+2*ν*x 2+1 by ring]
    exact h.F2
  have hvx1r : 1+x 1*ν≠0 := by simpa [mul_comm,add_comm] using h.vx1
  have hvx2r : 1+x 2*ν≠0 := by simpa [mul_comm,add_comm] using h.vx2
  ricci_contract
  simp [gammaReal,gammaJet,connectionFormula,crossSquare,e,Pi.single_apply]
  all_goals try simp only [← sub_eq_add_neg,← add_assoc,div_eq_mul_inv,mul_inv,inv_inv,inv_neg,← inv_pow]
  all_goals field_simp [h.oneMinusV,h.vMinusOne,h.onePlusV,h.vPlusOne,h.onePlusV2,h.v2PlusOne,
    h.F1,h.F2,hF1n,hF2n,h.x1m,h.x1p,h.x2m,h.x2p,h.vx1,h.vx2,hvx1r,hvx2r,h.diff]
  all_goals try field_simp [hF1n,hF2n,h.oneMinusV,h.onePlusV,h.onePlusV2,
    h.x1m,h.x1p,h.x2m,h.x2p,hvx1r,hvx2r,h.diff]
  all_goals ring

private theorem ricci_odd_row_0 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : (reducedRicci ν 0 j).odd.value x=0 := by
  fin_cases j
  · exact ricci_odd_00 hν hν1 hx
  · exact ricci_odd_01 hν hν1 hx
  · exact ricci_odd_02 hν hν1 hx
  · exact ricci_odd_03 hν hν1 hx
  · exact ricci_odd_04 hν hν1 hx

private theorem ricci_odd_row_1 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : (reducedRicci ν 1 j).odd.value x=0 := by
  fin_cases j
  · exact ricci_odd_10 hν hν1 hx
  · exact ricci_odd_11 hν hν1 hx
  · exact ricci_odd_12 hν hν1 hx
  · exact ricci_odd_13 hν hν1 hx
  · exact ricci_odd_14 hν hν1 hx

private theorem ricci_odd_row_2 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : (reducedRicci ν 2 j).odd.value x=0 := by
  fin_cases j
  · exact ricci_odd_20 hν hν1 hx
  · exact ricci_odd_21 hν hν1 hx
  · exact ricci_odd_22 hν hν1 hx
  · exact ricci_odd_23 hν hν1 hx
  · exact ricci_odd_24 hν hν1 hx

private theorem ricci_odd_row_3 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : (reducedRicci ν 3 j).odd.value x=0 := by
  fin_cases j
  · exact ricci_odd_30 hν hν1 hx
  · exact ricci_odd_31 hν hν1 hx
  · exact ricci_odd_32 hν hν1 hx
  · exact ricci_odd_33 hν hν1 hx
  · exact ricci_odd_34 hν hν1 hx

private theorem ricci_odd_row_4 {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (j : I) : (reducedRicci ν 4 j).odd.value x=0 := by
  fin_cases j
  · exact ricci_odd_40 hν hν1 hx
  · exact ricci_odd_41 hν hν1 hx
  · exact ricci_odd_42 hν hν1 hx
  · exact ricci_odd_43 hν hν1 hx
  · exact ricci_odd_44 hν hν1 hx

theorem reducedRicci_odd_zero {ν : ℝ} (hν : 0<ν) (hν1 : ν<1) {x : E}
    (hx : x∈belt ν) (i j : I) : (reducedRicci ν i j).odd.value x=0 := by
  fin_cases i
  · exact ricci_odd_row_0 hν hν1 hx j
  · exact ricci_odd_row_1 hν hν1 hx j
  · exact ricci_odd_row_2 hν hν1 hx j
  · exact ricci_odd_row_3 hν hν1 hx j
  · exact ricci_odd_row_4 hν hν1 hx j

/-- All twenty-five actual coordinate Ricci components vanish throughout
the canonical nonsingular chart. -/
theorem canonical_ricci_zero {ν : ℝ} (hν : 0<ν) (hν1 : ν<1)
    {x : E} (hx : x∈belt ν) (i j : I) :
    Coordinate.ricci (Coordinate.riemann D (Coordinate.christoffel D (metric ν))) x i j=0 := by
  rw [← reducedRicci_value hν hν1 hx]
  simp [eval,reducedRicci_even_zero hν hν1 hx,reducedRicci_odd_zero hν hν1 hx]

end TruthMines.Results.BlackRingRigidity.RingModel
