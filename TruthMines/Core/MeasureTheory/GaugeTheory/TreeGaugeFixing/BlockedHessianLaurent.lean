/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.TreeGaugeFixing.BlockedHessianSymbols
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Exact Laurent coefficients of the actual symmetric block

The original 633 shortest paths can equivalently be enumerated by all
81 shifts and 24 full axis orders, ignoring the zero steps. Each
shortest active order with k steps occurs 24/k! times; its total
weight is 1/(2^(4+k) k!). Using the full orders gives the common
denominator 6144 and numerator 2^(4-k).

The path sums are reduced by the actual product measure on the four
ternary steps. The final small finite coefficient check is therefore
not a numerical sample of the Fourier symbol.
-/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators
namespace TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell

abbrev ShiftVector := Axis→Fin 3
abbrev AxisOrder := Fin 24

def shiftCode (m : Fin 81) (i : Axis) : Fin 3 :=
  ⟨(m.val/3^(3-i.val))%3,Nat.mod_lt _ (by decide)⟩

theorem shiftCode_injective : Function.Injective shiftCode := by
  intro m n h
  have h0 := congrArg Fin.val (congrFun h 0)
  have h1 := congrArg Fin.val (congrFun h 1)
  have h2 := congrArg Fin.val (congrFun h 2)
  have h3 := congrArg Fin.val (congrFun h 3)
  norm_num [shiftCode] at h0 h1 h2 h3
  apply Fin.ext
  omega

theorem shiftCode_surjective : Function.Surjective shiftCode := by
  intro q
  let m : Fin 81 := ⟨27*(q 0).val+9*(q 1).val+3*(q 2).val+(q 3).val,by
    have h0 := (q 0).isLt
    have h1 := (q 1).isLt
    have h2 := (q 2).isLt
    have h3 := (q 3).isLt
    omega⟩
  refine ⟨m,?_⟩
  funext i
  apply Fin.ext
  have h0 := (q 0).isLt
  have h1 := (q 1).isLt
  have h2 := (q 2).isLt
  have h3 := (q 3).isLt
  fin_cases i <;> norm_num [shiftCode,m] <;> omega

noncomputable def shiftEquiv : Fin 81 ≃ ShiftVector :=
  Equiv.ofBijective shiftCode ⟨shiftCode_injective,shiftCode_surjective⟩

def axisRank : AxisOrder→Axis→Axis :=
  ![![0,1,2,3],![0,1,3,2],![0,2,1,3],![0,2,3,1],![0,3,1,2],![0,3,2,1],![1,0,2,3],![1,0,3,2],![1,2,0,3],![1,2,3,0],![1,3,0,2],![1,3,2,0],![2,0,1,3],![2,0,3,1],![2,1,0,3],![2,1,3,0],![2,3,0,1],![2,3,1,0],![3,0,1,2],![3,0,2,1],![3,1,0,2],![3,1,2,0],![3,2,0,1],![3,2,1,0]]

theorem axisRank_injective (o : AxisOrder) : Function.Injective (axisRank o) := by
  intro i j
  revert o i j
  decide

def shiftWeight (d : Fin 3) : ℤ := if d=1 then 2 else 1

def pathNumerator (m : ShiftVector) : ℤ := ∏ i,shiftWeight (m i)

def prefixAt (o : AxisOrder) (j i : Axis) (d : Fin 3) : Fin 3 :=
  if axisRank o i<axisRank o j then d
  else if i=j ∧ d=0 then 0 else 1

def pathPrefix (m : ShiftVector) (o : AxisOrder) (j : Axis) : ShiftVector :=
  fun i=>prefixAt o j i (m i)

def stepSign (d : Fin 3) : ℤ := if d=0 then -1 else if d=2 then 1 else 0

/-- The actual Laurent coefficient of the signed pathPrefix path sum. -/
def actualPathCoefficient (j : Axis) (q : ShiftVector) : ℤ :=
  ∑ m : ShiftVector,∑ o : AxisOrder,
    if pathPrefix m o j=q then pathNumerator m*stepSign (m j) else 0

def pathFactor (o : AxisOrder) (j i : Axis) (d e : Fin 3) : ℤ :=
  if prefixAt o j i d=e then shiftWeight d*(if i=j then stepSign d else 1) else 0

def reducedPathCoefficient (j : Axis) (q : ShiftVector) : ℤ :=
  ∑ o : AxisOrder, ∏ i : Axis,∑ d : Fin 3,pathFactor o j i d (q i)

theorem pathCoefficient_product (j : Axis) (q : ShiftVector) :
    actualPathCoefficient j q=reducedPathCoefficient j q := by
  unfold actualPathCoefficient reducedPathCoefficient
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro o _
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro m _
  by_cases h : pathPrefix m o j=q
  · have hi (i : Axis) : prefixAt o j i (m i)=q i := congrFun h i
    simp only [h,ite_true,pathFactor,hi,Finset.prod_mul_distrib,pathNumerator,
      Finset.prod_ite_eq',Finset.mem_univ,ite_true]
  · have hi : ∃ i,prefixAt o j i (m i)≠q i := by
      by_contra! hh
      exact h (funext hh)
    obtain ⟨i,hi⟩ := hi
    simp only [h,ite_false]
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [pathFactor,hi])

def otherActive (j : Axis) (q : ShiftVector) : ℕ :=
  (Finset.univ.filter fun i : Axis=>i≠j ∧ q i≠1).card

def shapleyLaurentNumerator (k : ℕ) : ℤ :=
  if k=0 then 720 else if k=1 then 88 else if k=2 then 20 else 6

def targetPathCoefficient (j : Axis) (q : ShiftVector) : ℤ :=
  (if q j=0 then -1 else if q j=1 then 1 else 0)*
    shapleyLaurentNumerator (otherActive j q)

set_option maxRecDepth 3000 in
private theorem reduced_0_0 (r : Fin 9) :
    reducedPathCoefficient 0 (shiftCode ⟨0+r.val,by omega⟩)=
    targetPathCoefficient 0 (shiftCode ⟨0+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_0_1 (r : Fin 9) :
    reducedPathCoefficient 0 (shiftCode ⟨9+r.val,by omega⟩)=
    targetPathCoefficient 0 (shiftCode ⟨9+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_0_2 (r : Fin 9) :
    reducedPathCoefficient 0 (shiftCode ⟨18+r.val,by omega⟩)=
    targetPathCoefficient 0 (shiftCode ⟨18+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_0_3 (r : Fin 9) :
    reducedPathCoefficient 0 (shiftCode ⟨27+r.val,by omega⟩)=
    targetPathCoefficient 0 (shiftCode ⟨27+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_0_4 (r : Fin 9) :
    reducedPathCoefficient 0 (shiftCode ⟨36+r.val,by omega⟩)=
    targetPathCoefficient 0 (shiftCode ⟨36+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_0_5 (r : Fin 9) :
    reducedPathCoefficient 0 (shiftCode ⟨45+r.val,by omega⟩)=
    targetPathCoefficient 0 (shiftCode ⟨45+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_0_6 (r : Fin 9) :
    reducedPathCoefficient 0 (shiftCode ⟨54+r.val,by omega⟩)=
    targetPathCoefficient 0 (shiftCode ⟨54+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_0_7 (r : Fin 9) :
    reducedPathCoefficient 0 (shiftCode ⟨63+r.val,by omega⟩)=
    targetPathCoefficient 0 (shiftCode ⟨63+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_0_8 (r : Fin 9) :
    reducedPathCoefficient 0 (shiftCode ⟨72+r.val,by omega⟩)=
    targetPathCoefficient 0 (shiftCode ⟨72+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_1_0 (r : Fin 9) :
    reducedPathCoefficient 1 (shiftCode ⟨0+r.val,by omega⟩)=
    targetPathCoefficient 1 (shiftCode ⟨0+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_1_1 (r : Fin 9) :
    reducedPathCoefficient 1 (shiftCode ⟨9+r.val,by omega⟩)=
    targetPathCoefficient 1 (shiftCode ⟨9+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_1_2 (r : Fin 9) :
    reducedPathCoefficient 1 (shiftCode ⟨18+r.val,by omega⟩)=
    targetPathCoefficient 1 (shiftCode ⟨18+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_1_3 (r : Fin 9) :
    reducedPathCoefficient 1 (shiftCode ⟨27+r.val,by omega⟩)=
    targetPathCoefficient 1 (shiftCode ⟨27+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_1_4 (r : Fin 9) :
    reducedPathCoefficient 1 (shiftCode ⟨36+r.val,by omega⟩)=
    targetPathCoefficient 1 (shiftCode ⟨36+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_1_5 (r : Fin 9) :
    reducedPathCoefficient 1 (shiftCode ⟨45+r.val,by omega⟩)=
    targetPathCoefficient 1 (shiftCode ⟨45+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_1_6 (r : Fin 9) :
    reducedPathCoefficient 1 (shiftCode ⟨54+r.val,by omega⟩)=
    targetPathCoefficient 1 (shiftCode ⟨54+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_1_7 (r : Fin 9) :
    reducedPathCoefficient 1 (shiftCode ⟨63+r.val,by omega⟩)=
    targetPathCoefficient 1 (shiftCode ⟨63+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_1_8 (r : Fin 9) :
    reducedPathCoefficient 1 (shiftCode ⟨72+r.val,by omega⟩)=
    targetPathCoefficient 1 (shiftCode ⟨72+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_2_0 (r : Fin 9) :
    reducedPathCoefficient 2 (shiftCode ⟨0+r.val,by omega⟩)=
    targetPathCoefficient 2 (shiftCode ⟨0+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_2_1 (r : Fin 9) :
    reducedPathCoefficient 2 (shiftCode ⟨9+r.val,by omega⟩)=
    targetPathCoefficient 2 (shiftCode ⟨9+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_2_2 (r : Fin 9) :
    reducedPathCoefficient 2 (shiftCode ⟨18+r.val,by omega⟩)=
    targetPathCoefficient 2 (shiftCode ⟨18+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_2_3 (r : Fin 9) :
    reducedPathCoefficient 2 (shiftCode ⟨27+r.val,by omega⟩)=
    targetPathCoefficient 2 (shiftCode ⟨27+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_2_4 (r : Fin 9) :
    reducedPathCoefficient 2 (shiftCode ⟨36+r.val,by omega⟩)=
    targetPathCoefficient 2 (shiftCode ⟨36+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_2_5 (r : Fin 9) :
    reducedPathCoefficient 2 (shiftCode ⟨45+r.val,by omega⟩)=
    targetPathCoefficient 2 (shiftCode ⟨45+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_2_6 (r : Fin 9) :
    reducedPathCoefficient 2 (shiftCode ⟨54+r.val,by omega⟩)=
    targetPathCoefficient 2 (shiftCode ⟨54+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_2_7 (r : Fin 9) :
    reducedPathCoefficient 2 (shiftCode ⟨63+r.val,by omega⟩)=
    targetPathCoefficient 2 (shiftCode ⟨63+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_2_8 (r : Fin 9) :
    reducedPathCoefficient 2 (shiftCode ⟨72+r.val,by omega⟩)=
    targetPathCoefficient 2 (shiftCode ⟨72+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_3_0 (r : Fin 9) :
    reducedPathCoefficient 3 (shiftCode ⟨0+r.val,by omega⟩)=
    targetPathCoefficient 3 (shiftCode ⟨0+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_3_1 (r : Fin 9) :
    reducedPathCoefficient 3 (shiftCode ⟨9+r.val,by omega⟩)=
    targetPathCoefficient 3 (shiftCode ⟨9+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_3_2 (r : Fin 9) :
    reducedPathCoefficient 3 (shiftCode ⟨18+r.val,by omega⟩)=
    targetPathCoefficient 3 (shiftCode ⟨18+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_3_3 (r : Fin 9) :
    reducedPathCoefficient 3 (shiftCode ⟨27+r.val,by omega⟩)=
    targetPathCoefficient 3 (shiftCode ⟨27+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_3_4 (r : Fin 9) :
    reducedPathCoefficient 3 (shiftCode ⟨36+r.val,by omega⟩)=
    targetPathCoefficient 3 (shiftCode ⟨36+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_3_5 (r : Fin 9) :
    reducedPathCoefficient 3 (shiftCode ⟨45+r.val,by omega⟩)=
    targetPathCoefficient 3 (shiftCode ⟨45+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_3_6 (r : Fin 9) :
    reducedPathCoefficient 3 (shiftCode ⟨54+r.val,by omega⟩)=
    targetPathCoefficient 3 (shiftCode ⟨54+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_3_7 (r : Fin 9) :
    reducedPathCoefficient 3 (shiftCode ⟨63+r.val,by omega⟩)=
    targetPathCoefficient 3 (shiftCode ⟨63+r.val,by omega⟩) := by
  revert r
  decide

set_option maxRecDepth 3000 in
private theorem reduced_3_8 (r : Fin 9) :
    reducedPathCoefficient 3 (shiftCode ⟨72+r.val,by omega⟩)=
    targetPathCoefficient 3 (shiftCode ⟨72+r.val,by omega⟩) := by
  revert r
  decide

private theorem reducedCode_exact (j : Axis) (b r : Fin 9) :
    reducedPathCoefficient j (shiftCode ⟨9*b.val+r.val,by omega⟩)=
      targetPathCoefficient j (shiftCode ⟨9*b.val+r.val,by omega⟩) := by
  fin_cases j <;> fin_cases b
  · exact reduced_0_0 r
  · exact reduced_0_1 r
  · exact reduced_0_2 r
  · exact reduced_0_3 r
  · exact reduced_0_4 r
  · exact reduced_0_5 r
  · exact reduced_0_6 r
  · exact reduced_0_7 r
  · exact reduced_0_8 r
  · exact reduced_1_0 r
  · exact reduced_1_1 r
  · exact reduced_1_2 r
  · exact reduced_1_3 r
  · exact reduced_1_4 r
  · exact reduced_1_5 r
  · exact reduced_1_6 r
  · exact reduced_1_7 r
  · exact reduced_1_8 r
  · exact reduced_2_0 r
  · exact reduced_2_1 r
  · exact reduced_2_2 r
  · exact reduced_2_3 r
  · exact reduced_2_4 r
  · exact reduced_2_5 r
  · exact reduced_2_6 r
  · exact reduced_2_7 r
  · exact reduced_2_8 r
  · exact reduced_3_0 r
  · exact reduced_3_1 r
  · exact reduced_3_2 r
  · exact reduced_3_3 r
  · exact reduced_3_4 r
  · exact reduced_3_5 r
  · exact reduced_3_6 r
  · exact reduced_3_7 r
  · exact reduced_3_8 r
/-- Exact coefficient identity on all ternary exponents, not a grid of
Fourier momenta. -/
theorem pathCoefficient_exact (j : Axis) (q : ShiftVector) :
    actualPathCoefficient j q=targetPathCoefficient j q := by
  rw [pathCoefficient_product]
  obtain ⟨m,rfl⟩ := shiftCode_surjective q
  let b : Fin 9 := ⟨m.val/9,by omega⟩
  let r : Fin 9 := ⟨m.val%9,by omega⟩
  have he : m=⟨9*b.val+r.val,by omega⟩ := by apply Fin.ext; dsimp [b,r]; omega
  rw [he]
  exact reducedCode_exact j b r

theorem path_total_numerator : (∑ m : ShiftVector,∑ _o : AxisOrder,pathNumerator m)=6144 := by
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [← Finset.mul_sum]
  unfold pathNumerator
  rw [← Fintype.prod_sum]
  norm_num [shiftWeight,Fin.sum_univ_succ]

end TruthMines.Core.MeasureTheory.GaugeTheory.BalancedCell
end
