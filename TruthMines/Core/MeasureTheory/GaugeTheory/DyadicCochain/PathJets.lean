/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.PathMatrixNorms
public import Mathlib.Tactic.NoncommRing

/-!
# Actual noncommutative unitary path derivatives and telescoping

A path word alternates fixed unitary factors and exponential tangent
factors. Inversely oriented links can put the fixed inverse before the
negative exponential, so the formula also covers repeated and
backtracking edges without commuting generators. The estimates concern
the exact first and second time derivatives of the ordered product.
-/

@[expose] public noncomputable section

open Matrix NormedSpace
open scoped BigOperators Matrix.Norms.L2Operator

namespace TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath

variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

inductive Factor (J : Type*) [Fintype J] [DecidableEq J]
  | fixed (u : unitary (Mat J))
  | generator (X : Mat J)

structure Jet (J : Type*) where
  val : Mat J
  first : Mat J
  second : Mat J

/-- Literal two-jet of an ordered product at time `t`. -/
def pathJet (t : ℝ) : List (Factor J) → Jet J
  | [] => ⟨1,0,0⟩
  | .fixed u::l =>
    let j := pathJet t l
    ⟨(u : Mat J)*j.val,(u : Mat J)*j.first,(u : Mat J)*j.second⟩
  | .generator X::l =>
    let j := pathJet t l
    let e := exp (t • X)
    ⟨e*j.val,e*(X*j.val+j.first),
      e*(X*X*j.val+(2:ℝ) • (X*j.first)+j.second)⟩

def pathValue (l : List (Factor J)) (t : ℝ) : Mat J := (pathJet t l).val

def factorValue (t : ℝ) : Factor J → Mat J
  | .fixed u => u
  | .generator X => exp (t • X)

omit [Nonempty J] in
theorem pathValue_eq_product (l : List (Factor J)) (t : ℝ) :
    pathValue l t = (l.map (factorValue t)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a <;> simp [pathValue,pathJet,factorValue,← ih]

omit [Nonempty J] in
theorem pathValue_hasDerivAt (l : List (Factor J)) (t : ℝ) :
    HasDerivAt (fun z => (pathJet z l).val) (pathJet t l).first t := by
  induction l with
  | nil => simpa [pathValue,pathJet] using hasDerivAt_const t (1:Mat J)
  | cons a l ih =>
    cases a with
    | fixed u =>
      simpa [pathValue,pathJet] using ih.const_mul (u : Mat J)
    | generator X =>
      have he : HasDerivAt (fun z : ℝ => exp (z • X))
          (exp (t • X)*X) t := hasDerivAt_exp_smul_const X t
      convert he.mul ih using 1
      · rfl
      · simp only [pathJet]
        noncomm_ring

omit [Nonempty J] in
theorem pathFirst_hasDerivAt (l : List (Factor J)) (t : ℝ) :
    HasDerivAt (fun z => (pathJet z l).first) (pathJet t l).second t := by
  induction l with
  | nil => simpa [pathJet] using hasDerivAt_const t (0:Mat J)
  | cons a l ih =>
    cases a with
    | fixed u =>
      simpa [pathJet] using ih.const_mul (u : Mat J)
    | generator X =>
      have he : HasDerivAt (fun z : ℝ => exp (z • X))
          (exp (t • X)*X) t := hasDerivAt_exp_smul_const X t
      have hp := ((pathValue_hasDerivAt l t).const_mul X).add ih
      convert he.mul hp using 1
      · rfl
      · simp only [pathJet,two_smul,Pi.add_apply]
        noncomm_ring

/-- Specialization of the exact jet at zero. -/
def zeroJet : List (Factor J) → Jet J
  | [] => ⟨1,0,0⟩
  | .fixed u::l =>
    let j := zeroJet l
    ⟨(u : Mat J)*j.val,(u : Mat J)*j.first,(u : Mat J)*j.second⟩
  | .generator X::l =>
    let j := zeroJet l
    ⟨j.val,X*j.val+j.first,X*X*j.val+(2:ℝ) • (X*j.first)+j.second⟩

omit [Nonempty J] in
theorem pathJet_zero_eq (l : List (Factor J)) :
    pathJet 0 l = zeroJet l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a <;> simp [pathJet,zeroJet,ih]

/-- Replace the fixed background by the identity, without changing the
placement or sign of any exponential tangent factor. -/
def flatPath : List (Factor J) → List (Factor J)
  | [] => []
  | .fixed _::l => .fixed 1::flatPath l
  | .generator X::l => .generator X::flatPath l

/-- Sum of the actual tangent Hilbert--Schmidt lengths. -/
def tangentSize : List (Factor J) → ℝ
  | [] => 0
  | .fixed _::l => tangentSize l
  | .generator X::l => hsLength X + tangentSize l

/-- Sum of the actual unitary background chords in operator norm. -/
def backgroundSize : List (Factor J) → ℝ
  | [] => 0
  | .fixed u::l => ‖(u:Mat J)-1‖ + backgroundSize l
  | .generator _::l => backgroundSize l

omit [Nonempty J] in
theorem tangentSize_nonneg (l : List (Factor J)) : 0 ≤ tangentSize l := by
  induction l with
  | nil => simp [tangentSize]
  | cons a l ih =>
    cases a <;> simp [tangentSize,ih,add_nonneg,hsLength_nonneg]

omit [Nonempty J] in
theorem backgroundSize_nonneg (l : List (Factor J)) : 0 ≤ backgroundSize l := by
  induction l with
  | nil => simp [backgroundSize]
  | cons a l ih =>
    cases a <;> simp [backgroundSize,ih,add_nonneg,norm_nonneg]

theorem zeroJet_val_contract (l : List (Factor J)) : ‖(zeroJet l).val‖ ≤ 1 := by
  induction l with
  | nil => simp [zeroJet]
  | cons a l ih =>
    cases a with
    | generator X => exact ih
    | fixed u =>
      change ‖(u : Mat J)*(zeroJet l).val‖ ≤ 1
      rw [CStarRing.norm_coe_unitary_mul]
      exact ih

omit [Nonempty J] in
theorem zeroJet_flat_val (l : List (Factor J)) : (zeroJet (flatPath l)).val = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases a <;> simp [flatPath,zeroJet,ih]

omit [Nonempty J] in
theorem flat_tangentSize (l : List (Factor J)) : tangentSize (flatPath l) = tangentSize l := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp [flatPath,tangentSize,ih]

theorem zeroJet_val_sub_one (l : List (Factor J)) :
    ‖(zeroJet l).val-1‖ ≤ backgroundSize l := by
  induction l with
  | nil => simp [zeroJet,backgroundSize]
  | cons a l ih =>
    cases a with
    | generator X => exact ih
    | fixed u =>
      let P := (zeroJet l).val
      change ‖(u:Mat J)*P-1‖ ≤ ‖(u:Mat J)-1‖+backgroundSize l
      rw [show (u:Mat J)*P-1 = ((u:Mat J)-1)*P+(P-1) by noncomm_ring]
      calc
        _ ≤ ‖((u:Mat J)-1)*P‖+‖P-1‖ := norm_add_le _ _
        _ ≤ ‖(u:Mat J)-1‖*1+backgroundSize l := by
          exact add_le_add ((norm_mul_le _ _).trans
            (mul_le_mul_of_nonneg_left (zeroJet_val_contract l) (norm_nonneg _))) ih
        _ = _ := by ring

theorem zeroJet_first_bound (l : List (Factor J)) :
    hsLength (zeroJet l).first ≤ tangentSize l := by
  induction l with
  | nil => simp [zeroJet,tangentSize,hsLength_zero]
  | cons a l ih =>
    cases a with
    | fixed u =>
      change hsLength ((u:Mat J)*(zeroJet l).first) ≤ tangentSize l
      exact (hsLength_left_mul _ _).trans (by simpa [CStarRing.norm_coe_unitary] using ih)
    | generator X =>
      change hsLength (X*(zeroJet l).val+(zeroJet l).first) ≤ hsLength X+tangentSize l
      calc
        _ ≤ hsLength (X*(zeroJet l).val)+hsLength (zeroJet l).first := hsLength_add _ _
        _ ≤ hsLength X + tangentSize l := add_le_add
          ((hsLength_right_mul _ _).trans (by
            simpa using mul_le_mul_of_nonneg_left (zeroJet_val_contract l) (hsLength_nonneg X))) ih

theorem zeroJet_first_difference (l : List (Factor J)) :
    hsLength ((zeroJet l).first-(zeroJet (flatPath l)).first) ≤
      backgroundSize l*tangentSize l := by
  induction l with
  | nil => simp [zeroJet,flatPath,backgroundSize,tangentSize,hsLength_zero]
  | cons a l ih =>
    cases a with
    | fixed u =>
      let D := (zeroJet l).first
      let D' := (zeroJet (flatPath l)).first
      change hsLength ((u:Mat J)*D-1*D') ≤
        (‖(u:Mat J)-1‖+backgroundSize l)*tangentSize l
      rw [show (u:Mat J)*D-1*D' = ((u:Mat J)-1)*D+(D-D') by noncomm_ring]
      calc
        _ ≤ hsLength (((u:Mat J)-1)*D)+hsLength (D-D') := hsLength_add _ _
        _ ≤ ‖(u:Mat J)-1‖*tangentSize l+backgroundSize l*tangentSize l := by
          exact add_le_add ((hsLength_left_mul _ _).trans
            (mul_le_mul_of_nonneg_left (zeroJet_first_bound l) (norm_nonneg _))) ih
        _ = _ := by ring
    | generator X =>
      let j := zeroJet l
      let k := zeroJet (flatPath l)
      change hsLength (X*j.val+j.first-(X*k.val+k.first)) ≤
        backgroundSize l*(hsLength X+tangentSize l)
      have hk : k.val=1 := zeroJet_flat_val l
      rw [hk,show X*j.val+j.first-(X*1+k.first) =
        X*(j.val-1)+(j.first-k.first) by noncomm_ring]
      calc
        _ ≤ hsLength (X*(j.val-1))+hsLength (j.first-k.first) := hsLength_add _ _
        _ ≤ hsLength X*backgroundSize l+backgroundSize l*tangentSize l := by
          exact add_le_add ((hsLength_right_mul _ _).trans
            (mul_le_mul_of_nonneg_left (zeroJet_val_sub_one l) (hsLength_nonneg _))) ih
        _ = _ := by ring

private def traceAfter (R A : Mat J) : ℂ := (R*A).trace

omit [Nonempty J] in
private theorem traceAfter_add (R A B : Mat J) :
    traceAfter R (A+B) = traceAfter R A+traceAfter R B := by
  simp [traceAfter,mul_add,Matrix.trace_add]

omit [Nonempty J] in
private theorem traceAfter_smul (R A : Mat J) (r : ℝ) :
    traceAfter R (r • A) = r • traceAfter R A := by
  simp [traceAfter,Matrix.trace_smul]

omit [Nonempty J] in
private theorem traceAfter_three_le (R A B C : Mat J) :
    ‖traceAfter R (A+(2:ℝ) • B+C)‖ ≤
      ‖traceAfter R A‖+2*‖traceAfter R B‖+‖traceAfter R C‖ := by
  rw [traceAfter_add,traceAfter_add,traceAfter_smul]
  calc
    _ ≤ ‖traceAfter R A+(2:ℝ) • traceAfter R B‖+‖traceAfter R C‖ := norm_add_le _ _
    _ ≤ _ := by
      have h := norm_add_le (traceAfter R A) ((2:ℝ) • traceAfter R B)
      rw [norm_smul, show ‖(2:ℝ)‖ = 2 by norm_num] at h
      exact add_le_add h le_rfl

/-- The second jet has a trace bound with an arbitrary external matrix.
This is the precise two-Hilbert--Schmidt-factor estimate; using only
the operator norm of both tangent factors would lose the needed
normalization. -/
theorem zeroJet_second_trace (l : List (Factor J)) (R : Mat J) :
    ‖(R*(zeroJet l).second).trace‖ ≤ ‖R‖*tangentSize l^2 := by
  induction l generalizing R with
  | nil => simp [zeroJet,tangentSize]
  | cons a l ih =>
    cases a with
    | fixed u =>
      change ‖(R*((u:Mat J)*(zeroJet l).second)).trace‖ ≤ ‖R‖*tangentSize l^2
      rw [← mul_assoc]
      exact (ih (R*(u:Mat J))).trans (by rw [CStarRing.norm_mul_coe_unitary])
    | generator X =>
      let j := zeroJet l
      change ‖traceAfter R (X*X*j.val+(2:ℝ) • (X*j.first)+j.second)‖ ≤
        ‖R‖*(hsLength X+tangentSize l)^2
      apply (traceAfter_three_le R _ _ _).trans
      have h1 : ‖traceAfter R (X*X*j.val)‖ ≤ ‖R‖*hsLength X^2 := by
        unfold traceAfter
        rw [← mul_assoc,← mul_assoc]
        calc
          _ ≤ ‖R‖*hsLength X*hsLength X*‖j.val‖ := norm_trace_mul_four _ _ _ _
          _ ≤ ‖R‖*hsLength X*hsLength X*1 :=
            mul_le_mul_of_nonneg_left (zeroJet_val_contract l) (by positivity [hsLength_nonneg X])
          _ = _ := by ring
      have h2 : ‖traceAfter R (X*j.first)‖ ≤ ‖R‖*hsLength X*tangentSize l := by
        unfold traceAfter
        rw [← mul_assoc]
        exact (norm_trace_mul_three _ _ _).trans
          (mul_le_mul_of_nonneg_left (zeroJet_first_bound l) (by positivity [hsLength_nonneg X]))
      have h3 : ‖traceAfter R j.second‖ ≤ ‖R‖*tangentSize l^2 := ih R
      calc
        _ ≤ ‖R‖*hsLength X^2+2*(‖R‖*hsLength X*tangentSize l)+‖R‖*tangentSize l^2 := by
          exact add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))) h3
        _ = _ := by ring

/-- Literal second-derivative difference under replacement of the
background by the flat unitary word. The perturbation is proportional
to the total background chord, also for reversed or repeated links. -/
theorem zeroJet_second_trace_difference (l : List (Factor J)) (R : Mat J) :
    ‖(R*((zeroJet l).second-(zeroJet (flatPath l)).second)).trace‖ ≤
      ‖R‖*backgroundSize l*tangentSize l^2 := by
  induction l generalizing R with
  | nil => simp [zeroJet,flatPath,backgroundSize,tangentSize]
  | cons a l ih =>
    cases a with
    | fixed u =>
      let S := (zeroJet l).second
      let S' := (zeroJet (flatPath l)).second
      change ‖traceAfter R ((u:Mat J)*S-1*S')‖ ≤
        ‖R‖*(‖(u:Mat J)-1‖+backgroundSize l)*tangentSize l^2
      rw [show (u:Mat J)*S-1*S' = ((u:Mat J)-1)*S+(S-S') by noncomm_ring,traceAfter_add]
      calc
        _ ≤ ‖traceAfter R (((u:Mat J)-1)*S)‖+‖traceAfter R (S-S')‖ := norm_add_le _ _
        _ ≤ ‖R‖*‖(u:Mat J)-1‖*tangentSize l^2+
          ‖R‖*backgroundSize l*tangentSize l^2 := by
          apply add_le_add _ (ih R)
          unfold traceAfter
          rw [← mul_assoc]
          exact (zeroJet_second_trace l (R*((u:Mat J)-1))).trans
            (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (sq_nonneg _))
        _ = _ := by ring
    | generator X =>
      let j := zeroJet l
      let k := zeroJet (flatPath l)
      change ‖traceAfter R ((X*X*j.val+(2:ℝ) • (X*j.first)+j.second)-
        (X*X*k.val+(2:ℝ) • (X*k.first)+k.second))‖ ≤
          ‖R‖*backgroundSize l*(hsLength X+tangentSize l)^2
      have hk : k.val=1 := zeroJet_flat_val l
      rw [hk,show (X*X*j.val+(2:ℝ) • (X*j.first)+j.second)-
        (X*X*1+(2:ℝ) • (X*k.first)+k.second) =
          X*X*(j.val-1)+(2:ℝ) • (X*(j.first-k.first))+(j.second-k.second) by
            simp only [two_smul]; noncomm_ring]
      apply (traceAfter_three_le R _ _ _).trans
      have h1 : ‖traceAfter R (X*X*(j.val-1))‖ ≤
          ‖R‖*hsLength X*hsLength X*backgroundSize l := by
        unfold traceAfter
        rw [← mul_assoc,← mul_assoc]
        exact (norm_trace_mul_four _ _ _ _).trans
          (mul_le_mul_of_nonneg_left (zeroJet_val_sub_one l) (by positivity [hsLength_nonneg X]))
      have h2 : ‖traceAfter R (X*(j.first-k.first))‖ ≤
          ‖R‖*hsLength X*(backgroundSize l*tangentSize l) := by
        unfold traceAfter
        rw [← mul_assoc]
        exact (norm_trace_mul_three _ _ _).trans
          (mul_le_mul_of_nonneg_left (zeroJet_first_difference l) (by positivity [hsLength_nonneg X]))
      have h3 : ‖traceAfter R (j.second-k.second)‖ ≤
          ‖R‖*backgroundSize l*tangentSize l^2 := ih R
      calc
        _ ≤ ‖R‖*hsLength X*hsLength X*backgroundSize l+
          2*(‖R‖*hsLength X*(backgroundSize l*tangentSize l))+
            ‖R‖*backgroundSize l*tangentSize l^2 :=
          add_le_add (add_le_add h1 (mul_le_mul_of_nonneg_left h2 (by norm_num))) h3
        _ = _ := by ring

end TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath
