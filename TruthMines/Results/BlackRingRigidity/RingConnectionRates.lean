/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingFactoredCoefficients
public import TruthMines.Results.BlackRingRigidity.RingConnectionTable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Real first-order evaluation of the very same rational table.
This permits sparse Ricci contractions without repeatedly unfolding
the rational-expression syntax tree. -/

@[expose] public noncomputable section
open Set Matrix
namespace TruthMines.Results.BlackRingRigidity.RingModel
open RationalExpr ReducedExpr

@[simp] theorem RationalExpr.deriv_pow_value (i : I) (p : RationalExpr) (n : ℕ) (x : E) :
    (deriv i (p^n)).value x=(n:ℝ)*(p.value x)^(n-1)*(deriv i p).value x := by
  induction n with
  | zero =>
    change (deriv i (rPow p 0)).value x=_
    simp [rPow]
  | succ n ih =>
    change (deriv i (p*rPow p n)).value x=_
    rw [deriv_mul_value,rPow_value,show (deriv i (rPow p n)).value x=_
      from ih]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.cast_succ,Nat.add_one_sub_one,Nat.succ_sub_one]
      rw [pow_succ]
      ring

/-- The value and directional derivative of one scalar. -/
structure ScalarJet where
  scalar : ℝ
  rate : ℝ

namespace ScalarJet
instance : Add ScalarJet := ⟨fun p q=>⟨p.scalar+q.scalar,p.rate+q.rate⟩⟩
instance : Mul ScalarJet := ⟨fun p q=>⟨p.scalar*q.scalar,p.rate*q.scalar+p.scalar*q.rate⟩⟩
instance : Neg ScalarJet := ⟨fun p=>⟨-p.scalar,-p.rate⟩⟩
instance : Sub ScalarJet := ⟨fun p q=>⟨p.scalar-q.scalar,p.rate-q.rate⟩⟩
instance : Div ScalarJet := ⟨fun p q=>⟨p.scalar/q.scalar,
  p.rate*q.scalar⁻¹-p.scalar*q.scalar⁻¹*q.scalar⁻¹*q.rate⟩⟩
instance : Pow ScalarJet ℕ := ⟨fun p n=>⟨p.scalar^n,(n:ℝ)*p.scalar^(n-1)*p.rate⟩⟩

@[simp] theorem scalar_add (p q : ScalarJet) : (p+q).scalar=p.scalar+q.scalar := rfl
@[simp] theorem scalar_sub (p q : ScalarJet) : (p-q).scalar=p.scalar-q.scalar := rfl
@[simp] theorem scalar_mul (p q : ScalarJet) : (p*q).scalar=p.scalar*q.scalar := rfl
@[simp] theorem scalar_div (p q : ScalarJet) : (p/q).scalar=p.scalar/q.scalar := rfl
@[simp] theorem scalar_neg (p : ScalarJet) : (-p).scalar= -p.scalar := rfl
@[simp] theorem scalar_pow (p : ScalarJet) (n : ℕ) : (p^n).scalar=p.scalar^n := rfl
@[simp] theorem rate_add (p q : ScalarJet) : (p+q).rate=p.rate+q.rate := rfl
@[simp] theorem rate_sub (p q : ScalarJet) : (p-q).rate=p.rate-q.rate := rfl
@[simp] theorem rate_mul (p q : ScalarJet) :
    (p*q).rate=p.rate*q.scalar+p.scalar*q.rate := rfl
@[simp] theorem rate_div (p q : ScalarJet) :
    (p/q).rate=p.rate*q.scalar⁻¹-p.scalar*q.scalar⁻¹*q.scalar⁻¹*q.rate := rfl
@[simp] theorem rate_neg (p : ScalarJet) : (-p).rate= -p.rate := rfl
@[simp] theorem rate_pow (p : ScalarJet) (n : ℕ) :
    (p^n).rate=(n:ℝ)*p.scalar^(n-1)*p.rate := rfl
end ScalarJet

def gammaJet (ν : ℝ) (x : E) (k a i j : I) : ScalarJet × ScalarJet :=
  connectionFormula (fun n=>⟨(n:ℝ),0⟩) ⟨ν,0⟩ ⟨x 1,e k 1⟩ ⟨x 2,e k 2⟩
    a.val i.val j.val

private theorem gammaJet_rate_00 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 0 0 j).even).value x,
      (deriv k (gammaSimple ν 0 0 j).odd).value x) =
    ((gammaJet ν x k 0 0 j).1.rate,(gammaJet ν x k 0 0 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_01 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 0 1 j).even).value x,
      (deriv k (gammaSimple ν 0 1 j).odd).value x) =
    ((gammaJet ν x k 0 1 j).1.rate,(gammaJet ν x k 0 1 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_02 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 0 2 j).even).value x,
      (deriv k (gammaSimple ν 0 2 j).odd).value x) =
    ((gammaJet ν x k 0 2 j).1.rate,(gammaJet ν x k 0 2 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_03 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 0 3 j).even).value x,
      (deriv k (gammaSimple ν 0 3 j).odd).value x) =
    ((gammaJet ν x k 0 3 j).1.rate,(gammaJet ν x k 0 3 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_04 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 0 4 j).even).value x,
      (deriv k (gammaSimple ν 0 4 j).odd).value x) =
    ((gammaJet ν x k 0 4 j).1.rate,(gammaJet ν x k 0 4 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_10 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 1 0 j).even).value x,
      (deriv k (gammaSimple ν 1 0 j).odd).value x) =
    ((gammaJet ν x k 1 0 j).1.rate,(gammaJet ν x k 1 0 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_11 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 1 1 j).even).value x,
      (deriv k (gammaSimple ν 1 1 j).odd).value x) =
    ((gammaJet ν x k 1 1 j).1.rate,(gammaJet ν x k 1 1 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_12 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 1 2 j).even).value x,
      (deriv k (gammaSimple ν 1 2 j).odd).value x) =
    ((gammaJet ν x k 1 2 j).1.rate,(gammaJet ν x k 1 2 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_13 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 1 3 j).even).value x,
      (deriv k (gammaSimple ν 1 3 j).odd).value x) =
    ((gammaJet ν x k 1 3 j).1.rate,(gammaJet ν x k 1 3 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_14 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 1 4 j).even).value x,
      (deriv k (gammaSimple ν 1 4 j).odd).value x) =
    ((gammaJet ν x k 1 4 j).1.rate,(gammaJet ν x k 1 4 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_20 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 2 0 j).even).value x,
      (deriv k (gammaSimple ν 2 0 j).odd).value x) =
    ((gammaJet ν x k 2 0 j).1.rate,(gammaJet ν x k 2 0 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_21 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 2 1 j).even).value x,
      (deriv k (gammaSimple ν 2 1 j).odd).value x) =
    ((gammaJet ν x k 2 1 j).1.rate,(gammaJet ν x k 2 1 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_22 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 2 2 j).even).value x,
      (deriv k (gammaSimple ν 2 2 j).odd).value x) =
    ((gammaJet ν x k 2 2 j).1.rate,(gammaJet ν x k 2 2 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_23 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 2 3 j).even).value x,
      (deriv k (gammaSimple ν 2 3 j).odd).value x) =
    ((gammaJet ν x k 2 3 j).1.rate,(gammaJet ν x k 2 3 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_24 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 2 4 j).even).value x,
      (deriv k (gammaSimple ν 2 4 j).odd).value x) =
    ((gammaJet ν x k 2 4 j).1.rate,(gammaJet ν x k 2 4 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_30 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 3 0 j).even).value x,
      (deriv k (gammaSimple ν 3 0 j).odd).value x) =
    ((gammaJet ν x k 3 0 j).1.rate,(gammaJet ν x k 3 0 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_31 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 3 1 j).even).value x,
      (deriv k (gammaSimple ν 3 1 j).odd).value x) =
    ((gammaJet ν x k 3 1 j).1.rate,(gammaJet ν x k 3 1 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_32 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 3 2 j).even).value x,
      (deriv k (gammaSimple ν 3 2 j).odd).value x) =
    ((gammaJet ν x k 3 2 j).1.rate,(gammaJet ν x k 3 2 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_33 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 3 3 j).even).value x,
      (deriv k (gammaSimple ν 3 3 j).odd).value x) =
    ((gammaJet ν x k 3 3 j).1.rate,(gammaJet ν x k 3 3 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_34 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 3 4 j).even).value x,
      (deriv k (gammaSimple ν 3 4 j).odd).value x) =
    ((gammaJet ν x k 3 4 j).1.rate,(gammaJet ν x k 3 4 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_40 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 4 0 j).even).value x,
      (deriv k (gammaSimple ν 4 0 j).odd).value x) =
    ((gammaJet ν x k 4 0 j).1.rate,(gammaJet ν x k 4 0 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_41 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 4 1 j).even).value x,
      (deriv k (gammaSimple ν 4 1 j).odd).value x) =
    ((gammaJet ν x k 4 1 j).1.rate,(gammaJet ν x k 4 1 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_42 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 4 2 j).even).value x,
      (deriv k (gammaSimple ν 4 2 j).odd).value x) =
    ((gammaJet ν x k 4 2 j).1.rate,(gammaJet ν x k 4 2 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_43 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 4 3 j).even).value x,
      (deriv k (gammaSimple ν 4 3 j).odd).value x) =
    ((gammaJet ν x k 4 3 j).1.rate,(gammaJet ν x k 4 3 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_rate_44 (ν : ℝ) (x : E) (k j : I) :
    ((deriv k (gammaSimple ν 4 4 j).even).value x,
      (deriv k (gammaSimple ν 4 4 j).odd).value x) =
    ((gammaJet ν x k 4 4 j).1.rate,(gammaJet ν x k 4 4 j).2.rate) := by
  fin_cases j <;> simp [gammaSimple,gammaJet,connectionFormula]

private theorem gammaJet_row_0 (ν : ℝ) (x : E) (k i j : I) :
    ((deriv k (gammaSimple ν 0 i j).even).value x,
      (deriv k (gammaSimple ν 0 i j).odd).value x) =
    ((gammaJet ν x k 0 i j).1.rate,(gammaJet ν x k 0 i j).2.rate) := by
  fin_cases i
  · exact gammaJet_rate_00 ν x k j
  · exact gammaJet_rate_01 ν x k j
  · exact gammaJet_rate_02 ν x k j
  · exact gammaJet_rate_03 ν x k j
  · exact gammaJet_rate_04 ν x k j

private theorem gammaJet_row_1 (ν : ℝ) (x : E) (k i j : I) :
    ((deriv k (gammaSimple ν 1 i j).even).value x,
      (deriv k (gammaSimple ν 1 i j).odd).value x) =
    ((gammaJet ν x k 1 i j).1.rate,(gammaJet ν x k 1 i j).2.rate) := by
  fin_cases i
  · exact gammaJet_rate_10 ν x k j
  · exact gammaJet_rate_11 ν x k j
  · exact gammaJet_rate_12 ν x k j
  · exact gammaJet_rate_13 ν x k j
  · exact gammaJet_rate_14 ν x k j

private theorem gammaJet_row_2 (ν : ℝ) (x : E) (k i j : I) :
    ((deriv k (gammaSimple ν 2 i j).even).value x,
      (deriv k (gammaSimple ν 2 i j).odd).value x) =
    ((gammaJet ν x k 2 i j).1.rate,(gammaJet ν x k 2 i j).2.rate) := by
  fin_cases i
  · exact gammaJet_rate_20 ν x k j
  · exact gammaJet_rate_21 ν x k j
  · exact gammaJet_rate_22 ν x k j
  · exact gammaJet_rate_23 ν x k j
  · exact gammaJet_rate_24 ν x k j

private theorem gammaJet_row_3 (ν : ℝ) (x : E) (k i j : I) :
    ((deriv k (gammaSimple ν 3 i j).even).value x,
      (deriv k (gammaSimple ν 3 i j).odd).value x) =
    ((gammaJet ν x k 3 i j).1.rate,(gammaJet ν x k 3 i j).2.rate) := by
  fin_cases i
  · exact gammaJet_rate_30 ν x k j
  · exact gammaJet_rate_31 ν x k j
  · exact gammaJet_rate_32 ν x k j
  · exact gammaJet_rate_33 ν x k j
  · exact gammaJet_rate_34 ν x k j

private theorem gammaJet_row_4 (ν : ℝ) (x : E) (k i j : I) :
    ((deriv k (gammaSimple ν 4 i j).even).value x,
      (deriv k (gammaSimple ν 4 i j).odd).value x) =
    ((gammaJet ν x k 4 i j).1.rate,(gammaJet ν x k 4 i j).2.rate) := by
  fin_cases i
  · exact gammaJet_rate_40 ν x k j
  · exact gammaJet_rate_41 ν x k j
  · exact gammaJet_rate_42 ν x k j
  · exact gammaJet_rate_43 ν x k j
  · exact gammaJet_rate_44 ν x k j

theorem gammaJet_rate_eq (ν : ℝ) (x : E) (k a i j : I) :
    ((deriv k (gammaSimple ν a i j).even).value x,
      (deriv k (gammaSimple ν a i j).odd).value x) =
    ((gammaJet ν x k a i j).1.rate,(gammaJet ν x k a i j).2.rate) := by
  fin_cases a
  · exact gammaJet_row_0 ν x k i j
  · exact gammaJet_row_1 ν x k i j
  · exact gammaJet_row_2 ν x k i j
  · exact gammaJet_row_3 ν x k i j
  · exact gammaJet_row_4 ν x k i j

@[simp] theorem gammaRate_even (ν : ℝ) (x : E) (k a i j : I) :
    (deriv k (gammaSimple ν a i j).even).value x=(gammaJet ν x k a i j).1.rate :=
  congrArg Prod.fst (gammaJet_rate_eq ν x k a i j)

@[simp] theorem gammaRate_odd (ν : ℝ) (x : E) (k a i j : I) :
    (deriv k (gammaSimple ν a i j).odd).value x=(gammaJet ν x k a i j).2.rate :=
  congrArg Prod.snd (gammaJet_rate_eq ν x k a i j)

end TruthMines.Results.BlackRingRigidity.RingModel
