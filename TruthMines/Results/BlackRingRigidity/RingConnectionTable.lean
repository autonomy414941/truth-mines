/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.BlackRingRigidity.RingReducedCurvature
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The two-component reduced connection formula is written once over
a type equipped with arithmetic operations. The same table is interpreted
in the rational-expression derivative syntax and in the real field.
-/

@[expose] public noncomputable section
namespace TruthMines.Results.BlackRingRigidity.RingModel
open RationalExpr ReducedExpr

@[simp] theorem RationalExpr.value_const (a : ℝ) (x : E) :
    (const a).value x=a := rfl
@[simp] theorem RationalExpr.value_coord (i : I) (x : E) :
    (coord i).value x=x i := rfl

def rPow (p : RationalExpr) : ℕ → RationalExpr
  | 0 => 1
  | n+1 => p*rPow p n

instance : Pow RationalExpr ℕ := ⟨rPow⟩

@[simp] theorem rPow_value (p : RationalExpr) (n : ℕ) (x : E) :
    (rPow p n).value x=(p.value x)^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [rPow,ih,pow_succ,mul_comm]

@[simp] theorem expr_pow_value (p : RationalExpr) (n : ℕ) (x : E) :
    (p^n).value x=(p.value x)^n := rPow_value p n x

@[simp] theorem rPow_defined (p : RationalExpr) (n : ℕ) {x : E} (h : p.defined x) :
    (rPow p n).defined x := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨h,ih⟩

def connectionFormula {A : Type*} [Add A] [Sub A] [Mul A] [Div A]
    [Neg A] [Pow A ℕ] (k : ℕ → A) (v x y : A) : I → I → I → A × A
  | 0, 0, 1 | 0, 1, 0 => (((-v) / ((v ^ (2:ℕ)) + ((((k 2) * v) * x) + (k 1)))), (k 0))
  | 0, 0, 2 | 0, 2, 0 => (((v * (((((-(v ^ (3:ℕ))) * (x ^ (2:ℕ))) + (((((k 2) * (v ^ (3:ℕ))) * x) * y) + (-((v ^ (3:ℕ)) * y)))) + (((((k 2) * (v ^ (2:ℕ))) * (x ^ (2:ℕ))) * y) + ((-(((k 2) * (v ^ (2:ℕ))) * (x ^ (2:ℕ)))) + ((v ^ (2:ℕ)) * y)))) + (((-(v ^ (2:ℕ))) + ((v * (x ^ (2:ℕ))) + ((((k 2) * v) * x) * y))) + (((-(((k 4) * v) * x)) + (v * y)) + (y + (-(k 1))))))) / (((y + (-(k 1))) * ((v * y) + (k 1))) * (((v ^ (2:ℕ)) + ((((k 2) * v) * x) + (k 1))) ^ (2:ℕ)))), (k 0))
  | 0, 1, 4 | 0, 4, 1 => ((k 0), (((-((v ^ (2:ℕ)) + (k 1))) * (y + (k 1))) / ((x + (-y)) * ((v ^ (2:ℕ)) + ((((k 2) * v) * x) + (k 1))))))
  | 0, 2, 4 | 0, 4, 2 => ((k 0), (((((v ^ (2:ℕ)) + (k 1)) * (y + (k 1))) * ((((((((k 2) * (v ^ (3:ℕ))) * x) * y) + (-((v ^ (3:ℕ)) * x))) + ((-((v ^ (3:ℕ)) * y)) + (((k 2) * (v ^ (2:ℕ))) * (x ^ (3:ℕ))))) + ((((((k 2) * (v ^ (2:ℕ))) * (x ^ (2:ℕ))) * y) + (-(((k 4) * (v ^ (2:ℕ))) * (x ^ (2:ℕ))))) + (((v ^ (2:ℕ)) * x) + ((v ^ (2:ℕ)) * y)))) + ((((-((k 2) * (v ^ (2:ℕ)))) + (((k 4) * v) * (x ^ (2:ℕ)))) + (((((k 2) * v) * x) * y) + (-(((k 7) * v) * x)))) + (((v * y) + x) + (y + (-(k 2))))))) / (((((k 2) * (x + (-y))) * (y + (-(k 1)))) * ((v * y) + (k 1))) * (((v ^ (2:ℕ)) + ((((k 2) * v) * x) + (k 1))) ^ (2:ℕ)))))
  | 1, 0, 0 => (((((((((-v) * (v + (-(k 1)))) * (x + (-(k 1)))) * (x + (k 1))) * ((x + (-y)) ^ (2:ℕ))) * ((v * x) + (k 1))) * ((v ^ (2:ℕ)) + ((((k 2) * v) * y) + (k 1)))) / (((v ^ (2:ℕ)) + ((((k 2) * v) * x) + (k 1))) ^ (3:ℕ))), (k 0))
  | 1, 0, 4 | 1, 4, 0 => ((k 0), ((((((((v * (v + (-(k 1)))) * ((v ^ (2:ℕ)) + (k 1))) * (x + (-(k 1)))) * (x + (k 1))) * ((x + (-y)) ^ (2:ℕ))) * (y + (k 1))) * ((v * x) + (k 1))) / (((v ^ (2:ℕ)) + ((((k 2) * v) * x) + (k 1))) ^ (3:ℕ))))
  | 1, 1, 1 => (((-((((((k 5) * (v ^ (3:ℕ))) * (x ^ (3:ℕ))) + ((-((((k 3) * (v ^ (3:ℕ))) * (x ^ (2:ℕ))) * y)) + (-(((k 3) * (v ^ (3:ℕ))) * x)))) + ((((v ^ (3:ℕ)) * y) + (((k 8) * (v ^ (2:ℕ))) * (x ^ (4:ℕ)))) + ((-((((k 4) * (v ^ (2:ℕ))) * (x ^ (3:ℕ))) * y)) + (-((((k 2) * (v ^ (2:ℕ))) * x) * y))))) + ((((-((k 2) * (v ^ (2:ℕ)))) + (((k 11) * v) * (x ^ (3:ℕ)))) + ((-((((k 5) * v) * (x ^ (2:ℕ))) * y)) + (-(((k 5) * v) * x)))) + (((-(v * y)) + ((k 4) * (x ^ (2:ℕ)))) + ((-(((k 2) * x) * y)) + (-(k 2))))))) / ((((((k 2) * (x + (-(k 1)))) * (x + (k 1))) * (x + (-y))) * ((v * x) + (k 1))) * ((v ^ (2:ℕ)) + ((((k 2) * v) * x) + (k 1))))), (k 0))
  | 1, 1, 2 | 1, 2, 1 => (((k 1) / (x + (-y))), (k 0))
  | 1, 2, 2 => ((((((-(x + (-(k 1)))) * (x + (k 1))) * ((v * x) + (k 1))) * (((v ^ (2:ℕ)) + (v * x)) + ((v * y) + (k 1)))) / (((((x + (-y)) * (y + (-(k 1)))) * (y + (k 1))) * ((v * y) + (k 1))) * ((v ^ (2:ℕ)) + ((((k 2) * v) * x) + (k 1))))), (k 0))
  | 1, 3, 3 => ((((((-(x + (-(k 1)))) * (x + (k 1))) * ((v * x) + (k 1))) * (((v * (x ^ (3:ℕ))) + ((-((((k 3) * v) * (x ^ (2:ℕ))) * y)) + (v * x))) + ((v * y) + ((-(((k 2) * x) * y)) + (k 2))))) / (((k 2) * (x + (-y))) * ((v ^ (2:ℕ)) + ((((k 2) * v) * x) + (k 1))))), (k 0))
  | 1, 4, 4 => (((((((-(x + (-(k 1)))) * (x + (k 1))) * (y + (k 1))) * ((v * x) + (k 1))) * (((((((v ^ (6:ℕ)) * (y ^ (2:ℕ))) + (-((v ^ (6:ℕ)) * y))) + (((((k 5) * (v ^ (5:ℕ))) * x) * (y ^ (2:ℕ))) + ((-((((k 5) * (v ^ (5:ℕ))) * x) * y)) + (-((v ^ (5:ℕ)) * (y ^ (3:ℕ))))))) + (((((k 2) * (v ^ (5:ℕ))) * y) + ((-(v ^ (5:ℕ))) + ((((k 2) * (v ^ (4:ℕ))) * (x ^ (3:ℕ))) * y))) + ((((k 2) * (v ^ (4:ℕ))) * (x ^ (3:ℕ))) + (((((k 2) * (v ^ (4:ℕ))) * (x ^ (2:ℕ))) * (y ^ (2:ℕ))) + (-((((k 14) * (v ^ (4:ℕ))) * (x ^ (2:ℕ))) * y)))))) + (((((((k 7) * (v ^ (4:ℕ))) * x) * (y ^ (2:ℕ))) + ((((k 10) * (v ^ (4:ℕ))) * x) * y)) + ((-(((k 5) * (v ^ (4:ℕ))) * x)) + ((-(((k 3) * (v ^ (4:ℕ))) * (y ^ (3:ℕ)))) + (-(((k 2) * (v ^ (4:ℕ))) * y))))) + (((v ^ (4:ℕ)) + ((-((((k 2) * (v ^ (3:ℕ))) * (x ^ (3:ℕ))) * y)) + (((k 6) * (v ^ (3:ℕ))) * (x ^ (3:ℕ))))) + ((-((((k 2) * (v ^ (3:ℕ))) * (x ^ (2:ℕ))) * (y ^ (2:ℕ)))) + ((-((((k 2) * (v ^ (3:ℕ))) * (x ^ (2:ℕ))) * y)) + (-(((k 8) * (v ^ (3:ℕ))) * (x ^ (2:ℕ))))))))) + ((((((((k 11) * (v ^ (3:ℕ))) * x) * (y ^ (2:ℕ))) + (-((((k 4) * (v ^ (3:ℕ))) * x) * y))) + ((((k 5) * (v ^ (3:ℕ))) * x) + ((-(((k 3) * (v ^ (3:ℕ))) * (y ^ (3:ℕ)))) + (-(((k 2) * (v ^ (3:ℕ))) * (y ^ (2:ℕ))))))) + (((((k 3) * (v ^ (3:ℕ))) * y) + ((-((k 2) * (v ^ (3:ℕ)))) + (-((((k 8) * (v ^ (2:ℕ))) * (x ^ (2:ℕ))) * y)))) + ((((k 8) * (v ^ (2:ℕ))) * (x ^ (2:ℕ))) + ((((v ^ (2:ℕ)) * x) * (y ^ (2:ℕ))) + ((((k 4) * (v ^ (2:ℕ))) * x) * y))))) + ((((-(((k 5) * (v ^ (2:ℕ))) * x)) + (-((v ^ (2:ℕ)) * (y ^ (3:ℕ))))) + (((v ^ (2:ℕ)) * (y ^ (2:ℕ))) + ((-(((k 2) * (v ^ (2:ℕ))) * y)) + ((k 2) * (v ^ (2:ℕ)))))) + (((-((((k 5) * v) * x) * y)) + ((((k 5) * v) * x) + (v * y))) + ((-v) + ((-y) + (k 1)))))))) / (((v + (-(k 1))) * (x + (-y))) * (((v ^ (2:ℕ)) + ((((k 2) * v) * x) + (k 1))) ^ (3:ℕ)))), (k 0))
  | 2, 0, 0 => ((((((((-v) * (v + (-(k 1)))) * ((x + (-y)) ^ (2:ℕ))) * (y + (-(k 1)))) * (y + (k 1))) * ((v * y) + (k 1))) / (((v ^ (2:ℕ)) + ((((k 2) * v) * x) + (k 1))) ^ (2:ℕ))), (k 0))
  | 2, 0, 4 | 2, 4, 0 => ((k 0), (((((((v + (-(k 1))) * ((v ^ (2:ℕ)) + (k 1))) * ((x + (-y)) ^ (2:ℕ))) * (y + (-(k 1)))) * (y + (k 1))) * ((v * y) + (k 1))) / ((k 2) * (((v ^ (2:ℕ)) + ((((k 2) * v) * x) + (k 1))) ^ (2:ℕ)))))
  | 2, 1, 1 => (((((y + (-(k 1))) * (y + (k 1))) * ((v * y) + (k 1))) / ((((x + (-(k 1))) * (x + (k 1))) * (x + (-y))) * ((v * x) + (k 1)))), (k 0))
  | 2, 1, 2 | 2, 2, 1 => (((-(((v ^ (2:ℕ)) + (v * x)) + ((v * y) + (k 1)))) / ((x + (-y)) * ((v ^ (2:ℕ)) + ((((k 2) * v) * x) + (k 1))))), (k 0))
  | 2, 2, 2 => (((-((((((k 3) * v) * x) * (y ^ (2:ℕ))) + ((-(v * x)) + (-(((k 5) * v) * (y ^ (3:ℕ)))))) + (((((k 3) * v) * y) + (((k 2) * x) * y)) + ((-((k 4) * (y ^ (2:ℕ)))) + (k 2))))) / (((((k 2) * (x + (-y))) * (y + (-(k 1)))) * (y + (k 1))) * ((v * y) + (k 1)))), (k 0))
  | 2, 3, 3 => ((((((((x + (-(k 1))) * (x + (k 1))) * (y + (-(k 1)))) * (y + (k 1))) * ((v * x) + (k 1))) * ((v * y) + (k 1))) / ((x + (-y)) * ((v ^ (2:ℕ)) + ((((k 2) * v) * x) + (k 1))))), (k 0))
  | 2, 4, 4 => ((((((-(y + (-(k 1)))) * (y + (k 1))) * ((v * y) + (k 1))) * (((((((((k 3) * (v ^ (4:ℕ))) * x) * (y ^ (2:ℕ))) + (-((v ^ (4:ℕ)) * x))) + ((-((v ^ (4:ℕ)) * (y ^ (3:ℕ)))) + (-((v ^ (4:ℕ)) * y)))) + ((((((k 4) * (v ^ (3:ℕ))) * (x ^ (3:ℕ))) * y) + (((k 4) * (v ^ (3:ℕ))) * (x ^ (3:ℕ)))) + ((-((((k 12) * (v ^ (3:ℕ))) * (x ^ (2:ℕ))) * y)) + (-(((k 4) * (v ^ (3:ℕ))) * (x ^ (2:ℕ))))))) + (((((((k 9) * (v ^ (3:ℕ))) * x) * (y ^ (2:ℕ))) + ((((k 2) * (v ^ (3:ℕ))) * x) * y)) + (((v ^ (3:ℕ)) * x) + (-(((k 3) * (v ^ (3:ℕ))) * (y ^ (3:ℕ)))))) + ((((v ^ (3:ℕ)) * y) + (-((k 2) * (v ^ (3:ℕ))))) + ((-((((k 4) * (v ^ (2:ℕ))) * (x ^ (3:ℕ))) * y)) + (((k 4) * (v ^ (2:ℕ))) * (x ^ (3:ℕ))))))) + (((((-((((k 4) * (v ^ (2:ℕ))) * (x ^ (2:ℕ))) * y)) + (((k 4) * (v ^ (2:ℕ))) * (x ^ (2:ℕ)))) + (((((k 9) * (v ^ (2:ℕ))) * x) * (y ^ (2:ℕ))) + (-((((k 2) * (v ^ (2:ℕ))) * x) * y)))) + (((-(((k 7) * (v ^ (2:ℕ))) * x)) + (-(((k 3) * (v ^ (2:ℕ))) * (y ^ (3:ℕ))))) + (((v ^ (2:ℕ)) * y) + ((k 2) * (v ^ (2:ℕ)))))) + ((((-((((k 8) * v) * (x ^ (2:ℕ))) * y)) + ((((k 3) * v) * x) * (y ^ (2:ℕ)))) + (((((k 2) * v) * x) * y) + (((k 7) * v) * x))) + (((-(v * (y ^ (3:ℕ)))) + (-(v * y))) + ((-((k 2) * v)) + ((-(((k 2) * x) * y)) + (k 2)))))))) / ((((k 2) * (v + (-(k 1)))) * (x + (-y))) * (((v ^ (2:ℕ)) + ((((k 2) * v) * x) + (k 1))) ^ (2:ℕ)))), (k 0))
  | 3, 1, 3 | 3, 3, 1 => (((((v * (x ^ (3:ℕ))) + ((-((((k 3) * v) * (x ^ (2:ℕ))) * y)) + (v * x))) + ((v * y) + ((-(((k 2) * x) * y)) + (k 2)))) / (((((k 2) * (x + (-(k 1)))) * (x + (k 1))) * (x + (-y))) * ((v * x) + (k 1)))), (k 0))
  | 3, 2, 3 | 3, 3, 2 => (((k 1) / (x + (-y))), (k 0))
  | 4, 0, 2 | 4, 2, 0 => ((k 0), ((((-((v + (-(k 1))) ^ (3:ℕ))) * ((v ^ (2:ℕ)) + (k 1))) * ((x + (-y)) ^ (2:ℕ))) / (((((k 2) * (y + (-(k 1)))) * (y + (k 1))) * ((v * y) + (k 1))) * (((v ^ (2:ℕ)) + ((((k 2) * v) * x) + (k 1))) ^ (2:ℕ)))))
  | 4, 1, 4 | 4, 4, 1 => (((-(((v ^ (2:ℕ)) + (v * x)) + ((v * y) + (k 1)))) / ((x + (-y)) * ((v ^ (2:ℕ)) + ((((k 2) * v) * x) + (k 1))))), (k 0))
  | 4, 2, 4 | 4, 4, 2 => (((((((((((k 3) * (v ^ (5:ℕ))) * x) * (y ^ (2:ℕ))) + (-((v ^ (5:ℕ)) * x))) + ((-((v ^ (5:ℕ)) * (y ^ (3:ℕ)))) + (-((v ^ (5:ℕ)) * y)))) + ((((((k 2) * (v ^ (4:ℕ))) * (x ^ (3:ℕ))) * y) + (((k 2) * (v ^ (4:ℕ))) * (x ^ (3:ℕ)))) + (((((k 6) * (v ^ (4:ℕ))) * (x ^ (2:ℕ))) * (y ^ (2:ℕ))) + (-((((k 6) * (v ^ (4:ℕ))) * (x ^ (2:ℕ))) * y))))) + ((((-(((k 4) * (v ^ (4:ℕ))) * (x ^ (2:ℕ)))) + ((((k 6) * (v ^ (4:ℕ))) * x) * (y ^ (2:ℕ)))) + ((-(((k 2) * (v ^ (4:ℕ))) * (y ^ (3:ℕ)))) + (-(((k 2) * (v ^ (4:ℕ))) * (y ^ (2:ℕ)))))) + (((-((k 2) * (v ^ (4:ℕ)))) + ((((k 8) * (v ^ (3:ℕ))) * (x ^ (3:ℕ))) * (y ^ (2:ℕ)))) + (((((k 4) * (v ^ (3:ℕ))) * x) * (y ^ (2:ℕ))) + ((-(((k 8) * (v ^ (3:ℕ))) * x)) + (-(((k 4) * (v ^ (3:ℕ))) * y))))))) + ((((((((k 6) * (v ^ (2:ℕ))) * (x ^ (3:ℕ))) * y) + (-(((k 2) * (v ^ (2:ℕ))) * (x ^ (3:ℕ))))) + (((((k 10) * (v ^ (2:ℕ))) * (x ^ (2:ℕ))) * (y ^ (2:ℕ))) + ((((k 6) * (v ^ (2:ℕ))) * (x ^ (2:ℕ))) * y))) + (((-(((k 4) * (v ^ (2:ℕ))) * (x ^ (2:ℕ)))) + (-((((k 6) * (v ^ (2:ℕ))) * x) * (y ^ (2:ℕ))))) + ((-((((k 10) * (v ^ (2:ℕ))) * x) * y)) + (((k 2) * (v ^ (2:ℕ))) * (y ^ (3:ℕ)))))) + ((((((k 2) * (v ^ (2:ℕ))) * (y ^ (2:ℕ))) + (-((k 4) * (v ^ (2:ℕ))))) + (((((k 8) * v) * (x ^ (2:ℕ))) * y) + ((v * x) * (y ^ (2:ℕ))))) + (((-(((k 7) * v) * x)) + (v * (y ^ (3:ℕ)))) + ((-(((k 3) * v) * y)) + ((((k 2) * x) * y) + (-(k 2)))))))) / ((((((k 2) * (x + (-y))) * (y + (-(k 1)))) * (y + (k 1))) * ((v * y) + (k 1))) * (((v ^ (2:ℕ)) + ((((k 2) * v) * x) + (k 1))) ^ (2:ℕ)))), (k 0))
  | _,_,_ => (k 0,k 0)

def gammaSimple (ν : ℝ) (a i j : I) : ReducedExpr :=
  let p := connectionFormula (fun n => const (n:ℝ)) (const ν) (coord 1) (coord 2) a i j
  ⟨p.1,p.2⟩

def gammaReal (ν : ℝ) (x : E) (a i j : I) : ℝ × ℝ :=
  connectionFormula (fun n => (n:ℝ)) ν (x 1) (x 2) a i j

private theorem gammaReal_00 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 0 0 j).even.value x,(gammaSimple ν 0 0 j).odd.value x) =
      gammaReal ν x 0 0 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_01 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 0 1 j).even.value x,(gammaSimple ν 0 1 j).odd.value x) =
      gammaReal ν x 0 1 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_02 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 0 2 j).even.value x,(gammaSimple ν 0 2 j).odd.value x) =
      gammaReal ν x 0 2 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_03 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 0 3 j).even.value x,(gammaSimple ν 0 3 j).odd.value x) =
      gammaReal ν x 0 3 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_04 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 0 4 j).even.value x,(gammaSimple ν 0 4 j).odd.value x) =
      gammaReal ν x 0 4 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_10 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 1 0 j).even.value x,(gammaSimple ν 1 0 j).odd.value x) =
      gammaReal ν x 1 0 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_11 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 1 1 j).even.value x,(gammaSimple ν 1 1 j).odd.value x) =
      gammaReal ν x 1 1 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_12 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 1 2 j).even.value x,(gammaSimple ν 1 2 j).odd.value x) =
      gammaReal ν x 1 2 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_13 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 1 3 j).even.value x,(gammaSimple ν 1 3 j).odd.value x) =
      gammaReal ν x 1 3 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_14 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 1 4 j).even.value x,(gammaSimple ν 1 4 j).odd.value x) =
      gammaReal ν x 1 4 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_20 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 2 0 j).even.value x,(gammaSimple ν 2 0 j).odd.value x) =
      gammaReal ν x 2 0 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_21 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 2 1 j).even.value x,(gammaSimple ν 2 1 j).odd.value x) =
      gammaReal ν x 2 1 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_22 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 2 2 j).even.value x,(gammaSimple ν 2 2 j).odd.value x) =
      gammaReal ν x 2 2 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_23 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 2 3 j).even.value x,(gammaSimple ν 2 3 j).odd.value x) =
      gammaReal ν x 2 3 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_24 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 2 4 j).even.value x,(gammaSimple ν 2 4 j).odd.value x) =
      gammaReal ν x 2 4 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_30 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 3 0 j).even.value x,(gammaSimple ν 3 0 j).odd.value x) =
      gammaReal ν x 3 0 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_31 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 3 1 j).even.value x,(gammaSimple ν 3 1 j).odd.value x) =
      gammaReal ν x 3 1 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_32 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 3 2 j).even.value x,(gammaSimple ν 3 2 j).odd.value x) =
      gammaReal ν x 3 2 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_33 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 3 3 j).even.value x,(gammaSimple ν 3 3 j).odd.value x) =
      gammaReal ν x 3 3 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_34 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 3 4 j).even.value x,(gammaSimple ν 3 4 j).odd.value x) =
      gammaReal ν x 3 4 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_40 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 4 0 j).even.value x,(gammaSimple ν 4 0 j).odd.value x) =
      gammaReal ν x 4 0 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_41 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 4 1 j).even.value x,(gammaSimple ν 4 1 j).odd.value x) =
      gammaReal ν x 4 1 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_42 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 4 2 j).even.value x,(gammaSimple ν 4 2 j).odd.value x) =
      gammaReal ν x 4 2 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_43 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 4 3 j).even.value x,(gammaSimple ν 4 3 j).odd.value x) =
      gammaReal ν x 4 3 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_44 (ν : ℝ) (x : E) (j : I) :
    ((gammaSimple ν 4 4 j).even.value x,(gammaSimple ν 4 4 j).odd.value x) =
      gammaReal ν x 4 4 j := by
  fin_cases j <;>
    simp only [gammaSimple,gammaReal,connectionFormula,value_add,value_mul,
      value_div,value_neg,value_const,value_coord,expr_pow_value]

private theorem gammaReal_row_0 (ν : ℝ) (x : E) (i j : I) :
    ((gammaSimple ν 0 i j).even.value x,(gammaSimple ν 0 i j).odd.value x) =
      gammaReal ν x 0 i j := by
  fin_cases i
  · exact gammaReal_00 ν x j
  · exact gammaReal_01 ν x j
  · exact gammaReal_02 ν x j
  · exact gammaReal_03 ν x j
  · exact gammaReal_04 ν x j

private theorem gammaReal_row_1 (ν : ℝ) (x : E) (i j : I) :
    ((gammaSimple ν 1 i j).even.value x,(gammaSimple ν 1 i j).odd.value x) =
      gammaReal ν x 1 i j := by
  fin_cases i
  · exact gammaReal_10 ν x j
  · exact gammaReal_11 ν x j
  · exact gammaReal_12 ν x j
  · exact gammaReal_13 ν x j
  · exact gammaReal_14 ν x j

private theorem gammaReal_row_2 (ν : ℝ) (x : E) (i j : I) :
    ((gammaSimple ν 2 i j).even.value x,(gammaSimple ν 2 i j).odd.value x) =
      gammaReal ν x 2 i j := by
  fin_cases i
  · exact gammaReal_20 ν x j
  · exact gammaReal_21 ν x j
  · exact gammaReal_22 ν x j
  · exact gammaReal_23 ν x j
  · exact gammaReal_24 ν x j

private theorem gammaReal_row_3 (ν : ℝ) (x : E) (i j : I) :
    ((gammaSimple ν 3 i j).even.value x,(gammaSimple ν 3 i j).odd.value x) =
      gammaReal ν x 3 i j := by
  fin_cases i
  · exact gammaReal_30 ν x j
  · exact gammaReal_31 ν x j
  · exact gammaReal_32 ν x j
  · exact gammaReal_33 ν x j
  · exact gammaReal_34 ν x j

private theorem gammaReal_row_4 (ν : ℝ) (x : E) (i j : I) :
    ((gammaSimple ν 4 i j).even.value x,(gammaSimple ν 4 i j).odd.value x) =
      gammaReal ν x 4 i j := by
  fin_cases i
  · exact gammaReal_40 ν x j
  · exact gammaReal_41 ν x j
  · exact gammaReal_42 ν x j
  · exact gammaReal_43 ν x j
  · exact gammaReal_44 ν x j

theorem gammaReal_eq (ν : ℝ) (x : E) (a i j : I) :
    ((gammaSimple ν a i j).even.value x,(gammaSimple ν a i j).odd.value x)=
      gammaReal ν x a i j := by
  fin_cases a
  · exact gammaReal_row_0 ν x i j
  · exact gammaReal_row_1 ν x i j
  · exact gammaReal_row_2 ν x i j
  · exact gammaReal_row_3 ν x i j
  · exact gammaReal_row_4 ν x i j

theorem gammaSimple_even_real (ν : ℝ) (x : E) (a i j : I) :
    (gammaSimple ν a i j).even.value x=(gammaReal ν x a i j).1 :=
  congrArg Prod.fst (gammaReal_eq ν x a i j)

theorem gammaSimple_odd_real (ν : ℝ) (x : E) (a i j : I) :
    (gammaSimple ν a i j).odd.value x=(gammaReal ν x a i j).2 :=
  congrArg Prod.snd (gammaReal_eq ν x a i j)

end TruthMines.Results.BlackRingRigidity.RingModel
