module

public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Frame
public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Certificate9
public import TruthMines.Results.ChowdhuryArcMatrixRankSeparation.Field9
import Mathlib.Tactic.FinCases

/-!
# Symbolic minors of the eight-point systematic array

Expansion along the first row reduces each nonzero minor to an expression in the
two parameter rows. The table records these expressions for each ordered minor,
and a finite identity checks it against symbolic cofactor expansion.
-/

@[expose] public section

open Matrix Finset TruthMines.Core.LinearAlgebra.ArcMatrix

namespace TruthMines.Results.ChowdhuryArcMatrixRankSeparation

inductive MinorExpr where
  | zero | one | first (i : Fin 5) | second (i : Fin 5)
  | neg (x : MinorExpr) | add (x y : MinorExpr) | mul (x y : MinorExpr)
  deriving Inhabited, DecidableEq

namespace MinorExpr

def negate : MinorExpr → MinorExpr
  | .zero => .zero
  | .neg a => a
  | a => .neg a

def plus : MinorExpr → MinorExpr → MinorExpr
  | .zero, y => y
  | x, .zero => x
  | x, y => .add x y

def times : MinorExpr → MinorExpr → MinorExpr
  | .zero, _ | _, .zero => .zero
  | .one, y => y
  | x, .one => x
  | x, y => .mul x y

variable {F : Type*} [Field F]

def eval (a b : Fin 5 → F) : MinorExpr → F
  | .zero => 0
  | .one => 1
  | .first i => a i
  | .second i => b i
  | .neg x => -eval a b x
  | .add x y => eval a b x + eval a b y
  | .mul x y => eval a b x * eval a b y

private theorem eval_negate (a b : Fin 5 → F) (x : MinorExpr) :
    eval a b (negate x) = -eval a b x := by cases x <;> simp [negate, eval]

private theorem eval_plus (a b : Fin 5 → F) (x y : MinorExpr) :
    eval a b (plus x y) = eval a b x + eval a b y := by
  cases x <;> cases y <;> simp [plus, eval]

private theorem eval_times (a b : Fin 5 → F) (x y : MinorExpr) :
    eval a b (times x y) = eval a b x * eval a b y := by
  cases x <;> cases y <;> simp [times, eval]

private theorem eval_sum (a b : Fin 5 → F) (xs : List MinorExpr) :
    eval a b (xs.foldr plus zero) = (xs.map (eval a b)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [eval_plus, ih]

def symbolicDet : (n : ℕ) → Matrix (Fin n) (Fin n) MinorExpr → MinorExpr
  | 0, _ => .one
  | n+1, A => (List.ofFn (fun j : Fin (n+1) =>
      let t := times (A 0 j) (symbolicDet n (A.submatrix Fin.succ j.succAbove))
      if Even j.val then t else negate t)).foldr plus zero

private theorem eval_det (a b : Fin 5 → F) : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) MinorExpr),
    eval a b (symbolicDet n A) = (A.map (eval a b)).det
  | 0, A => by rw [det_fin_zero]; rfl
  | n+1, A => by
    rw [symbolicDet, eval_sum, List.map_ofFn, List.sum_ofFn, Matrix.det_succ_row_zero]
    refine sum_congr rfl fun j _ => ?_
    dsimp only [Function.comp_apply]
    split_ifs with h
    · rw [eval_times, eval_det, h.neg_one_pow]
      simp [Matrix.map, Matrix.submatrix]
    · rw [eval_negate, eval_times, eval_det, (Nat.not_even_iff_odd.mp h).neg_one_pow]
      simp [Matrix.map, Matrix.submatrix]

def symbolicArc : Matrix (Fin 8) (Fin 5) MinorExpr := .of fun i j =>
  if i.val < 5 then (if i.val = j.val then .one else .zero)
  else if i = 5 then .one else if i = 6 then .first j else .second j

private theorem eval_arc (a b : Fin 5 → F) : symbolicArc.map (eval a b) = systematicArc a b := by
  ext i j
  simp only [symbolicArc, systematicArc, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp_all [eval, Matrix.one_apply, Fin.ext_iff]

def tableBlocks : Array (Array (Array MinorExpr)) := #[
  #[
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[zero, zero, zero, zero, one, one, (first 4), (second 4)]
  ],
  #[
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[zero, zero, zero, (neg one), zero, (neg one), (neg (first 3)), (neg (second 3))],
    #[],
    #[],
    #[],
    #[zero, zero, one, zero, zero, one, (first 2), (second 2)],
    #[],
    #[zero, (neg one), zero, zero, zero, (neg one), (neg (first 1)), (neg (second 1))],
    #[one, zero, zero, zero, zero, one, (first 0), (second 0)],
    #[]
  ],
  #[
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[zero, zero, zero, (neg one), one, zero, (add (neg (first 3)) (first 4)), (add (neg (second 3)) (second 4))],
    #[],
    #[],
    #[],
    #[zero, zero, one, zero, (neg one), zero, (add (first 2) (mul (first 4) (neg one))), (add (second 2) (mul (second 4) (neg one)))],
    #[],
    #[zero, (neg one), zero, zero, one, zero, (add (neg (first 1)) (first 4)), (add (neg (second 1)) (second 4))],
    #[one, zero, zero, zero, (neg one), zero, (add (first 0) (mul (first 4) (neg one))), (add (second 0) (mul (second 4) (neg one)))],
    #[]
  ],
  #[
    #[],
    #[],
    #[],
    #[zero, zero, (neg one), one, zero, zero, (add (mul (first 2) (neg one)) (neg (mul (first 3) (neg one)))), (add (mul (second 2) (neg one)) (neg (mul (second 3) (neg one))))],
    #[],
    #[zero, one, zero, (neg one), zero, zero, (add (neg (mul (first 1) (neg one))) (neg (first 3))), (add (neg (mul (second 1) (neg one))) (neg (second 3)))],
    #[(neg one), zero, zero, one, zero, zero, (add (mul (first 0) (neg one)) (neg (mul (first 3) (neg one)))), (add (mul (second 0) (neg one)) (neg (mul (second 3) (neg one))))],
    #[],
    #[],
    #[zero, (neg one), one, zero, zero, zero, (add (neg (first 1)) (first 2)), (add (neg (second 1)) (second 2))],
    #[one, zero, (neg one), zero, zero, zero, (add (first 0) (mul (first 2) (neg one))), (add (second 0) (mul (second 2) (neg one)))],
    #[],
    #[(neg one), one, zero, zero, zero, zero, (add (mul (first 0) (neg one)) (neg (mul (first 1) (neg one)))), (add (mul (second 0) (neg one)) (neg (mul (second 1) (neg one))))],
    #[],
    #[],
    #[]
  ],
  #[
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[zero, zero, zero, (neg (first 4)), (first 3), (add (neg (first 4)) (first 3)), zero, (add (neg (mul (second 3) (first 4))) (mul (second 4) (first 3)))],
    #[],
    #[],
    #[],
    #[zero, zero, (first 4), zero, (neg (first 2)), (add (first 4) (neg (first 2))), zero, (add (mul (second 2) (first 4)) (mul (second 4) (neg (first 2))))],
    #[],
    #[zero, (neg (first 4)), zero, zero, (first 1), (add (neg (first 4)) (first 1)), zero, (add (neg (mul (second 1) (first 4))) (mul (second 4) (first 1)))],
    #[(first 4), zero, zero, zero, (neg (first 0)), (add (first 4) (neg (first 0))), zero, (add (mul (second 0) (first 4)) (mul (second 4) (neg (first 0))))],
    #[]
  ],
  #[
    #[],
    #[],
    #[],
    #[zero, zero, (neg (first 3)), (first 2), zero, (add (neg (first 3)) (first 2)), zero, (add (mul (second 2) (neg (first 3))) (neg (mul (second 3) (neg (first 2)))))],
    #[],
    #[zero, (first 3), zero, (neg (first 1)), zero, (add (first 3) (neg (first 1))), zero, (add (neg (mul (second 1) (neg (first 3)))) (neg (mul (second 3) (first 1))))],
    #[(neg (first 3)), zero, zero, (first 0), zero, (add (neg (first 3)) (first 0)), zero, (add (mul (second 0) (neg (first 3))) (neg (mul (second 3) (neg (first 0)))))],
    #[],
    #[],
    #[zero, (neg (first 2)), (first 1), zero, zero, (add (neg (first 2)) (first 1)), zero, (add (neg (mul (second 1) (first 2))) (mul (second 2) (first 1)))],
    #[(first 2), zero, (neg (first 0)), zero, zero, (add (first 2) (neg (first 0))), zero, (add (mul (second 0) (first 2)) (mul (second 2) (neg (first 0))))],
    #[],
    #[(neg (first 1)), (first 0), zero, zero, zero, (add (neg (first 1)) (first 0)), zero, (add (mul (second 0) (neg (first 1))) (neg (mul (second 1) (neg (first 0)))))],
    #[],
    #[],
    #[]
  ],
  #[
    #[],
    #[],
    #[],
    #[zero, zero, (add (first 4) (neg (first 3))), (neg (add (first 4) (neg (first 2)))), (add (first 3) (neg (first 2))), zero, zero, (add (mul (second 2) (add (first 4) (neg (first 3)))) (add (neg (mul (second 3) (add (first 4) (neg (first 2))))) (mul (second 4) (add (first 3) (neg (first 2))))))],
    #[],
    #[zero, (neg (add (first 4) (neg (first 3)))), zero, (add (first 4) (neg (first 1))), (neg (add (first 3) (neg (first 1)))), zero, zero, (add (neg (mul (second 1) (add (first 4) (neg (first 3))))) (add (neg (mul (second 3) (neg (add (first 4) (neg (first 1)))))) (mul (second 4) (neg (add (first 3) (neg (first 1)))))))],
    #[(add (first 4) (neg (first 3))), zero, zero, (neg (add (first 4) (neg (first 0)))), (add (first 3) (neg (first 0))), zero, zero, (add (mul (second 0) (add (first 4) (neg (first 3)))) (add (neg (mul (second 3) (add (first 4) (neg (first 0))))) (mul (second 4) (add (first 3) (neg (first 0))))))],
    #[],
    #[],
    #[zero, (add (first 4) (neg (first 2))), (neg (add (first 4) (neg (first 1)))), zero, (add (first 2) (neg (first 1))), zero, zero, (add (neg (mul (second 1) (neg (add (first 4) (neg (first 2)))))) (add (mul (second 2) (neg (add (first 4) (neg (first 1))))) (mul (second 4) (add (first 2) (neg (first 1))))))],
    #[(neg (add (first 4) (neg (first 2)))), zero, (add (first 4) (neg (first 0))), zero, (neg (add (first 2) (neg (first 0)))), zero, zero, (add (mul (second 0) (neg (add (first 4) (neg (first 2))))) (add (mul (second 2) (add (first 4) (neg (first 0)))) (mul (second 4) (neg (add (first 2) (neg (first 0)))))))],
    #[],
    #[(add (first 4) (neg (first 1))), (neg (add (first 4) (neg (first 0)))), zero, zero, (add (first 1) (neg (first 0))), zero, zero, (add (mul (second 0) (add (first 4) (neg (first 1)))) (add (neg (mul (second 1) (add (first 4) (neg (first 0))))) (mul (second 4) (add (first 1) (neg (first 0))))))],
    #[],
    #[],
    #[]
  ],
  #[
    #[],
    #[zero, (neg (add (first 3) (neg (first 2)))), (add (first 3) (neg (first 1))), (neg (add (first 2) (neg (first 1)))), zero, zero, zero, (add (neg (mul (second 1) (add (first 3) (neg (first 2))))) (add (mul (second 2) (add (first 3) (neg (first 1)))) (neg (mul (second 3) (add (first 2) (neg (first 1)))))))],
    #[(add (first 3) (neg (first 2))), zero, (neg (add (first 3) (neg (first 0)))), (add (first 2) (neg (first 0))), zero, zero, zero, (add (mul (second 0) (add (first 3) (neg (first 2)))) (add (mul (second 2) (neg (add (first 3) (neg (first 0))))) (neg (mul (second 3) (neg (add (first 2) (neg (first 0))))))))],
    #[],
    #[(neg (add (first 3) (neg (first 1)))), (add (first 3) (neg (first 0))), zero, (neg (add (first 1) (neg (first 0)))), zero, zero, zero, (add (mul (second 0) (neg (add (first 3) (neg (first 1))))) (add (neg (mul (second 1) (neg (add (first 3) (neg (first 0)))))) (neg (mul (second 3) (add (first 1) (neg (first 0)))))))],
    #[],
    #[],
    #[],
    #[(add (first 2) (neg (first 1))), (neg (add (first 2) (neg (first 0)))), (add (first 1) (neg (first 0))), zero, zero, zero, zero, (add (mul (second 0) (add (first 2) (neg (first 1)))) (add (neg (mul (second 1) (add (first 2) (neg (first 0))))) (mul (second 2) (add (first 1) (neg (first 0))))))],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[]
  ],
  #[
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[zero, zero, zero, (neg (second 4)), (second 3), (add (neg (second 4)) (second 3)), (add (neg (mul (first 3) (second 4))) (mul (first 4) (second 3))), zero],
    #[],
    #[],
    #[],
    #[zero, zero, (second 4), zero, (neg (second 2)), (add (second 4) (neg (second 2))), (add (mul (first 2) (second 4)) (mul (first 4) (neg (second 2)))), zero],
    #[],
    #[zero, (neg (second 4)), zero, zero, (second 1), (add (neg (second 4)) (second 1)), (add (neg (mul (first 1) (second 4))) (mul (first 4) (second 1))), zero],
    #[(second 4), zero, zero, zero, (neg (second 0)), (add (second 4) (neg (second 0))), (add (mul (first 0) (second 4)) (mul (first 4) (neg (second 0)))), zero],
    #[]
  ],
  #[
    #[],
    #[],
    #[],
    #[zero, zero, (neg (second 3)), (second 2), zero, (add (neg (second 3)) (second 2)), (add (mul (first 2) (neg (second 3))) (neg (mul (first 3) (neg (second 2))))), zero],
    #[],
    #[zero, (second 3), zero, (neg (second 1)), zero, (add (second 3) (neg (second 1))), (add (neg (mul (first 1) (neg (second 3)))) (neg (mul (first 3) (second 1)))), zero],
    #[(neg (second 3)), zero, zero, (second 0), zero, (add (neg (second 3)) (second 0)), (add (mul (first 0) (neg (second 3))) (neg (mul (first 3) (neg (second 0))))), zero],
    #[],
    #[],
    #[zero, (neg (second 2)), (second 1), zero, zero, (add (neg (second 2)) (second 1)), (add (neg (mul (first 1) (second 2))) (mul (first 2) (second 1))), zero],
    #[(second 2), zero, (neg (second 0)), zero, zero, (add (second 2) (neg (second 0))), (add (mul (first 0) (second 2)) (mul (first 2) (neg (second 0)))), zero],
    #[],
    #[(neg (second 1)), (second 0), zero, zero, zero, (add (neg (second 1)) (second 0)), (add (mul (first 0) (neg (second 1))) (neg (mul (first 1) (neg (second 0))))), zero],
    #[],
    #[],
    #[]
  ],
  #[
    #[],
    #[],
    #[],
    #[zero, zero, (add (second 4) (neg (second 3))), (neg (add (second 4) (neg (second 2)))), (add (second 3) (neg (second 2))), zero, (add (mul (first 2) (add (second 4) (neg (second 3)))) (add (neg (mul (first 3) (add (second 4) (neg (second 2))))) (mul (first 4) (add (second 3) (neg (second 2)))))), zero],
    #[],
    #[zero, (neg (add (second 4) (neg (second 3)))), zero, (add (second 4) (neg (second 1))), (neg (add (second 3) (neg (second 1)))), zero, (add (neg (mul (first 1) (add (second 4) (neg (second 3))))) (add (neg (mul (first 3) (neg (add (second 4) (neg (second 1)))))) (mul (first 4) (neg (add (second 3) (neg (second 1))))))), zero],
    #[(add (second 4) (neg (second 3))), zero, zero, (neg (add (second 4) (neg (second 0)))), (add (second 3) (neg (second 0))), zero, (add (mul (first 0) (add (second 4) (neg (second 3)))) (add (neg (mul (first 3) (add (second 4) (neg (second 0))))) (mul (first 4) (add (second 3) (neg (second 0)))))), zero],
    #[],
    #[],
    #[zero, (add (second 4) (neg (second 2))), (neg (add (second 4) (neg (second 1)))), zero, (add (second 2) (neg (second 1))), zero, (add (neg (mul (first 1) (neg (add (second 4) (neg (second 2)))))) (add (mul (first 2) (neg (add (second 4) (neg (second 1))))) (mul (first 4) (add (second 2) (neg (second 1)))))), zero],
    #[(neg (add (second 4) (neg (second 2)))), zero, (add (second 4) (neg (second 0))), zero, (neg (add (second 2) (neg (second 0)))), zero, (add (mul (first 0) (neg (add (second 4) (neg (second 2))))) (add (mul (first 2) (add (second 4) (neg (second 0)))) (mul (first 4) (neg (add (second 2) (neg (second 0))))))), zero],
    #[],
    #[(add (second 4) (neg (second 1))), (neg (add (second 4) (neg (second 0)))), zero, zero, (add (second 1) (neg (second 0))), zero, (add (mul (first 0) (add (second 4) (neg (second 1)))) (add (neg (mul (first 1) (add (second 4) (neg (second 0))))) (mul (first 4) (add (second 1) (neg (second 0)))))), zero],
    #[],
    #[],
    #[]
  ],
  #[
    #[],
    #[zero, (neg (add (second 3) (neg (second 2)))), (add (second 3) (neg (second 1))), (neg (add (second 2) (neg (second 1)))), zero, zero, (add (neg (mul (first 1) (add (second 3) (neg (second 2))))) (add (mul (first 2) (add (second 3) (neg (second 1)))) (neg (mul (first 3) (add (second 2) (neg (second 1))))))), zero],
    #[(add (second 3) (neg (second 2))), zero, (neg (add (second 3) (neg (second 0)))), (add (second 2) (neg (second 0))), zero, zero, (add (mul (first 0) (add (second 3) (neg (second 2)))) (add (mul (first 2) (neg (add (second 3) (neg (second 0))))) (neg (mul (first 3) (neg (add (second 2) (neg (second 0)))))))), zero],
    #[],
    #[(neg (add (second 3) (neg (second 1)))), (add (second 3) (neg (second 0))), zero, (neg (add (second 1) (neg (second 0)))), zero, zero, (add (mul (first 0) (neg (add (second 3) (neg (second 1))))) (add (neg (mul (first 1) (neg (add (second 3) (neg (second 0)))))) (neg (mul (first 3) (add (second 1) (neg (second 0))))))), zero],
    #[],
    #[],
    #[],
    #[(add (second 2) (neg (second 1))), (neg (add (second 2) (neg (second 0)))), (add (second 1) (neg (second 0))), zero, zero, zero, (add (mul (first 0) (add (second 2) (neg (second 1)))) (add (neg (mul (first 1) (add (second 2) (neg (second 0))))) (mul (first 2) (add (second 1) (neg (second 0)))))), zero],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[]
  ],
  #[
    #[],
    #[],
    #[],
    #[zero, zero, (add (mul (first 3) (second 4)) (neg (mul (first 4) (second 3)))), (neg (add (mul (first 2) (second 4)) (neg (mul (first 4) (second 2))))), (add (mul (first 2) (second 3)) (neg (mul (first 3) (second 2)))), (add (add (mul (first 3) (second 4)) (neg (mul (first 4) (second 3)))) (add (neg (add (mul (first 2) (second 4)) (neg (mul (first 4) (second 2))))) (add (mul (first 2) (second 3)) (neg (mul (first 3) (second 2)))))), zero, zero],
    #[],
    #[zero, (neg (add (mul (first 3) (second 4)) (neg (mul (first 4) (second 3))))), zero, (add (mul (first 1) (second 4)) (neg (mul (first 4) (second 1)))), (neg (add (mul (first 1) (second 3)) (neg (mul (first 3) (second 1))))), (add (neg (add (mul (first 3) (second 4)) (neg (mul (first 4) (second 3))))) (add (add (mul (first 1) (second 4)) (neg (mul (first 4) (second 1)))) (neg (add (mul (first 1) (second 3)) (neg (mul (first 3) (second 1))))))), zero, zero],
    #[(add (mul (first 3) (second 4)) (neg (mul (first 4) (second 3)))), zero, zero, (neg (add (mul (first 0) (second 4)) (neg (mul (first 4) (second 0))))), (add (mul (first 0) (second 3)) (neg (mul (first 3) (second 0)))), (add (add (mul (first 3) (second 4)) (neg (mul (first 4) (second 3)))) (add (neg (add (mul (first 0) (second 4)) (neg (mul (first 4) (second 0))))) (add (mul (first 0) (second 3)) (neg (mul (first 3) (second 0)))))), zero, zero],
    #[],
    #[],
    #[zero, (add (mul (first 2) (second 4)) (neg (mul (first 4) (second 2)))), (neg (add (mul (first 1) (second 4)) (neg (mul (first 4) (second 1))))), zero, (add (mul (first 1) (second 2)) (neg (mul (first 2) (second 1)))), (add (add (mul (first 2) (second 4)) (neg (mul (first 4) (second 2)))) (add (neg (add (mul (first 1) (second 4)) (neg (mul (first 4) (second 1))))) (add (mul (first 1) (second 2)) (neg (mul (first 2) (second 1)))))), zero, zero],
    #[(neg (add (mul (first 2) (second 4)) (neg (mul (first 4) (second 2))))), zero, (add (mul (first 0) (second 4)) (neg (mul (first 4) (second 0)))), zero, (neg (add (mul (first 0) (second 2)) (neg (mul (first 2) (second 0))))), (add (neg (add (mul (first 2) (second 4)) (neg (mul (first 4) (second 2))))) (add (add (mul (first 0) (second 4)) (neg (mul (first 4) (second 0)))) (neg (add (mul (first 0) (second 2)) (neg (mul (first 2) (second 0))))))), zero, zero],
    #[],
    #[(add (mul (first 1) (second 4)) (neg (mul (first 4) (second 1)))), (neg (add (mul (first 0) (second 4)) (neg (mul (first 4) (second 0))))), zero, zero, (add (mul (first 0) (second 1)) (neg (mul (first 1) (second 0)))), (add (add (mul (first 1) (second 4)) (neg (mul (first 4) (second 1)))) (add (neg (add (mul (first 0) (second 4)) (neg (mul (first 4) (second 0))))) (add (mul (first 0) (second 1)) (neg (mul (first 1) (second 0)))))), zero, zero],
    #[],
    #[],
    #[]
  ],
  #[
    #[],
    #[zero, (neg (add (mul (first 2) (second 3)) (neg (mul (first 3) (second 2))))), (add (mul (first 1) (second 3)) (neg (mul (first 3) (second 1)))), (neg (add (mul (first 1) (second 2)) (neg (mul (first 2) (second 1))))), zero, (add (neg (add (mul (first 2) (second 3)) (neg (mul (first 3) (second 2))))) (add (add (mul (first 1) (second 3)) (neg (mul (first 3) (second 1)))) (neg (add (mul (first 1) (second 2)) (neg (mul (first 2) (second 1))))))), zero, zero],
    #[(add (mul (first 2) (second 3)) (neg (mul (first 3) (second 2)))), zero, (neg (add (mul (first 0) (second 3)) (neg (mul (first 3) (second 0))))), (add (mul (first 0) (second 2)) (neg (mul (first 2) (second 0)))), zero, (add (add (mul (first 2) (second 3)) (neg (mul (first 3) (second 2)))) (add (neg (add (mul (first 0) (second 3)) (neg (mul (first 3) (second 0))))) (add (mul (first 0) (second 2)) (neg (mul (first 2) (second 0)))))), zero, zero],
    #[],
    #[(neg (add (mul (first 1) (second 3)) (neg (mul (first 3) (second 1))))), (add (mul (first 0) (second 3)) (neg (mul (first 3) (second 0)))), zero, (neg (add (mul (first 0) (second 1)) (neg (mul (first 1) (second 0))))), zero, (add (neg (add (mul (first 1) (second 3)) (neg (mul (first 3) (second 1))))) (add (add (mul (first 0) (second 3)) (neg (mul (first 3) (second 0)))) (neg (add (mul (first 0) (second 1)) (neg (mul (first 1) (second 0))))))), zero, zero],
    #[],
    #[],
    #[],
    #[(add (mul (first 1) (second 2)) (neg (mul (first 2) (second 1)))), (neg (add (mul (first 0) (second 2)) (neg (mul (first 2) (second 0))))), (add (mul (first 0) (second 1)) (neg (mul (first 1) (second 0)))), zero, zero, (add (add (mul (first 1) (second 2)) (neg (mul (first 2) (second 1)))) (add (neg (add (mul (first 0) (second 2)) (neg (mul (first 2) (second 0))))) (add (mul (first 0) (second 1)) (neg (mul (first 1) (second 0)))))), zero, zero],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[]
  ],
  #[
    #[],
    #[zero, (neg (add (add (mul (first 3) (second 4)) (neg (mul (first 4) (second 3)))) (add (neg (add (mul (first 2) (second 4)) (neg (mul (first 4) (second 2))))) (add (mul (first 2) (second 3)) (neg (mul (first 3) (second 2))))))), (add (add (mul (first 3) (second 4)) (neg (mul (first 4) (second 3)))) (add (neg (add (mul (first 1) (second 4)) (neg (mul (first 4) (second 1))))) (add (mul (first 1) (second 3)) (neg (mul (first 3) (second 1)))))), (neg (add (add (mul (first 2) (second 4)) (neg (mul (first 4) (second 2)))) (add (neg (add (mul (first 1) (second 4)) (neg (mul (first 4) (second 1))))) (add (mul (first 1) (second 2)) (neg (mul (first 2) (second 1))))))), (add (add (mul (first 2) (second 3)) (neg (mul (first 3) (second 2)))) (add (neg (add (mul (first 1) (second 3)) (neg (mul (first 3) (second 1))))) (add (mul (first 1) (second 2)) (neg (mul (first 2) (second 1)))))), zero, zero, zero],
    #[(add (add (mul (first 3) (second 4)) (neg (mul (first 4) (second 3)))) (add (neg (add (mul (first 2) (second 4)) (neg (mul (first 4) (second 2))))) (add (mul (first 2) (second 3)) (neg (mul (first 3) (second 2)))))), zero, (neg (add (add (mul (first 3) (second 4)) (neg (mul (first 4) (second 3)))) (add (neg (add (mul (first 0) (second 4)) (neg (mul (first 4) (second 0))))) (add (mul (first 0) (second 3)) (neg (mul (first 3) (second 0))))))), (add (add (mul (first 2) (second 4)) (neg (mul (first 4) (second 2)))) (add (neg (add (mul (first 0) (second 4)) (neg (mul (first 4) (second 0))))) (add (mul (first 0) (second 2)) (neg (mul (first 2) (second 0)))))), (neg (add (add (mul (first 2) (second 3)) (neg (mul (first 3) (second 2)))) (add (neg (add (mul (first 0) (second 3)) (neg (mul (first 3) (second 0))))) (add (mul (first 0) (second 2)) (neg (mul (first 2) (second 0))))))), zero, zero, zero],
    #[],
    #[(neg (add (add (mul (first 3) (second 4)) (neg (mul (first 4) (second 3)))) (add (neg (add (mul (first 1) (second 4)) (neg (mul (first 4) (second 1))))) (add (mul (first 1) (second 3)) (neg (mul (first 3) (second 1))))))), (add (add (mul (first 3) (second 4)) (neg (mul (first 4) (second 3)))) (add (neg (add (mul (first 0) (second 4)) (neg (mul (first 4) (second 0))))) (add (mul (first 0) (second 3)) (neg (mul (first 3) (second 0)))))), zero, (neg (add (add (mul (first 1) (second 4)) (neg (mul (first 4) (second 1)))) (add (neg (add (mul (first 0) (second 4)) (neg (mul (first 4) (second 0))))) (add (mul (first 0) (second 1)) (neg (mul (first 1) (second 0))))))), (add (add (mul (first 1) (second 3)) (neg (mul (first 3) (second 1)))) (add (neg (add (mul (first 0) (second 3)) (neg (mul (first 3) (second 0))))) (add (mul (first 0) (second 1)) (neg (mul (first 1) (second 0)))))), zero, zero, zero],
    #[],
    #[],
    #[],
    #[(add (add (mul (first 2) (second 4)) (neg (mul (first 4) (second 2)))) (add (neg (add (mul (first 1) (second 4)) (neg (mul (first 4) (second 1))))) (add (mul (first 1) (second 2)) (neg (mul (first 2) (second 1)))))), (neg (add (add (mul (first 2) (second 4)) (neg (mul (first 4) (second 2)))) (add (neg (add (mul (first 0) (second 4)) (neg (mul (first 4) (second 0))))) (add (mul (first 0) (second 2)) (neg (mul (first 2) (second 0))))))), (add (add (mul (first 1) (second 4)) (neg (mul (first 4) (second 1)))) (add (neg (add (mul (first 0) (second 4)) (neg (mul (first 4) (second 0))))) (add (mul (first 0) (second 1)) (neg (mul (first 1) (second 0)))))), zero, (neg (add (add (mul (first 1) (second 2)) (neg (mul (first 2) (second 1)))) (add (neg (add (mul (first 0) (second 2)) (neg (mul (first 2) (second 0))))) (add (mul (first 0) (second 1)) (neg (mul (first 1) (second 0))))))), zero, zero, zero],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[]
  ],
  #[
    #[(neg (add (add (mul (first 2) (second 3)) (neg (mul (first 3) (second 2)))) (add (neg (add (mul (first 1) (second 3)) (neg (mul (first 3) (second 1))))) (add (mul (first 1) (second 2)) (neg (mul (first 2) (second 1))))))), (add (add (mul (first 2) (second 3)) (neg (mul (first 3) (second 2)))) (add (neg (add (mul (first 0) (second 3)) (neg (mul (first 3) (second 0))))) (add (mul (first 0) (second 2)) (neg (mul (first 2) (second 0)))))), (neg (add (add (mul (first 1) (second 3)) (neg (mul (first 3) (second 1)))) (add (neg (add (mul (first 0) (second 3)) (neg (mul (first 3) (second 0))))) (add (mul (first 0) (second 1)) (neg (mul (first 1) (second 0))))))), (add (add (mul (first 1) (second 2)) (neg (mul (first 2) (second 1)))) (add (neg (add (mul (first 0) (second 2)) (neg (mul (first 2) (second 0))))) (add (mul (first 0) (second 1)) (neg (mul (first 1) (second 0)))))), zero, zero, zero, zero],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[],
    #[]
  ]
]

/-- Sparse cofactor formulas, indexed by the row mask and the omitted label. -/
def table : Array (Array MinorExpr) := tableBlocks.flatten

def formula (R : Fin 256) (u : Fin 8) : MinorExpr :=
  (((tableBlocks[R.val / 16]?).getD #[])[R.val % 16]?.getD #[])[u.val]?.getD .zero

/-- Fast evaluation of a `MinorExpr` on `K9` ternary codes (`0..8`). -/
def evalCode9 (a b : Fin 5 → ℕ) : MinorExpr → ℕ
  | .zero => 0
  | .one => 1
  | .first i => a i
  | .second i => b i
  | .neg x => negCode9Nat (evalCode9 a b x)
  | .add x y => addCode9Nat (evalCode9 a b x) (evalCode9 a b y)
  | .mul x y => mulCode9Nat (evalCode9 a b x) (evalCode9 a b y)

theorem evalCode9_lt9 {a b : Fin 5 → ℕ} (ha : ∀ i, a i < 9) (hb : ∀ i, b i < 9) :
    ∀ e : MinorExpr, evalCode9 a b e < 9
  | .zero => Nat.zero_lt_succ 8
  | .one => Nat.succ_lt_succ (Nat.zero_lt_succ 7)
  | .first i => ha i
  | .second i => hb i
  | .neg _ => negCode9Nat_lt _
  | .add _ _ => addCode9Nat_lt _ _
  | .mul _ _ => mulCode9Nat_lt _ _

private theorem decodeK9_zero : decodeK9 0 = 0 := by decide
private theorem decodeK9_one : decodeK9 1 = 1 := by decide

theorem decodeK9_evalCode9 {a b : Fin 5 → ℕ} (ha : ∀ i, a i < 9) (hb : ∀ i, b i < 9) :
    ∀ e : MinorExpr,
      decodeK9 (evalCode9 a b e) =
        eval (fun i => decodeK9 (a i)) (fun i => decodeK9 (b i)) e
  | .zero => decodeK9_zero
  | .one => decodeK9_one
  | .first _ => rfl
  | .second _ => rfl
  | .neg x => by
    rw [evalCode9, eval, decodeK9_negCode9Nat (evalCode9_lt9 ha hb x), decodeK9_evalCode9 ha hb x]
  | .add x y => by
    rw [evalCode9, eval, decodeK9_addCode9Nat (evalCode9_lt9 ha hb x) (evalCode9_lt9 ha hb y),
      decodeK9_evalCode9 ha hb x, decodeK9_evalCode9 ha hb y]
  | .mul x y => by
    rw [evalCode9, eval, decodeK9_mulCode9Nat (evalCode9_lt9 ha hb x) (evalCode9_lt9 ha hb y),
      decodeK9_evalCode9 ha hb x, decodeK9_evalCode9 ha hb y]

private def dropCol (j : ℕ) (rows : List (List MinorExpr)) : List (List MinorExpr) :=
  rows.map (fun r => r.eraseIdx j)

private def fastDetGo (subDet : ℕ → MinorExpr) : ℕ → List MinorExpr → MinorExpr
  | _, [] => .zero
  | j, .zero :: xs => fastDetGo subDet (j + 1) xs
  | j, x :: xs =>
    let t := times x (subDet j)
    let term := if j % 2 == 0 then t else negate t
    plus term (fastDetGo subDet (j + 1) xs)

private def fastDet : ℕ → List (List MinorExpr) → MinorExpr
  | 0, _ => .one
  | _ + 1, [] => .one
  | n + 1, row0 :: rest => fastDetGo (fun j => fastDet n (dropCol j rest)) 0 row0

private theorem fastDetGo_eq (f : ℕ → MinorExpr) (k : ℕ) (xs : List MinorExpr) :
    fastDetGo f k xs =
      (xs.zipIdx k).foldr (fun p acc =>
        let t := times p.1 (f p.2)
        plus (if Even p.2 then t else negate t) acc) .zero := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    have hev : (k % 2 == 0) = true ↔ Even k := by
      rw [beq_iff_eq, Nat.even_iff]
    cases x with
    | zero =>
      simp only [fastDetGo, List.zipIdx_cons, List.foldr_cons, ih, times]
      split_ifs <;> rfl
    | one | first _ | second _ | neg _ | add _ _ | mul _ _ =>
      simp only [fastDetGo, List.zipIdx_cons, List.foldr_cons, ih]
      by_cases hk : Even k
      · simp [hev.mpr hk, hk]
      · have hne : (k % 2 == 0) = false := Bool.eq_false_iff.mpr fun h => hk (hev.mp h)
        simp [hne, hk]

private theorem eraseIdx_ofFn {n : ℕ} {α : Type*} (f : Fin (n + 1) → α) (j : Fin (n + 1)) :
    (List.ofFn f).eraseIdx j.val = List.ofFn (fun k : Fin n => f (j.succAbove k)) := by
  apply List.ext_getElem
  · simp [List.length_eraseIdx, j.isLt]
  · intro k hk₁ hk₂
    simp only [List.length_ofFn] at hk₂
    rw [List.getElem_eraseIdx, List.getElem_ofFn]
    split_ifs with hkj
    · rw [List.getElem_ofFn]
      simp [Fin.succAbove, Fin.lt_def, hkj]
    · rw [List.getElem_ofFn]
      simp [Fin.succAbove, Fin.lt_def, hkj]

private theorem zipIdx_ofFn {n : ℕ} {α : Type*} (f : Fin n → α) :
    (List.ofFn f).zipIdx 0 = List.ofFn (fun j : Fin n => (f j, j.val)) := by
  apply List.ext_getElem
  · simp
  · intro k hk₁ hk₂
    simp [List.getElem_zipIdx]

private def rowsOf {n : ℕ} (A : Matrix (Fin n) (Fin n) MinorExpr) : List (List MinorExpr) :=
  List.ofFn (fun i : Fin n => List.ofFn (fun j : Fin n => A i j))

private theorem fastDet_rowsOf : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) MinorExpr),
    fastDet n (rowsOf A) = symbolicDet n A
  | 0, A => by simp [fastDet, symbolicDet]
  | n + 1, A => by
    rw [rowsOf, List.ofFn_succ, fastDet, fastDetGo_eq, zipIdx_ofFn, symbolicDet]
    let step : MinorExpr × ℕ → MinorExpr := fun p =>
      let t := times p.1 (fastDet n (dropCol p.2
        (List.ofFn fun i : Fin n => List.ofFn fun j => A i.succ j)))
      if Even p.2 then t else negate t
    have hfold :
        (List.ofFn (fun j : Fin (n + 1) => (A 0 j, j.val))).foldr
          (fun p acc => plus (step p) acc) .zero =
        (List.ofFn (fun j : Fin (n + 1) => step (A 0 j, j.val))).foldr plus .zero := by
      have hmap : List.ofFn (fun j : Fin (n + 1) => step (A 0 j, j.val)) =
          (List.ofFn (fun j : Fin (n + 1) => (A 0 j, j.val))).map step := by
        rw [List.map_ofFn]; rfl
      rw [hmap, List.foldr_map]
    change (List.ofFn (fun j : Fin (n + 1) => (A 0 j, j.val))).foldr
        (fun p acc => plus (step p) acc) .zero = _
    rw [hfold]
    congr 1
    congr 1
    funext j
    dsimp only [step]
    have hdrop : dropCol j.val (List.ofFn fun i : Fin n => List.ofFn fun k => A i.succ k) =
        rowsOf (A.submatrix Fin.succ j.succAbove) := by
      simp only [dropCol, List.map_ofFn, rowsOf]
      congr 1
      funext i
      exact eraseIdx_ofFn (fun k => A i.succ k) j
    rw [hdrop, fastDet_rowsOf n]

private def symRow (i : Fin 8) : List MinorExpr :=
  match i.val with
  | 0 => [.one, .zero, .zero, .zero, .zero]
  | 1 => [.zero, .one, .zero, .zero, .zero]
  | 2 => [.zero, .zero, .one, .zero, .zero]
  | 3 => [.zero, .zero, .zero, .one, .zero]
  | 4 => [.zero, .zero, .zero, .zero, .one]
  | 5 => [.one, .one, .one, .one, .one]
  | 6 => [.first 0, .first 1, .first 2, .first 3, .first 4]
  | _ => [.second 0, .second 1, .second 2, .second 3, .second 4]

private theorem ofFn_symbolicArc (i : Fin 8) :
    List.ofFn (fun j : Fin 5 => symbolicArc i j) = symRow i := by
  fin_cases i <;> decide

private theorem rowsOf_submatrix_sym (R : Fin 256) (u : Fin 8) :
    rowsOf (symbolicArc.submatrix (Fin.cons u (labelAt R)) id) =
      [symRow u, symRow (labelAt R 0), symRow (labelAt R 1),
       symRow (labelAt R 2), symRow (labelAt R 3)] := by
  have h5 (g : Fin 5 → List MinorExpr) : List.ofFn g = [g 0, g 1, g 2, g 3, g 4] := by
    simp [List.ofFn_succ]
  unfold rowsOf
  rw [h5]
  simp only [Matrix.submatrix_apply, id_eq, Fin.cons_zero, ofFn_symbolicArc]
  rfl

private def maskRowOk (R : Fin 256) : Bool :=
  (List.finRange 8).all fun u =>
    R.val.testBit u.val ||
      (formula R u == fastDet 5 [symRow u, symRow (labelAt R 0), symRow (labelAt R 1),
        symRow (labelAt R 2), symRow (labelAt R 3)])

private def hiMasks4Ok (hi : Fin 16) : Bool :=
  (List.finRange 16).all fun lo =>
    let n := 16 * hi.val + lo.val
    (popcount8 n != 4) || maskRowOk ⟨n, by omega⟩

private theorem hi_ok_0 : hiMasks4Ok 0 = true := by decide
private theorem hi_ok_1 : hiMasks4Ok 1 = true := by decide
private theorem hi_ok_2 : hiMasks4Ok 2 = true := by decide
private theorem hi_ok_3 : hiMasks4Ok 3 = true := by decide
private theorem hi_ok_4 : hiMasks4Ok 4 = true := by decide
private theorem hi_ok_5 : hiMasks4Ok 5 = true := by decide
private theorem hi_ok_6 : hiMasks4Ok 6 = true := by decide
private theorem hi_ok_7 : hiMasks4Ok 7 = true := by decide
private theorem hi_ok_8 : hiMasks4Ok 8 = true := by decide
private theorem hi_ok_9 : hiMasks4Ok 9 = true := by decide
private theorem hi_ok_10 : hiMasks4Ok 10 = true := by decide
private theorem hi_ok_11 : hiMasks4Ok 11 = true := by decide
private theorem hi_ok_12 : hiMasks4Ok 12 = true := by decide
private theorem hi_ok_13 : hiMasks4Ok 13 = true := by decide
private theorem hi_ok_14 : hiMasks4Ok 14 = true := by decide
private theorem hi_ok_15 : hiMasks4Ok 15 = true := by decide

private theorem hiMasks4Ok_all (hi : Fin 16) : hiMasks4Ok hi = true := by
  fin_cases hi
  · exact hi_ok_0
  · exact hi_ok_1
  · exact hi_ok_2
  · exact hi_ok_3
  · exact hi_ok_4
  · exact hi_ok_5
  · exact hi_ok_6
  · exact hi_ok_7
  · exact hi_ok_8
  · exact hi_ok_9
  · exact hi_ok_10
  · exact hi_ok_11
  · exact hi_ok_12
  · exact hi_ok_13
  · exact hi_ok_14
  · exact hi_ok_15

private theorem formula_checked :
    ∀ (R : Fin 256) (u : Fin 8), (labelSet R.val).card = 4 → ¬ R.val.testBit u.val →
    formula R u = symbolicDet 5 (symbolicArc.submatrix (Fin.cons u (labelAt R)) id) := by
  intro R u hR hu
  rw [card_labelSet] at hR
  let hi : Fin 16 := ⟨R.val / 16, by omega⟩
  let lo : Fin 16 := ⟨R.val % 16, by omega⟩
  have hlo := List.all_eq_true.mp (hiMasks4Ok_all hi) lo (List.mem_finRange lo)
  have hRval : (⟨16 * hi.val + lo.val, by omega⟩ : Fin 256) = R := Fin.ext (by dsimp [hi, lo]; omega)
  have hok : maskRowOk R = true := by
    have hpop : (popcount8 (16 * hi.val + lo.val) != 4) = false := by
      have : 16 * hi.val + lo.val = R.val := congrArg Fin.val hRval
      simp [this, hR]
    simpa only [hpop, Bool.false_or, hRval] using hlo
  have huok := List.all_eq_true.mp hok u (List.mem_finRange u)
  simp only [hu, Bool.false_or, beq_iff_eq] at huok
  rw [huok, ← rowsOf_submatrix_sym, fastDet_rowsOf]

theorem eval_formula (a b : Fin 5 → F) (R : Fin 256) (u : Fin 8)
    (hR : (labelSet R.val).card = 4) (hu : ¬ R.val.testBit u.val) :
    eval a b (formula R u) =
      ((systematicArc a b).submatrix (Fin.cons u (labelAt R)) id).det := by
  rw [formula_checked R u hR hu, eval_det, ← eval_arc a b]
  rfl

end MinorExpr

variable {F : Type*} [Field F] [DecidableEq F]

def systematicContribution (a b : Fin 5 → F) (R : Fin 256) (z : WitnessTerm F) : F :=
  if (z.2.1.val &&& R.val = z.2.1.val) ∧ ¬ R.val.testBit z.1.val then
    MinorExpr.eval a b (MinorExpr.formula R z.1) * z.2.2
  else 0

theorem systematicContribution_eq (a b : Fin 5 → F) (R : Fin 256)
    (hR : (labelSet R.val).card = 4) (z : WitnessTerm F) :
    systematicContribution a b R z = columnContribution (systematicArc a b) R hR z := by
  unfold systematicContribution columnContribution
  split_ifs with h
  · rw [MinorExpr.eval_formula _ _ _ _ hR h.2, cofactorDet_eq]
  · rfl

end TruthMines.Results.ChowdhuryArcMatrixRankSeparation
