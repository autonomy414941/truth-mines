module

public import TruthMines.ChowdhuryArcMatrixRankSeparation.Frame
public import TruthMines.ChowdhuryArcMatrixRankSeparation.NineCertificate

/-!
# Symbolic minors of the eight-point systematic array

Expansion along the first row reduces each nonzero minor to an expression in the
two parameter rows. The table records these expressions for each ordered minor,
and a finite identity checks it against symbolic cofactor expansion.
-/

@[expose] public section

open Matrix Finset TruthMines.ArcMatrix

namespace TruthMines.ChowdhuryArcMatrixRankSeparation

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

/-- Sparse cofactor formulas, indexed by the row mask and the omitted label. -/
def table : Array (Array MinorExpr) := #[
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
  #[zero, zero, zero, zero, one, one, (first 4), (second 4)],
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
  #[],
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
  #[],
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
  #[],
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
  #[],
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
  #[],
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
  #[],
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
  #[],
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
  #[],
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
  #[],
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
  #[],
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
  #[],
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
  #[],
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
  #[],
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
  #[],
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
  #[]]

def formula (R : Fin 256) (u : Fin 8) : MinorExpr :=
  ((table[R.val]?).getD #[])[u.val]?.getD .zero

set_option maxHeartbeats 0 in
set_option maxRecDepth 60000 in
private theorem formula_checked :
    ∀ (R : Fin 256) (u : Fin 8), (labelSet R.val).card = 4 → ¬ R.val.testBit u.val →
    formula R u = symbolicDet 5 (symbolicArc.submatrix (Fin.cons u (labelAt R)) id) := by
  decide +kernel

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

end TruthMines.ChowdhuryArcMatrixRankSeparation
