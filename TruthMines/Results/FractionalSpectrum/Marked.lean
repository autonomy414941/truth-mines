module

public import TruthMines.Results.FractionalSpectrum.PairMatrix
public import TruthMines.Results.FractionalSpectrum.Stars
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! For each letter, mark one of its two tokens. When the marks do
not agree, a common unmarked token still contributes a small amount. -/

@[expose] public noncomputable section

open scoped Classical Matrix
open Finset Matrix
open TruthMines.Core.LinearAlgebra.PSDProducts TruthMines.Core.Combinatorics.Pentagon TruthMines.Core.Combinatorics.PentagonKernel
namespace TruthMines.Results.FractionalSpectrum

variable {d : ℕ}

abbrev Marked (d : ℕ) := Site × Oriented d

def test (d : ℕ) : Mat (Marked d) := of fun x y =>
  IdK _ x.1 y.1 * hitsMatrix d x.2 y.2 + neighbors x.1 y.1 * (beta/d)

def limit (d : ℕ) : Mat (Marked d) := of fun x y => IdK _ x.1 y.1 * major d x.2 y.2

theorem test_bound (hd : 0 < d) : Sandwich (test d) (limit d) := by
  let f := @Prod.fst Site (Oriented d)
  let g := @Prod.snd Site (Oriented d)
  have h := ((IdK_psd Site).submatrix f).hadamard ((pair_bound hd).submatrix g)
  have hp := ((IdK_psd Site).submatrix f).hadamard ((hits_psd d).submatrix g)
  have hb : 0 ≤ beta / d := div_nonneg beta_pos.le (Nat.cast_nonneg _)
  constructor
  · convert h.add ((neighbors_bound.1.submatrix f).smul hb) using 1
    ext
    simp [f,g,test,limit]
    ring
  · convert ((h.add hp).add hp).add ((neighbors_bound.2.submatrix f).smul hb) using 1
    ext
    simp [f,g,test,limit]
    ring

theorem IdK_nonneg {I : Type} (x y : I) : 0 ≤ IdK I x y := by
  simp only [IdK, Matrix.one_apply]
  split <;> norm_num

theorem hits_eq (p q : Oriented d) : hitsMatrix d p q =
    IdK _ p.1 q.1 + (1/100)*(IdK _ p.1 q.1 + IdK _ p.1 q.2 +
      IdK _ p.2 q.1 + IdK _ p.2 q.2) := by
  simp [hitsMatrix,mix]
  ring

theorem hits_nonneg (p q : Oriented d) : 0 ≤ hitsMatrix d p q := by
  rw [hits_eq]
  have h := @IdK_nonneg (Token d)
  have := h p.1 q.1
  have := h p.1 q.2
  have := h p.2 q.1
  have := h p.2 q.2
  positivity

theorem hits_agree {p q : Oriented d} (e : p.1 = q.1) : 1 ≤ hitsMatrix d p q := by
  rw [hits_eq, show IdK _ p.1 q.1 = 1 by simp [IdK, Matrix.one_apply,e]]
  linarith [IdK_nonneg p.1 q.2, IdK_nonneg p.2 q.1, IdK_nonneg p.2 q.2]

theorem hits_meet {p q : Oriented d} {i : Token d}
    (hp : p.1 = i ∨ p.2 = i) (hq : q.1 = i ∨ q.2 = i) :
    1/100 ≤ hitsMatrix d p q := by
  rw [hits_eq]
  have a := IdK_nonneg p.1 q.1
  have b := IdK_nonneg p.1 q.2
  have c := IdK_nonneg p.2 q.1
  have e := IdK_nonneg p.2 q.2
  have u (x y : Token d) (hx : x = i) (hy : y = i) : IdK _ x y = 1 := by simp [IdK, Matrix.one_apply,hx,hy]
  rcases hp with h|h <;> rcases hq with k|k <;> linarith [u _ _ h k]

theorem test_nonneg (x y : Marked d) : 0 ≤ test d x y := by
  have := IdK_nonneg x.1 y.1
  have := hits_nonneg x.2 y.2
  have := neighbors_pos x.1 y.1
  have := beta_pos
  simp only [test,of_apply]
  positivity

theorem test_eq (x y : Marked d) (h : x.1 = y.1) :
    test d x y = hitsMatrix d x.2 y.2 := by simp [test,IdK, Matrix.one_apply,neighbors, SimpleGraph.adjMatrix_apply,h]

theorem test_near (x y : Marked d) (h : Near x.1 y.1) :
    test d x y = beta/d := by simp [test,IdK, Matrix.one_apply,neighbors, SimpleGraph.adjMatrix_apply,h, near_ne _ _ h]

theorem limit_nonneg (x y : Marked d) : 0 ≤ limit d x y := by
  have := IdK_nonneg x.1 y.1
  have := IdK_nonneg x.2 y.2
  have := IdK_nonneg x.2 y.2.swap
  simp only [limit,major,Matrix.smul_apply,smul_eq_mul,withFlip,of_apply,price]
  positivity

theorem limit_symm (x y : Marked d) : limit d x y = limit d y x := by
  have h : x.2 = y.2.swap ↔ y.2 = x.2.swap := by
    constructor <;> intro e <;> simp [e]
  simp only [limit,major,Matrix.smul_apply,smul_eq_mul,withFlip,of_apply]
  rw [IdK_symm x.1, IdK_symm x.2 y.2]
  simp [IdK, Matrix.one_apply,h]

theorem limit_le (hd : 0 < d) (x y : Marked d) (h : y.2.1 ≠ y.2.2) :
    limit d x y ≤ price d := by
  have hp := price_pos hd
  simp only [limit,major,Matrix.smul_apply,smul_eq_mul,withFlip,of_apply,IdK, Matrix.one_apply]
  have hn : y.2 ≠ y.2.swap := fun e => h (congrArg Prod.fst e)
  split_ifs <;> first | (exfalso; apply hn; grind) | linarith

theorem limit_support {x y : Marked d} (h : limit d x y ≠ 0) :
    x.1 = y.1 ∧ (x.2 = y.2 ∨ x.2 = y.2.swap) := by
  simp only [limit,major,Matrix.smul_apply,smul_eq_mul,withFlip,of_apply,IdK, Matrix.one_apply] at h
  split_ifs at h <;> simp_all

end TruthMines.Results.FractionalSpectrum
