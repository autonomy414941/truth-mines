import TruthMines.AlternatingRank.Polar
import TruthMines.Core.NumberTheory.Transcendence.Shared.KroneckerRank
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-! Communication rank and binary contraction ranks. Differencing squares
the rank bound by restriction of a tensor square. A quadratic phase
contains a full character table on the image of the polar matrix. -/

open Matrix
open scoped Kronecker
open TruthMines.Core.NumberTheory.Transcendence.MatrixApprox

namespace TruthMines.AlternatingRank

noncomputable section

def signBit (a : Bit) : ℝ := if a = 0 then 1 else -1

theorem sign_add (a b : Bit) : signBit (a+b) = signBit a * signBit b := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp [signBit, CharTwo.add_self_eq_zero]

theorem sign_mul_self (a : Bit) : signBit a * signBit a = 1 := by
  rw [← sign_add, CharTwo.add_self_eq_zero]
  simp [signBit]

variable {ι : Type*}

def xorTable (f : Bits ι → Bit) : Matrix (Bits ι) (Bits ι) ℝ :=
  of fun x y => signBit (f (x+y))

variable [Fintype ι] [DecidableEq ι]

theorem rank_affine (f : Bits ι → Bit) (A : Bits ι →ₗ[Bit] Bits ι) (b : Bits ι) :
    (xorTable (fun y => f (A y + b))).rank ≤ (xorTable f).rank := by
  have he : xorTable (fun y => f (A y + b)) =
      (xorTable f).submatrix (fun x => A x) (fun y => A y + b) := by
    ext x y
    simp [xorTable, add_assoc]
  rw [he]
  exact Matrix.rank_submatrix_le _ _ _

theorem delta_rank (f : Bits ι → Bit) (a : Bits ι) :
    (xorTable (delta a f)).rank ≤ (xorTable f).rank ^ 2 := by
  have he : xorTable (delta a f) =
      (xorTable f ⊗ₖ xorTable f).submatrix (fun x => (x,x)) (fun y => (y+a,y)) := by
    ext x y
    simp [xorTable, delta, add_assoc, sign_add]
  rw [he, sq, ← rank_kronecker]
  exact Matrix.rank_submatrix_le _ _ _

theorem diff_rank (f : Bits ι → Bit) (l : List (Bits ι)) :
    (xorTable (diff l f)).rank ≤ (xorTable f).rank ^ (2^l.length) := by
  induction l with
  | nil => simp [diff]
  | cons a l ih =>
    rw [diff, List.length_cons, pow_succ, pow_mul]
    exact (delta_rank _ _).trans (Nat.pow_le_pow_left ih _)

private theorem character_cancel (v : Bits ι) (h : v ≠ 0) :
    ∑ x : Bits ι, signBit (x ⬝ᵥ v) = 0 := by
  obtain ⟨i,hi⟩ : ∃ i, v i ≠ 0 := not_forall.mp (fun h' => h (funext h'))
  have hh := Equiv.sum_comp (Equiv.addRight (Pi.single i (1 : Bit) : Bits ι))
    (fun x : Bits ι => signBit (x ⬝ᵥ v))
  simp only [Equiv.coe_addRight, add_dotProduct, single_dotProduct, one_mul, sign_add,
    show signBit (v i) = -1 from ite_eq_right hi, mul_neg, mul_one, Finset.sum_neg_distrib] at hh
  linarith

private theorem characters (W : Submodule Bit (Bits ι)) [Fintype W] :
    Fintype.card W ≤ (Matrix.of fun (x : Bits ι) (v : W) => signBit (x ⬝ᵥ v.val)).rank := by
  let M := Matrix.of fun (x : Bits ι) (v : W) => signBit (x ⬝ᵥ v.val)
  let c : ℝ := Fintype.card (Bits ι)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hg : Mᵀ * M = c • (1 : Matrix W W ℝ) := by
    ext v w
    by_cases h : v = w
    · subst w
      simp [mul_apply, M, sign_mul_self, c]
    · have hne : v.val + w.val ≠ 0 := by
        intro he
        exact h (Subtype.ext (funext fun i => CharTwo.add_eq_zero.mp (congrFun he i)))
      simpa [mul_apply, M, dotProduct_add, sign_add, Matrix.one_apply, h] using
        character_cancel (v.val + w.val) hne
  have hl := Matrix.rank_mul_le_right Mᵀ M
  rw [hg, Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero hc),
    Matrix.rank_one] at hl
  exact hl

theorem polar_rank (f : Bits ι → Bit) (l : List (Bits ι)) (h : Degree f (l.length+2)) :
    2 ^ (gram f l).rank ≤ (xorTable (diff l f)).rank := by
  classical
  let W := (gram f l).mulVecLin.range
  have reps : ∀ w : W, ∃ y : Bits ι, gram f l *ᵥ y = w.val := fun w => w.property
  choose r hr using reps
  let g := diff l f
  let D := diagonal (fun x : Bits ι => signBit (g x))
  let E := diagonal (fun w : W => signBit (g (r w) + g 0))
  let H := (xorTable g).submatrix id r
  have he : (Matrix.of fun (x : Bits ι) (w : W) => signBit (x ⬝ᵥ w.val)) = D * H * E := by
    ext x w
    rw [Matrix.of_apply, ← hr w, polar_eq f l h, Matrix.mul_diagonal, Matrix.diagonal_mul]
    change signBit (g (x+r w) + g x + (g (r w) + g 0)) =
      signBit (g x) * signBit (g (x+r w)) * signBit (g (r w) + g 0)
    rw [sign_add, sign_add, mul_comm (signBit (g x))]
  have hh := characters W
  rw [he, Module.card_eq_pow_finrank (K := Bit), show Fintype.card Bit = 2 from ZMod.card 2] at hh
  exact hh.trans ((Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans
    (Matrix.rank_submatrix_le (xorTable g) id r)))

/-- For log-rank, using a ceiling on log₂ r avoids all real logarithms. -/
theorem binary_contraction (f : Bits ι → Bit) (l : List (Bits ι))
    (h : Degree f (l.length+2)) (b : ℕ) (hb : (xorTable f).rank ≤ 2^b) :
    (gram f l).rank ≤ 2^l.length * b := by
  have hh := (polar_rank f l h).trans ((diff_rank f l).trans (Nat.pow_le_pow_left hb _))
  rw [← pow_mul, mul_comm b] at hh
  by_contra! hlt
  exact (not_lt.mpr hh) (Nat.pow_lt_pow_right (by decide : 1 < 2) hlt)

end

end TruthMines.AlternatingRank
