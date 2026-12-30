module

public import TruthMines.Results.DyadicFractions.TensorAction

/-!
# Polynomial transport along a backward step

The new coefficients come from substitution of the square and
multiplication by the block matrix of the intervening digits.
Taking maximal minors commutes with this construction up to the
predictable common factor.
-/

@[expose] public section
noncomputable section

namespace TruthMines.DyadicFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology

open TruthMines.Core.NumberTheory.ContinuedFractions TruthMines.SparseFractions Matrix

variable {J K : Type} [Fintype J] [Field K]

variable {r : ℕ} {t : K} {A : J → Prop} {H : SystemOf (Coord J) r K[X]} {P : ArrayOf J r K}

open Polynomial

def block (x t : K) (A : J → Prop) : Tensor J K :=
  pack (fun _ => torus x) * act A (shock t)

def shift (t : K) (A : J → Prop) (v : Bits J → K[X]) (b : Bits J) : K[X] :=
  X ^ level b * ∑ c, C (act A (shock t) b c) * expand K 2 (v c)

def pull (t : K) (A : J → Prop) (H : SystemOf (Coord J) r K[X]) : SystemOf (Coord J) r K[X] :=
  fun p i => shift t A (fun c => H (p.1,c) i) p.2

theorem shift_eval (t : K) (A : J → Prop) (v : Bits J → K[X]) (b : Bits J) (x : K) :
    (shift t A v b).eval x =
      x ^ level b * (act A (shock t) *ᵥ fun c => (v c).eval (x^2)) b := by
  simp only [shift,eval_mul,eval_pow,eval_X,eval_finsetSum,eval_C,expand_eq_comp_X_pow,eval_comp]
  rfl

theorem pull_eval (H : SystemOf (Coord J) r K[X]) (A : J → Prop) (t x : K) :
    atX (pull t A H) x = mix (block x t A) (atX H (x^2)) := by
  funext p i
  rw [block,mix_mul,diagonal_pack]
  change (shift t A (fun c => H (p.1,c) i) p.2).eval x =
    (diagonal (fun b => x ^ level b) *ᵥ
      fun b => mix (act A (shock t)) (atX H (x^2)) (p.1,b) i) p.2
  rw [shift_eval,Matrix.mulVec_diagonal]
  rfl

theorem minor_pull (H : SystemOf (Coord J) r K[X]) (A : J → Prop) (t x : K)
    (o : Rows J r) (b : Bits (Slots J r)) :
    (minor (pull t A H) (select o b)).eval x =
      x ^ level b * (act (duplicate r A) (shock t) *ᵥ
        fun c => (minor H (select o c)).eval (x^2)) b := by
  rw [← atX_minor,pull_eval,block,mix_mul,minor_torus,minor_act]
  simp only [atX_minor]

theorem pull_factor [CharZero K] {d : K[X]} (hd : ∀ c, minor H c = d * listOf P c)
    (A : J → Prop) (t : K) (o : Rows J r) (b : Bits (Slots J r)) :
    minor (pull t A H) (select o b) = expand K 2 d * shift t (duplicate r A) (P o) b := by
  apply Polynomial.funext
  intro x
  rw [minor_pull,eval_mul,shift_eval,expand_eq_comp_X_pow,eval_comp,eval_pow,eval_X]
  simp only [hd,eval_mul]
  have he : (fun c => d.eval (x^2) * (listOf P (select o c)).eval (x^2)) =
      d.eval (x^2) • (fun c => (P o c).eval (x^2)) := rfl
  rw [he,mulVec_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm]
  congr 3; exact Subsingleton.elim _ _

end TruthMines.DyadicFractions
