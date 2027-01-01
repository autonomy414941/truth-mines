module

public import TruthMines.Results.FractionalSpectrum.Kernel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The token estimate is on all ordered pairs, including the
diagonal. Its majorant is supported only on identity and reversal.
We split off the constant and the centered one-token components.
What remains is the product of two centered kernels. -/

@[expose] public noncomputable section

open scoped Classical Matrix
open Finset Matrix
open TruthMines.Core.LinearAlgebra.PSDProducts TruthMines.Core.Combinatorics.Pentagon TruthMines.Core.Combinatorics.PentagonKernel
namespace TruthMines.Results.FractionalSpectrum

variable {I J : Type} {d : ℕ}

def mix (A : Mat I) (f g : J → I) (r : ℝ) : Mat J :=
  of fun i j => A (f i) (f j) + r * (A (f i) (g j) + A (g i) (f j)) +
    r^2 * A (g i) (g j)

theorem mix_psd [Fintype I] [Finite J] {A : Mat I} (h : A.PosSemidef)
    (f g : J → I) (r : ℝ) : (mix A f g r).PosSemidef := by
  let B : Matrix J I ℝ := of fun i j =>
    (if j = f i then 1 else 0) + r * (if j = g i then 1 else 0)
  have e (i : J) (j : I) : (B*A) i j = A (f i) j + r * A (g i) j := by
    simp [B, Matrix.mul_apply, add_mul, mul_ite, ite_mul, sum_add_distrib]
  convert h.mul_mul_conjTranspose_same B using 1
  ext i j
  rw [Matrix.mul_apply]
  simp_rw [e, conjTranspose_apply, star_trivial]
  simp [B, mix, mul_add, mul_ite, sum_add_distrib]
  ring

def centered (d : ℕ) := IdK (Token d) - flat (Token d) (1 / (2*d : ℝ))

theorem centered_psd (hd : 0 < d) : (centered d).PosSemidef := by
  let : NeZero (2*d) := ⟨by omega⟩
  simpa [centered, Token] using variance (Token d)

def residual (d : ℕ) : Mat (Oriented d) :=
  (centered d).submatrix Prod.fst Prod.fst ⊙ (centered d).submatrix Prod.snd Prod.snd

theorem residual_psd (hd : 0 < d) : (residual d).PosSemidef :=
  ((centered_psd hd).submatrix _).hadamard ((centered_psd hd).submatrix _)

def withFlip (A : Mat (Oriented d)) : Mat (Oriented d) :=
  of fun p q => A p q + 2/3 * A p q.swap

theorem residual_bound (hd : 0 < d) : (withFlip (residual d)).PosSemidef := by
  have h := residual_psd hd
  convert (h.add (mix_psd h id Prod.swap 1)).smul
    (by norm_num : (0 : ℝ) ≤ 1/3) using 1
  ext
  simp [withFlip, mix, residual]
  ring

def price (d : ℕ) : ℝ := 43/20 * (2*d)

def major (d : ℕ) : Mat (Oriented d) := price d • withFlip (IdK _)

def hitsMatrix (d : ℕ) : Mat (Oriented d) :=
  (IdK (Token d)).submatrix Prod.fst Prod.fst +
    (1/100 : ℝ) • mix (IdK (Token d)) Prod.fst Prod.snd 1

theorem hits_psd (d : ℕ) : (hitsMatrix d).PosSemidef :=
  ((IdK_psd _).submatrix _).add ((mix_psd (IdK_psd _) _ _ _).smul (by norm_num))

theorem price_pos (hd : 0 < d) : 0 < price d := by unfold price; positivity

theorem IdK_pair (p q : Oriented d) :
    IdK _ p q = IdK _ p.1 q.1 * IdK _ p.2 q.2 := by
  simp [IdK, Matrix.one_apply, Prod.ext_iff, ite_and]
  split_ifs <;> rfl

private theorem centered_bound (hd : 0 < d) :
    (major d - (hitsMatrix d + flat _ (2*beta / d)) -
        price d • withFlip (residual d)).PosSemidef := by
  have h := centered_psd hd
  have hp : (0 : ℝ) < d := by exact_mod_cast hd
  have he : 0 ≤ (43/12 - 26/25 - 4*beta) / (2*d) :=
    div_nonneg (by linarith [beta_ub]) (by positivity)
  have r := (h.submatrix (@Prod.fst (Token d) (Token d))).smul
    (by norm_num : (0 : ℝ) ≤ 29/400)
  have s := (h.submatrix (@Prod.snd (Token d) (Token d))).smul
    (by norm_num : (0 : ℝ) ≤ 109/450)
  have t := (mix_psd h (@Prod.fst (Token d) (Token d)) Prod.snd (4/3)).smul
    (by norm_num : (0 : ℝ) ≤ 427/400)
  convert ((r.add s).add t).add (flat_psd he) using 1
  ext p q
  simp only [major, price, hitsMatrix, residual, withFlip, mix, centered, flat_apply,
    of_apply, submatrix_apply, hadamard_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.add_apply, Matrix.sub_apply, IdK_pair, Prod.fst_swap, Prod.snd_swap]
  field_simp
  ring

theorem pair_bound (hd : 0 < d) :
    (major d - (hitsMatrix d + flat _ (2*beta / d))).PosSemidef := by
  simpa using (centered_bound hd).add ((residual_bound hd).smul (price_pos hd).le)

end TruthMines.Results.FractionalSpectrum
