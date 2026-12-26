module

public import TruthMines.Results.AdderSquare.Rows
public import Mathlib.Analysis.Complex.Basic

/-!
# Evaluation at independent conjugate phases
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderSquare

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.BinaryAdder

abbrev Sums (n : ℕ) := Output 2 n

variable {n : ℕ}

/-- The uniform law on phase choices. -/
def signs (n : ℕ) := Law.uniform (Word n)

theorem signs_cons (f : Word (n+1) → ℝ) :
    (signs (n+1)).mean f =
      (signs n).mean (fun w ↦ (f (Fin.cons true w) + f (Fin.cons false w))/2) := by
  rw [Law.mean, BinaryAdder.sum_cons, Fintype.sum_bool, ← sum_add_distrib, Law.mean]
  apply sum_congr rfl
  intro w _
  simp only [signs, Law.uniform, Word, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    pow_succ, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, mul_inv_rev]
  ring

theorem signs_sq (f : Word n → ℝ) :
    (signs n).mean f ^ 2 ≤ (signs n).mean (fun w ↦ f w ^ 2) := by
  let L := signs n
  let m := L.mean f
  have hh := L.mean_nonneg (f := fun w ↦ f w^2 - 2*m*f w + m^2)
    (fun w ↦ by linarith only [sq_nonneg (f w - m)])
  rw [L.add, L.sub, L.mul, L.const] at hh
  unfold m at hh
  change L.mean f ^ 2 ≤ _
  linarith

namespace Param

variable (v : Param)

def z (b : Bool) : ℂ := v.c + (if b then v.s else -v.s) * Complex.I

def phase (b : Bool) (k : Fin 3) : ℂ :=
  if k = 0 then v.z b else if k = 1 then 1 else v.z (!b)

def bit (b x : Bool) : ℂ := if x then 1 else v.z b

theorem z_norm (b : Bool) : ‖v.z b‖ = 1 := by
  have he : ‖v.z b‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    cases b <;> simp [z] <;> linarith only [v.unit]
  nlinarith [norm_nonneg (v.z b)]

theorem z_pair (b : Bool) : v.z b * v.z (!b) = 1 := by
  have he : (v.c:ℂ)^2 + (v.s:ℂ)^2 = 1 := by exact_mod_cast v.unit
  cases b <;> simp [z] <;>
    linear_combination he - (v.s:ℂ)^2 * Complex.I_sq

theorem energy (x y : ℂ) :
    (‖x + Complex.I * y‖^2 + ‖x - Complex.I * y‖^2)/2 = ‖x‖^2 + ‖y‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub, Complex.normSq_mul,
    Complex.normSq_I]
  ring

theorem binary_energy (x y : ℂ) :
    v.d * ‖x+y‖^2 ≤ (‖x + v.z true * y‖^2 + ‖x + v.z false * y‖^2)/2 := by
  have he : (‖x + v.z true * y‖^2 + ‖x + v.z false * y‖^2)/2 =
      v.d * ‖x+y‖^2 + (1-v.d) * ‖x-y‖^2 := by
    simp only [Complex.sq_norm, Complex.normSq_add, Complex.normSq_sub, Complex.normSq_mul]
    have hn (b) : Complex.normSq (v.z b) = 1 := by simp [Complex.normSq_eq_norm_sq, v.z_norm]
    simp only [hn]
    simp [z, Complex.mul_re, Complex.mul_im, d]
    ring
  rw [he]
  exact le_add_of_nonneg_right (mul_nonneg (by unfold d; linarith [v.c_lt]) (sq_nonneg _))

end Param

end TruthMines.Results.AdderSquare
