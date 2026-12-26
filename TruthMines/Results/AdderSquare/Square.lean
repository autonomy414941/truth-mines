module

public import TruthMines.Results.AdderSquare.Statement
public import TruthMines.Results.AdderSquare.Tensor

/-!
# The phase transform of a self-convolution is a square up to a unit
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.AdderSquare

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.BinaryAdder

variable {n : ℕ}


namespace Param

variable (v : Param)

private theorem local_product (x y b : Bool) (k : Fin 3)
    (hk : k.val = x.toNat + y.toNat) :
    v.bit b x * v.bit b y = v.z b * v.phase b k := by
  cases x <;> cases y <;> fin_cases k <;> norm_num [bit, phase, v.z_pair] at *

private theorem product (u : Inputs 2 n) (w : Word n) :
    (∏ i, ∏ j, v.bit (w j) (u i j)) =
      (∏ j, v.z (w j)) * ∏ j, v.phase (w j) (output u j) := by
  rw [prod_comm, ← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  rw [Fin.prod_univ_two]
  exact v.local_product _ _ _ _ ((output_val u j).trans (Fin.sum_univ_two _))

private theorem sum_fibers (p : Laws 2 n) (f : Sums n → ℂ) :
    ∑ s, (mass (weights p) s : ℂ) * f s =
      ∑ u, (∏ i, ((p i).w (u i) : ℂ)) * f (output u) := by
  simp only [mass, weights, Complex.ofReal_sum, apply_ite Complex.ofReal, Complex.ofReal_prod,
    Complex.ofReal_zero, sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  simp

private theorem square (p : Law (Word n)) (w : Word n) :
    evaluate v.bit p.w w ^ 2 =
      (∏ j, v.z (w j)) * evaluate v.phase (mass (weights (copies p))) w := by
  have he : evaluate v.bit p.w w ^ 2 = ∏ _i : Fin 2, evaluate v.bit p.w w := by simp
  rw [he, evaluate, Fintype.prod_sum, evaluate, sum_fibers, mul_sum]
  apply sum_congr rfl
  intro u _
  rw [prod_mul_distrib, product]
  unfold copies BinaryAdder.copies
  ring

theorem modulus (p : Law (Word n)) (w : Word n) :
    ‖evaluate v.phase (mass (weights (copies p))) w‖ = ‖evaluate v.bit p.w w‖^2 := by
  have he := congrArg (fun z : ℂ ↦ ‖z‖) (v.square p w)
  simpa only [norm_pow, norm_mul, Complex.norm_prod, z_norm, prod_const_one, one_mul]
    using he.symm

/-- Sandwich the mean modulus between the binary lower bound and the
three-point operator estimate. -/
theorem size_lower (p : Law (Word n)) :
    (v.d / v.C)^n ≤ v.size (mass (weights (copies p))) := by
  let f := mass (weights (copies p))
  have hl : v.d ^ n ≤ (signs n).mean (fun w ↦ ‖evaluate v.phase f w‖) := by
    simpa only [f, modulus, p.total, one_pow, mul_one] using v.input_bound p.w
  have hu := (signs_sq (fun w ↦ ‖evaluate v.phase f w‖)).trans (v.output_bound f)
  have hc := v.C_pos
  have hf := v.size_nonneg f
  have h : (signs n).mean (fun w ↦ ‖evaluate v.phase f w‖) ≤ v.C^n * v.size f :=
    le_of_sq_le_sq hu (by positivity)
  rw [div_pow, div_le_iff₀ (pow_pos hc _), mul_comm]
  exact hl.trans h

end Param

end TruthMines.Results.AdderSquare
