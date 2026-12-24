module

public import TruthMines.MixedRamification.Lorentz
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Half-turns in the upper half-plane

A positive vector for the Lorentz form determines a real Möbius
involution. Its fixed point has positive imaginary part and the
denominator never vanishes on the upper half-plane.
-/

@[expose] public section

namespace TruthMines.MixedRamification

open Matrix
open scoped Matrix

noncomputable section

namespace Family

open scoped ComplexConjugate

def discriminant (x : Fin 3 → ℝ) : ℝ := x 0^2 - x 1^2 - x 2^2

def den (x : Fin 3 → ℝ) (z : ℂ) := ((x 0 : ℂ) + x 1)*z - x 2

def num (x : Fin 3 → ℝ) (z : ℂ) := (x 2 : ℂ)*z - ((x 0 : ℂ) - x 1)

def half (x : Fin 3 → ℝ) (z : ℂ) := num x z / den x z

variable {x : Fin 3 → ℝ} (hx : 0 < discriminant x)

include hx

theorem sum_ne : x 0 + x 1 ≠ 0 := by
  intro e
  unfold discriminant at hx
  rw [show x 0 = -x 1 by linarith] at hx
  nlinarith [sq_nonneg (x 2)]

theorem den_nonzero {z : ℂ} (hz : 0 < z.im) : den x z ≠ 0 := by
  intro e
  have h := congrArg Complex.im e
  simp [den] at h
  exact hz.ne' (h.resolve_left (sum_ne hx))

theorem to_upper {z : ℂ} (hz : 0 < z.im) : 0 < (half x z).im := by
  have he : (half x z).im = discriminant x * z.im / Complex.normSq (den x z) := by
    rw [half, Complex.div_im]
    simp only [num, den, Complex.sub_im, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im, discriminant]
    ring
  rw [he]
  exact div_pos (mul_pos hx hz) (Complex.normSq_pos.mpr (den_nonzero hx hz))

theorem automorphy {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (half x) ((discriminant x : ℂ) / (den x z)^2) z := by
  have hn : HasDerivAt (num x) (x 2 : ℂ) z := by
    unfold num
    simpa only [mul_one] using! (((hasDerivAt_id' z).const_mul (x 2 : ℂ)).sub_const
      ((x 0 : ℂ) - x 1))
  have hd : HasDerivAt (den x) ((x 0 : ℂ) + x 1) z := by
    unfold den
    simpa only [mul_one] using! (((hasDerivAt_id' z).const_mul ((x 0 : ℂ) + x 1)).sub_const
      (x 2 : ℂ))
  have e : (x 2 : ℂ)*den x z - num x z*((x 0 : ℂ) + x 1) = discriminant x := by
    unfold den num discriminant
    push_cast
    ring
  rw [← e]
  exact hn.div hd (den_nonzero hx hz)

theorem twice {z : ℂ} (hz : 0 < z.im) : half x (half x z) = z := by
  have e := den_nonzero hx (to_upper hx hz)
  rw [half, div_eq_iff e]
  have he := den_nonzero hx hz
  have hh : half x z * den x z = num x z := div_mul_cancel₀ _ he
  unfold num den at hh ⊢
  linear_combination -hh

theorem centre :
    ∃ z : ℂ, 0 < z.im ∧ half x z = z ∧ den x z ^ 2 = -(discriminant x : ℂ) := by
  let b := x 0 + x 1
  let d := Real.sqrt (discriminant x / b^2)
  have hb : b ≠ 0 := sum_ne hx
  have hd : 0 < d := Real.sqrt_pos_of_pos (div_pos hx (sq_pos_of_ne_zero hb))
  have he : d^2 = discriminant x / b^2 :=
    Real.sq_sqrt (div_pos hx (sq_pos_of_ne_zero hb)).le
  let z : ℂ := (x 2 : ℂ) / (b : ℂ) + (d : ℂ)*Complex.I
  have hz : 0 < z.im := by simp [z, ← Complex.ofReal_div, hd]
  have hbc : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have eq : den x z = (b : ℂ)*(d : ℂ)*Complex.I := by
    unfold den
    rw [← Complex.ofReal_add]
    change (b : ℂ) * ((x 2 : ℂ) / (b : ℂ) + (d : ℂ)*Complex.I) - x 2 = _
    field_simp
    ring
  have e : den x z ^ 2 = -(discriminant x : ℂ) := by
    rw [eq, mul_pow, Complex.I_sq, ← Complex.ofReal_mul, ← Complex.ofReal_pow, mul_pow, he]
    field_simp
  refine ⟨z,hz,?_,e⟩
  rw [half, div_eq_iff (den_nonzero hx hz)]
  apply mul_left_cancel₀ hbc
  unfold b
  unfold num den
  unfold den discriminant at e
  push_cast at e ⊢
  linear_combination -e

end Family

end

end TruthMines.MixedRamification
