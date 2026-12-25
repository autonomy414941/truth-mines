module

public import TruthMines.Results.DiffusionSingularity.Approximate

@[expose] public noncomputable section

namespace TruthMines.Results.DiffusionSingularity

namespace Cone
variable {Ω : Type} {P : Cone Ω} {x : Ω → ℝ}

/-! Completing the square is unavailable in a cone where squares
of arbitrary signed polynomials need not be positive. Instead use
the same two-sided geometric truncation as in the reciprocal estimate. -/

private lemma first_truncation (hx : P.Bound x 0 1) (n : ℕ) :
    P (C (n : ℝ)*x*x + x*(1-x)^n - x) := by
  have hw : P.Bound (1-x) 0 1 := by
    apply ((P.bound_self 1).sub hx).weaken <;> norm_num
  induction n with
  | zero => simp
  | succ n ih =>
    have hu := (hw.pow_upper le_rfl n).hi
    rw [one_pow,c_one] at hu
    apply P.of_ring (P.add ih (P.mul (P.mul (hx.nonneg le_rfl) (hx.nonneg le_rfl)) hu))
    intro i
    rw [pow_succ]
    simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply, Pi.sub_apply, c_apply, Nat.cast_succ]
    ring

private lemma last_truncation (hx : P.Bound x 0 1) (n : ℕ) :
    P (1-(1-x)^(n+1)-C ((n:ℝ)+1)*x*(1-x)^n) := by
  have hw : P (1-x) := hx.hi
  induction n with
  | zero =>
    simp only [pow_zero,pow_one,Nat.cast_zero,zero_add,c_one,one_mul,mul_one,sub_sub_cancel,
      sub_self]
    exact P.zero
  | succ n ih =>
    have hw' : P.Bound (1-x) 0 1 := by
      apply ((P.bound_self 1).sub hx).weaken <;> norm_num
    have hu := (hw'.pow_upper le_rfl (n+1)).hi
    rw [one_pow,c_one] at hu
    apply P.of_ring (P.add (P.mul hw ih) (P.mul (hx.nonneg le_rfl) hu))
    intro i
    rw [pow_succ _ (n+1), pow_succ _ n]
    simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply, Pi.sub_apply, c_apply, Nat.cast_succ]
    ring

/-- A certificate for a linear term controlled by a quadratic and a
small constant, with the truncation chosen before specializing n. -/
theorem Bound.linear_quadratic (hx : P.Bound x 0 2) (n : ℕ) :
    P (C (2/((n:ℝ)+1)) + C ((n:ℝ)/2)*x*x - x) := by
  let y := C (1/2)*x
  have hy : P.Bound y 0 1 := by
    apply (hx.scale (show (0:ℝ) ≤ 1/2 by norm_num)).weaken <;> norm_num
  have hp : 0 < (n:ℝ)+1 := by positivity
  have he := P.add (last_truncation hy n) (P.pow (show P (1-y) from hy.hi) (n+1))
  have hf : P (C (1/((n:ℝ)+1)) - y*(1-y)^n) := by
    apply P.of_ring (P.scale (inv_pos.mpr hp).le he)
    intro i
    simp only [Pi.mul_apply, Pi.add_apply, Pi.one_apply, Pi.sub_apply, c_apply]
    field_simp
    ring
  apply P.of_ring (P.scale (show (0:ℝ) ≤ 2 by norm_num) (P.add (first_truncation hy n) hf))
  intro i
  simp only [y,Pi.mul_apply,Pi.add_apply,Pi.sub_apply,c_apply]
  ring

end Cone

end TruthMines.Results.DiffusionSingularity
