module

public import TruthMines.Results.JacobianF11.Expansion


/-!
# The exact finite system of polynomial rows
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open Polynomial

noncomputable section

variable {K : Type*} [Field K]

/-- Eight exact row equations. The polynomial variable in each row is Y. -/
structure Balance (p t : K[X]) (g : ℤ → K[X]) (a b d e l u : K) : Prop where
  r0 : p * derivative (g 0) - derivative t * g 1 = C e
  r1 : 2 * X * derivative (g 0) + p * derivative (g 1) -
    derivative p * g 1 - 2 * derivative t * g 2 = C d
  r2 : 2 * X * derivative (g 1) - g 1 + p * derivative (g 2) -
    2 * derivative p * g 2 - 3 * derivative t * g 3 = C b * C u
  r3 : 2 * X * derivative (g 2) - 2 * g 2 + p * derivative (g 3) -
    3 * derivative p * g 3 - 4 * derivative t * g 4 = C a * C u ^ 2 + C b * C l
  r4 : 2 * X * derivative (g 3) - 3 * g 3 + p * derivative (g 4) -
    4 * derivative p * g 4 - 5 * derivative t * g 5 = 2 * C a * C l * C u + C b * X
  r5 : 2 * X * derivative (g 4) - 4 * g 4 + p * derivative (g 5) -
    5 * derivative p * g 5 - 6 * derivative t * g 6 = C a * (C l ^ 2 + 2 * C u * X)
  r6 : 2 * X * derivative (g 5) - 5 * g 5 + p * derivative (g 6) -
    6 * derivative p * g 6 = 2 * C a * C l * X
  r7 : 2 * X * derivative (g 6) - 6 * g 6 = C a * X ^ 2

theorem Reduced.balance {m : ℕ} {P Q : TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY K}
    {a b d e l u : K} (h : Reduced m P Q a b d e l u) (hf : row P 2 = X) :
    Balance (row P 1) (row P 0) (row Q) a b d e l u := by
  have hrow (k : ℤ) := quadratic_row h.hp h.bp Q k
  have hz : row Q (-1) = 0 := row_below h.hq (by decide)
  have h₇ : row Q 7 = 0 := row_above h.bq (by decide)
  have h₈ : row Q 8 = 0 := row_above h.bq (by decide)
  constructor
  · have hr := hrow 0
    rw [h.jac, rhs_row, hf] at hr
    norm_num [target, map_ofNat, hz] at hr
    linear_combination -hr
  · have hr := hrow 1
    rw [h.jac, rhs_row, hf] at hr
    norm_num [target, map_ofNat] at hr
    linear_combination -hr
  · have hr := hrow 2
    rw [h.jac, rhs_row, hf] at hr
    norm_num [target, map_ofNat] at hr
    linear_combination -hr
  · have hr := hrow 3
    rw [h.jac, rhs_row, hf] at hr
    norm_num [target, map_ofNat] at hr
    linear_combination -hr
  · have hr := hrow 4
    rw [h.jac, rhs_row, hf] at hr
    norm_num [target, map_ofNat] at hr
    linear_combination -hr
  · have hr := hrow 5
    rw [h.jac, rhs_row, hf] at hr
    norm_num [target, map_ofNat] at hr
    linear_combination -hr
  · have hr := hrow 6
    rw [h.jac, rhs_row, hf] at hr
    norm_num [target, map_ofNat, h₇] at hr
    linear_combination -hr
  · have hr := hrow 7
    rw [h.jac, rhs_row, hf] at hr
    norm_num [target, map_ofNat, h₇, h₈] at hr
    linear_combination -hr

end
end TruthMines.JacobianF11
