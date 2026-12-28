module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith


/-!
# Degree growth under the odd coefficient equations

Completing the square in a polynomial quadratic in one variable gives four equations
for three odd coefficients. The diagonal maps preserve degree in characteristic zero.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- The diagonal term in each odd row after clearing denominators. -/
def diagonal (r : ℕ) (u : K[X]) : K[X] :=
  2 * (X * derivative u) - (r : K[X]) * u

theorem coeff_diagonal (r k : ℕ) (u : K[X]) :
    (diagonal r u).coeff k = (2 * (k : K) - (r : K)) * u.coeff k := by
  have h : (X * derivative u).coeff k = u.coeff k * k := by
    cases k <;> simp [coeff_derivative]
  rw [diagonal, coeff_sub, coeff_ofNat_mul, coeff_natCast_mul, h]
  ring

theorem diagonal_degree {r : ℕ} (hr : Odd r) (u : K[X]) :
    (diagonal r u).natDegree = u.natDegree := by
  by_cases hu : u = 0
  · simp [hu, diagonal]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [coeff_diagonal, coeff_eq_zero_of_natDegree_lt hk, mul_zero]
  rw [coeff_diagonal, coeff_natDegree]
  refine mul_ne_zero (sub_ne_zero.mpr ?_) (leadingCoeff_ne_zero.mpr hu)
  intro h
  have h' : 2 * u.natDegree = r := by exact_mod_cast h
  obtain ⟨l, hl⟩ := hr
  omega

theorem diagonal_zero {r : ℕ} (hr : Odd r) {u : K[X]} (h : diagonal r u = 0) :
    u = 0 := by
  ext k
  have hh := coeff_diagonal r k u
  rw [h, coeff_zero, eq_comm] at hh
  refine (mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr ?_)
  intro he
  have h' : 2 * k = r := by exact_mod_cast he
  obtain ⟨l, hl⟩ := hr
  omega

/-- Four even coefficients of the Jacobian, in terms of three odd coefficients of
the second component in the centered variable. -/
structure Ladder (A E₆ E₄ E₂ E₀ u v w : K[X]) : Prop where
  top : diagonal 7 u = E₆
  next : diagonal 9 v = E₄ + 5 * (A * u)
  lower : diagonal 11 w = E₂ + 3 * (A * v)
  last : -(A * w) = E₀

variable {A E₆ E₄ E₂ E₀ u v w : K[X]}

theorem Ladder.obstruction (h : Ladder A E₆ E₄ E₂ E₀ u v w) (ha : 0 < A.natDegree)
    (hv : v ≠ 0) (h₂ : E₂.natDegree < A.natDegree + v.natDegree)
    (h₀ : E₀.natDegree < A.natDegree + (A.natDegree + v.natDegree)) : False := by
  have hA := ne_zero_of_natDegree_gt ha
  have hdeg : (3 * (A * v)).natDegree = A.natDegree + v.natDegree := by
    rw [natDegree_mul (by norm_num : (3 : K[X]) ≠ 0) (mul_ne_zero hA hv), natDegree_ofNat,
      zero_add, natDegree_mul hA hv]
  have dw := diagonal_degree (r := 11) (by decide) w
  rw [h.lower, natDegree_add_eq_right_of_natDegree_lt (hdeg.symm ▸ h₂), hdeg] at dw
  have hw : w ≠ 0 := ne_zero_of_natDegree_gt (n := 0) (by omega)
  rw [← h.last, natDegree_neg, natDegree_mul hA hw] at h₀
  omega

theorem Ladder.top_zero (h : Ladder A E₆ E₄ E₂ E₀ u v w) (ha : 0 < A.natDegree)
    (h₄ : E₄.natDegree < A.natDegree + E₆.natDegree)
    (h₂ : E₂.natDegree < 2 * A.natDegree + E₆.natDegree)
    (h₀ : E₀.natDegree < 3 * A.natDegree + E₆.natDegree) : E₆ = 0 := by
  by_contra hne
  have hA := ne_zero_of_natDegree_gt ha
  have hu : u ≠ 0 := fun e => hne (by simp [← h.top, e, diagonal])
  have du := diagonal_degree (r := 7) (by decide) u
  rw [h.top] at du
  have hdeg : (5 * (A * u)).natDegree = A.natDegree + E₆.natDegree := by
    rw [natDegree_mul (by norm_num : (5 : K[X]) ≠ 0) (mul_ne_zero hA hu), natDegree_ofNat,
      zero_add, natDegree_mul hA hu, du]
  have dv := diagonal_degree (r := 9) (by decide) v
  rw [h.next, natDegree_add_eq_right_of_natDegree_lt (hdeg.symm ▸ h₄), hdeg] at dv
  exact h.obstruction ha (ne_zero_of_natDegree_gt (n := 0) (by omega)) (by omega) (by omega)

end
end TruthMines.JacobianF11
