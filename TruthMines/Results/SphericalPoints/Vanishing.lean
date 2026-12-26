module

public import TruthMines.Results.SphericalPoints.Integral

/-!
# Orders at the origin

Use the Euler derivative `X d/dX` to avoid truncated subtractions of
vanishing orders, including for simple roots.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints.Vanishing

variable {K : Type*} [Field K]

def E (a : ℕ) (f : K[X]) : K[X] := (a : K[X])*f + X*derivative f

lemma eval_E (a : ℕ) (f : K[X]) : eval 0 (E a f) = a * eval 0 f := by simp [E]

lemma euler (a : ℕ) (f : K[X]) :
    X * derivative (X^a * f) = X^a * E a f := by
  cases a with
  | zero => simp [E]
  | succ a =>
    rw [derivative_mul, derivative_X_pow, Nat.add_sub_cancel, E, map_natCast, pow_succ]
    ring

lemma euler_two (a : ℕ) (f : K[X]) : X^2 * derivative (derivative (X^a * f)) =
    X^a * (E a (E a f) - E a f) := by
  have he := congrArg (derivative (R := K)) (euler a f)
  rw [derivative_mul, derivative_X] at he
  linear_combination X*he - euler a f + euler a (E a f)

def J (m n a b : ℕ) (f g : K[X]) :=
  (m : K[X])*f*E b g - (n : K[X])*g*E a f

def H (n a : ℕ) (f : K[X]) :=
  (n : K[X])*f*(E a (E a f) - E a f) - (n-1 : K[X])*E a f^2

lemma jac_order (m n a b : ℕ) (f g : K[X]) :
    X * jac m n (X^a*f) (X^b*g) = X^(a+b)*J m n a b f g := by
  rw [jac, J, pow_add]
  linear_combination (m : K[X])*X^a*f*euler b g - (n : K[X])*X^b*g*euler a f

lemma hes_order (n a : ℕ) (f : K[X]) :
    X^2 * hes n (X^a*f) = X^(2*a)*H n a f := by
  rw [hes, H, pow_mul']
  linear_combination (n : K[X])*X^a*f*euler_two a f -
    (n-1 : K[X])*(X*derivative (X^a*f)+X^a*E a f)*euler a f

lemma eval_J (m n a b : ℕ) (f g : K[X]) : eval 0 (J m n a b f g) =
    ((m : K)*b - (n : K)*a)*eval 0 f*eval 0 g := by
  simp only [J, eval_sub, eval_mul, eval_natCast, eval_E]
  ring

lemma eval_H (n a : ℕ) (f : K[X]) : eval 0 (H n a f) =
    a*((a : K)-n)*eval 0 f^2 := by
  simp only [H, eval_sub, eval_mul, eval_natCast, eval_E, eval_pow, eval_one]
  ring

lemma order_le {a b : ℕ} {f g : K[X]} (he : X^a*f = X^b*g) (hg : eval 0 g ≠ 0) :
    a ≤ b := by
  by_contra! h
  have hi : g = X^(a-b)*f := by
    apply mul_left_cancel₀ (pow_ne_zero b X_ne_zero)
    rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h.le, he]
  exact hg (by rw [hi, eval_mul, eval_pow, eval_X, zero_pow (Nat.sub_pos_of_lt h).ne', zero_mul])

lemma factor {f : K[X]} (hf : f ≠ 0) (h₀ : eval 0 f = 0) :
    ∃ (a : ℕ) (g : K[X]), 0 < a ∧ a ≤ f.natDegree ∧ f = X^a*g ∧ eval 0 g ≠ 0 := by
  obtain ⟨g,he,hg⟩ := f.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hf 0
  refine ⟨f.rootMultiplicity 0,g,(rootMultiplicity_pos hf).mpr h₀,?_,?_,?_⟩
  · simpa [rootMultiplicity_eq_natTrailingDegree] using f.natTrailingDegree_le_natDegree
  · simpa using he
  · exact fun hz => hg (dvd_iff_isRoot.mpr hz)

end SphericalPoints.Vanishing
