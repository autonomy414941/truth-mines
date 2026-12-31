module

public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Coefficients
public import TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity.Transgression
import Mathlib.Tactic.Abel

/-!
# The trace difference across a small extension

Only a single occurrence of the kernel error can contribute. The two
curvatures need not commute with one another or with their difference.
Cyclicity joins the surviving ordered terms after the expansion.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity

open TensorProduct

variable {K B R : Type*} [Field K] [CommRing B] [Algebra K B] [Ring R] [Algebra K R]
  {m J : Ideal B} {f a b : B ⊗[K] R}

private theorem power_step (h : m * J = ⊥)
    (ha : a - f ∈ coefficients m (⊤ : Submodule K R))
    (hb : b - f ∈ coefficients m (⊤ : Submodule K R))
    (hab : a - b ∈ coefficients J (⊤ : Submodule K R)) (n : ℕ) :
    a^(n+1)-b^(n+1) = (a^n-b^n)*f + f^n*(a-b) := by
  have e := coefficients.kill h (coefficients.pow_difference ha n) hab
  rw [sub_mul, sub_eq_zero] at e
  have e' := coefficients.kill (show J * m = ⊥ by rwa [mul_comm])
    (coefficients.pow_difference hab n) hb
  rw [mul_sub, sub_eq_zero] at e'
  rw [← e, ← e', sub_mul, mul_sub, pow_succ, pow_succ]
  abel

variable {s : (B ⊗[K] R) →+* B ⊗[K] R} {D : (B ⊗[K] R) →+ B ⊗[K] R}
  {tr : (B ⊗[K] R) →+ B}

private theorem rotate (T : IsTrace s D tr) (hf : s f = f) (z : B ⊗[K] R) (k : ℕ) :
    tr (z * f^k) = tr (f^k * z) := by
  rw [T.cyclic (f^k), map_pow, hf]

private theorem power_difference_aux (T : IsTrace s D tr) (hf : s f = f)
    (h : m * J = ⊥) (ha : a - f ∈ coefficients m (⊤ : Submodule K R))
    (hb : b - f ∈ coefficients m (⊤ : Submodule K R))
    (hab : a - b ∈ coefficients J (⊤ : Submodule K R)) (k r : ℕ) :
    tr ((a^(k+1)-b^(k+1))*f^r) = (k+1) • tr (f^(r+k)*(a-b)) := by
  induction k generalizing r with
  | zero => rw [pow_one, pow_one, Nat.zero_add, Nat.add_zero, one_smul, rotate T hf]
  | succ k ih =>
    rw [power_step h ha hb hab (k+1), add_mul, map_add, mul_assoc (a^(k+1)-b^(k+1)),
      ← pow_succ', ih, rotate T hf (f^(k+1)*(a-b)), ← mul_assoc (f^r), ← pow_add,
      Nat.add_right_comm r 1 k, Nat.add_assoc r k 1, ← succ_nsmul]

/-- Exact linearization of a power trace over an arbitrary small ideal. -/
theorem trace_power_difference (T : IsTrace s D tr) (hf : s f = f)
    (h : m * J = ⊥) (ha : a - f ∈ coefficients m (⊤ : Submodule K R))
    (hb : b - f ∈ coefficients m (⊤ : Submodule K R))
    (hab : a - b ∈ coefficients J (⊤ : Submodule K R)) (k : ℕ) :
    tr (a^(k+1)) - tr (b^(k+1)) = (k+1) • tr (f^k*(a-b)) := by
  rw [← map_sub]
  simpa only [pow_zero, mul_one, Nat.zero_add] using
    power_difference_aux T hf h ha hb hab k 0

end TruthMines.Core.AlgebraicGeometry.Hodge.Semiregularity
