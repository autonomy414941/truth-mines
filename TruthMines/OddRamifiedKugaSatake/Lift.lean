module

public import TruthMines.OddRamifiedKugaSatake.Reduction
public import TruthMines.OddRamifiedKugaSatake.Differential

/-!
# Lifting the bidegree-(2,2) relation and acting on two-forms

On the locus of nonzero partial derivatives, the same algebraic correspondence
can be solved over either plane. Each point of the base relation has a unique
lift once one of the two square roots is prescribed. The two pullback formulas
have different weights.
-/

@[expose] public section
noncomputable section

namespace TruthMines.OddRamifiedKugaSatake

variable {K : Type*} [Field K]

/-- The affine incidence equations in the product of the two double covers. -/
structure Incidence (s a u k x y z v : K) : Prop where
  left : y ^ 2 = sextic a u k x
  right : v ^ 2 = (2 - s) * octic a u k z
  base : roof s a k x z = 0
  lift : v * numerator s a k x z = -a * y * slope s a (-k) z x

/-- The chart on which both projections of the plane relation are étale. -/
structure Simple (s a k x z : K) : Prop where
  base : roof s a k x z = 0
  dx : slope s a (-k) z x ≠ 0
  dz : slope s a k x z ≠ 0

namespace Simple

variable {s a k x z : K}

theorem factorization (r : Simple s a k x z) (hs : s ^ 2 = 2) :
    slope s a (-k) z x * slope s a k x z =
      (2 - s) * numerator s a k x z * numerator s a (-k) z x := by
  apply sub_eq_zero.mp
  rw [gradient_product _ _ _ _ _ hs, r.base, mul_zero, zero_mul]

theorem numerator_ne (r : Simple s a k x z) (hs : s ^ 2 = 2) :
    numerator s a k x z ≠ 0 := by
  intro h
  exact mul_ne_zero r.dx r.dz
    ((r.factorization hs).trans (by rw [h, mul_zero, zero_mul]))

theorem lift_right (r : Simple s a k x z) (hs : s ^ 2 = 2)
    (u y v : K) (hy : y ^ 2 = sextic a u k x) :
    Incidence s a u k x y z v ↔ v = -a * y * slope s a (-k) z x / numerator s a k x z := by
  rw [eq_div_iff (r.numerator_ne hs)]
  refine ⟨fun h => h.lift, fun h => ⟨hy, ?_, r.base, h⟩⟩
  apply mul_right_cancel₀ (pow_ne_zero 2 (r.numerator_ne hs))
  rw [← mul_pow, h, lift_square _ _ _ _ _ _ hs r.base, ← hy]
  ring

theorem lift_left (r : Simple s a k x z) (hs : s ^ 2 = 2) (ha : a ≠ 0)
    (u y v : K) (hv : v ^ 2 = (2 - s) * octic a u k z) :
    Incidence s a u k x y z v ↔ y = v * numerator s a k x z / (-a * slope s a (-k) z x) := by
  rw [eq_div_iff (mul_ne_zero (neg_ne_zero.mpr ha) r.dx), mul_left_comm y, ← mul_assoc]
  refine ⟨fun h => h.lift.symm, fun h => ⟨?_, hv, r.base, h.symm⟩⟩
  apply mul_left_cancel₀ (pow_ne_zero 2 (mul_ne_zero (neg_ne_zero.mpr ha) r.dx))
  rw [← mul_pow, show -a * slope s a (-k) z x * y = v * numerator s a k x z by
    rw [mul_right_comm, h], mul_pow, hv, lift_square _ _ _ _ _ _ hs r.base]
  ring

theorem converse (r : Simple s a k x z) (hs : s ^ 2 = 2) {u y v : K}
    (p : Incidence s a u k x y z v) :
    v * slope s a k x z = -(2 - s) * a * y * numerator s a (-k) z x := by
  apply mul_left_cancel₀ (r.numerator_ne hs)
  rw [← mul_assoc, mul_comm _ v, p.lift, mul_assoc, r.factorization hs]
  ring

theorem nonzero (r : Simple s a k x z) (hs : s ^ 2 = 2) (ha : a ≠ 0) {u y v : K}
    (p : Incidence s a u k x y z v) : y ≠ 0 ↔ v ≠ 0 := by
  have h : v * numerator s a k x z ≠ 0 ↔ -a * y * slope s a (-k) z x ≠ 0 := by rw [p.lift]
  simpa only [ne_eq, mul_eq_zero, not_or, r.numerator_ne hs, r.dx, neg_eq_zero, ha,
    not_false_eq_true, and_true, true_and] using h.symm

end Simple

end TruthMines.OddRamifiedKugaSatake
