module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-!
# Quadratic signs and restriction to orthogonal subspaces

We keep the ambient group fixed and change its averaging weights. In particular
the polar form may become degenerate. The radical mass is exactly the square
of the bias whenever that bias is nonzero.
-/

@[expose] public section

namespace TruthMines.RamseyMultiplicity

open Finset
variable {V : Type} [AddCommGroup V]

structure Quadratic (V : Type) [AddCommGroup V] where
  q : V → ℚ
  b : V → V → ℚ
  double : ∀ x : V, x + x = 0
  sign : ∀ x, q x = 1 ∨ q x = -1
  polar : ∀ x y, q (x+y) = q x * q y * b x y
  symm : ∀ x y, b x y = b y x
  add : ∀ x y z, b x (y+z) = b x y * b x z
  alt : ∀ x, b x x = 1
  bsign : ∀ x y, b x y = 1 ∨ b x y = -1

/-- A normalized translation-invariant weight on its support, with given bias. -/
structure Law [Fintype V] (Q : Quadratic V) (w : V → ℚ) (g : ℚ) : Prop where
  mass : ∑ x, w x = 1
  shift : ∀ a, w a ≠ 0 → ∀ x, w (a+x) = w x
  bias : ∑ x, w x * Q.q x = g

namespace Quadratic
variable (Q : Quadratic V)

theorem sq (x : V) : Q.q x * Q.q x = 1 := by
  rcases Q.sign x with h|h <;> rw [h] <;> norm_num

theorem add_left (x y z : V) : Q.b (x+y) z = Q.b x z * Q.b y z := by
  rw [Q.symm, Q.add, Q.symm z x, Q.symm z y]

include Q in
theorem cancel (a x y : V) : a+x+(a+y) = x+y := by
  rw [add_add_add_comm, Q.double, zero_add]

def rad (w : V → ℚ) (a : V) : Prop := ∀ x, w x ≠ 0 → Q.b a x = 1

def coeff [Fintype V] (w : V → ℚ) (a : V) : ℚ := ∑ x, w x * Q.b a x

def cut (w : V → ℚ) (a x : V) : ℚ := w x * (1 + Q.b a x)

end Quadratic

namespace Law
variable [Fintype V]
variable {Q : Quadratic V} {w : V → ℚ} {g : ℚ} (H : Law Q w g)
include H

theorem translate {a : V} (ha : w a ≠ 0) (f : V → ℚ) :
    ∑ x, w x * f (a+x) = ∑ x, w x * f x := by
  apply Fintype.sum_equiv (Equiv.addLeft a)
  intro x
  change _ = w (a+x) * f (a+x)
  rw [H.shift a ha]

theorem transform {a : V} (ha : w a ≠ 0) :
    ∑ x, w x * Q.q x * Q.b a x = g * Q.q a := by
  calc
    _ = (∑ x, w x * Q.q (a+x)) * Q.q a := by
      rw [sum_mul]
      apply sum_congr rfl
      intro x _
      rw [Q.polar]
      linear_combination -(w x * Q.q x * Q.b a x) * Q.sq a
    _ = _ := by rw [H.translate ha Q.q, H.bias]

theorem coeff_rad {a : V} (hr : Q.rad w a) : Q.coeff w a = 1 := by
  rw [← H.mass]
  apply sum_congr rfl
  intro x _
  by_cases hx : w x = 0
  · rw [hx, zero_mul]
  · rw [hr x hx, mul_one]

theorem coeff_zero {a : V} (hn : ¬ Q.rad w a) : Q.coeff w a = 0 := by
  unfold Quadratic.rad at hn
  push Not at hn
  obtain ⟨z, hz, h⟩ := hn
  have he := H.translate hz (Q.b a)
  simp_rw [Q.add, ← mul_assoc, mul_comm (w _) (Q.b a z), mul_assoc,
    ← mul_sum] at he
  unfold Quadratic.coeff
  by_contra hnz
  exact h (mul_right_cancel₀ hnz (he.trans (one_mul _).symm))

theorem rad_sign (hg : g ≠ 0) {a : V} (ha : w a ≠ 0) (hr : Q.rad w a) :
    Q.q a = 1 := by
  have he := H.transform ha
  have hh : ∑ x, w x * Q.q x * Q.b a x = ∑ x, w x * Q.q x := by
    apply sum_congr rfl
    intro x _
    by_cases hx : w x = 0
    · simp [hx]
    · rw [hr x hx, mul_one]
  rw [hh, H.bias] at he
  exact (mul_left_cancel₀ hg (he.symm.trans (mul_one g).symm))

/-- The signed mass on the radical also covers the balanced case. -/
theorem signed_radical_mass :
    ∑ a, w a * Q.q a * Q.coeff w a = g*g := by
  calc
    _ = ∑ x, w x * (∑ a, w a * Q.q a * Q.b x a) := by
      simp only [Quadratic.coeff, mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro a _
      rw [Q.symm]; ring
    _ = g * ∑ x, w x * Q.q x := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      by_cases hx : w x = 0
      · simp [hx]
      · rw [H.transform hx]; ring
    _ = _ := by rw [H.bias]

theorem radical_mass (hg : g ≠ 0) :
    ∑ a, w a * Q.coeff w a = g*g := by
  calc
    _ = ∑ a, w a * Q.q a * Q.coeff w a := by
      apply sum_congr rfl
      intro a _
      by_cases ha : w a = 0
      · simp [ha]
      by_cases hr : Q.rad w a
      · rw [H.rad_sign hg ha hr, mul_one]
      · simp [H.coeff_zero hr]
    _ = _ := H.signed_radical_mass

theorem cut_shift (a z : V) (hz : Q.cut w a z ≠ 0) (x : V) :
    Q.cut w a (z+x) = Q.cut w a x := by
  unfold Quadratic.cut at *
  obtain ⟨hw,hb⟩ := mul_ne_zero_iff.mp hz
  have he := (Q.bsign a z).resolve_right (by intro h; apply hb; rw [h]; ring)
  rw [H.shift z hw, Q.add, he, one_mul]

theorem cut_law {a : V} (ha : w a ≠ 0) (hn : ¬ Q.rad w a) :
    Law Q (Q.cut w a) (g * (1 + Q.q a)) where
  mass := by
    simp only [Quadratic.cut, mul_add, mul_one, sum_add_distrib, H.mass]
    exact (congrArg (1 + ·) (H.coeff_zero hn)).trans (add_zero _)
  shift := H.cut_shift a
  bias := by
    calc
      _ = ∑ x, (w x * Q.q x + w x * Q.q x * Q.b a x) := by
        apply sum_congr rfl
        intro x _
        unfold Quadratic.cut
        ring
      _ = _ := by rw [sum_add_distrib, H.bias, H.transform ha]; ring

/-- Two nonorthogonal pivots allow a restriction even though the second
pivot is outside the first hyperplane. -/
theorem pair_law {a b : V} (ha : w a ≠ 0) (hb : w b ≠ 0)
    (hab : Q.b a b = -1) (he : Q.q a = Q.q b) :
    Law Q (Q.cut (Q.cut w a) b) (2 * Q.q a * g) := by
  have ht : w (a+b) ≠ 0 := by rwa [H.shift a ha]
  have hca : ¬ Q.rad w a := fun h => by have := h b hb; linarith
  have hcb : ¬ Q.rad w b := fun h => by have := h a ha; rw [Q.symm] at this; linarith
  have hct : ¬ Q.rad w (a+b) := fun h => by
    have := h b hb
    rw [Q.add_left, Q.alt] at this
    linarith
  refine ⟨?_, (H.cut_law ha hca).cut_shift b, ?_⟩
  · calc
      _ = ∑ x, (w x + w x * Q.b a x + w x * Q.b b x + w x * Q.b (a+b) x) := by
        apply sum_congr rfl
        intro x _
        simp only [Quadratic.cut, Q.add_left]
        ring
      _ = _ := by
        simp only [sum_add_distrib, H.mass]
        change 1 + Q.coeff w a + Q.coeff w b + Q.coeff w (a+b) = _
        rw [H.coeff_zero hca, H.coeff_zero hcb, H.coeff_zero hct]; ring
  · calc
      _ = ∑ x, (w x * Q.q x + w x * Q.q x * Q.b a x +
          w x * Q.q x * Q.b b x + w x * Q.q x * Q.b (a+b) x) := by
        apply sum_congr rfl
        intro x _
        simp only [Quadratic.cut, Q.add_left]
        ring
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, H.bias,
          H.transform ha, H.transform hb, H.transform ht, Q.polar, ← he, Q.sq, hab]
        ring

end Law
end TruthMines.RamseyMultiplicity
