module

public import TruthMines.Results.EFunctions.Statement
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.RingTheory.EuclideanDomain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Ratios in a polynomial differential system

Any two nonzero rational functions with the same logarithmic derivative
are constant multiples of one another. We work with numerator and
denominator pairs to keep later arguments over the polynomial ring.
-/

public section
noncomputable section

namespace TruthMines.EFunctions

open Polynomial

private lemma constant_of_dvd_derivative {p : Poly} (h : p ∣ derivative p) :
    p = C (p.coeff 0) := by
  apply eq_C_of_derivative_eq_zero
  by_contra hn
  exact (natDegree_derivative_lt (mt derivative_eq_zero.mpr hn)).not_ge
    (natDegree_le_of_dvd h hn)

lemma ratio_constant {p q : Poly} (hq : q ≠ 0)
    (h : derivative p * q = p * derivative q) : ∃ t : ℚ, p = C t * q := by
  let : GCDMonoid Poly := IsBezout.toGCDDomain Poly
  let d := GCDMonoid.gcd p q
  let x := p / d
  let y := q / d
  have hd : d ≠ 0 := gcd_ne_zero_of_right hq
  have hx : d * x = p := EuclideanDomain.mul_div_cancel' hd (GCDMonoid.gcd_dvd_left _ _)
  have hy : d * y = q := EuclideanDomain.mul_div_cancel' hd (GCDMonoid.gcd_dvd_right _ _)
  have hc : IsCoprime x y := isCoprime_div_gcd_div_gcd hq
  have he : derivative x * y = x * derivative y := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hd)
    rw [← hx, ← hy, derivative_mul, derivative_mul] at h
    linear_combination h
  have ex := constant_of_dvd_derivative (hc.dvd_of_dvd_mul_right (by rw [he]; exact dvd_mul_right x _ :
    x ∣ derivative x * y))
  have ey := constant_of_dvd_derivative (hc.symm.dvd_of_dvd_mul_left
    (by rw [← he]; exact dvd_mul_left _ _ : y ∣ x * derivative y))
  have hy' : y.coeff 0 ≠ 0 := by
    intro hz
    have hz' : y = 0 := by rw [ey, hz, map_zero]
    exact hq (by rw [← hy, hz', mul_zero])
  refine ⟨x.coeff 0 / y.coeff 0, ?_⟩
  rw [← hx, ← hy]
  calc
    d * x = d * C (x.coeff 0) := by rw [← ex]
    _ = d * (C (x.coeff 0 / y.coeff 0) * C (y.coeff 0)) := by
      rw [← map_mul, div_mul_cancel₀ _ hy']
    _ = _ := by rw [← ey]; ring

/-- A fixed pair represents all ratios satisfying a given equation.
The numerator may be zero if the equation admits no nonzero ratio. -/
lemma ratio_model (g a : Poly) (hg : g ≠ 0) :
    ∃ p q : Poly, q ≠ 0 ∧ ∀ x y : Poly, y ≠ 0 →
      g * (derivative x * y - x * derivative y) = a * x * y →
      ∃ t : ℚ, x * q = C t * (y * p) := by
  by_cases he : ∃ p q : Poly, p ≠ 0 ∧ q ≠ 0 ∧
      g * (derivative p * q - p * derivative q) = a * p * q
  · obtain ⟨p,q,hp,hq,h⟩ := he
    refine ⟨p,q,hq,fun x y hy hxy => ratio_constant (mul_ne_zero hy hp) ?_⟩
    rw [derivative_mul, derivative_mul]
    apply mul_left_cancel₀ hg
    linear_combination p * q * hxy - x * y * h
  · refine ⟨0, 1, one_ne_zero, fun x y hy h => ⟨0, ?_⟩⟩
    have hx : x = 0 := by_contra fun hn => he ⟨x,y,hn,hy,h⟩
    simp [hx]

end TruthMines.EFunctions
