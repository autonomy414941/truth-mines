module

public import TruthMines.Core.Algebra.IdealPte
public import Mathlib.Tactic.Linarith

/-!
# Ideal Prouhet–Tarry–Escott Problem at Size 11: Algebraic and Vieta–Newton Foundations

Foundational ring-polymorphic definitions and Vieta–Newton identities for ideal solutions of the
Prouhet–Tarry–Escott (PTE) problem over commutative rings (`ℤ` and `ℤ_[3]`):

* Equal power-sum predicates `HasEqualPowerSumsUpTo`, vanishing odd-moment predicates
  `HasVanishingOddMomentsUpTo`, and polynomial / pointwise constant-difference predicates
  `IsIdealPtePolyPair` and `HasPointwisePolyDiff` (`∏_i (X - x_i) - ∏_i (X - y_i) = C c`).
* Division-free Vieta–Newton identities over any `CommRing R`:
  - `isIdealPtePolyPair_hasEqualPowerSumsUpTo`: `IsIdealPtePolyPair x y c` implies matching `k`-th
    power sums for all `1 ≤ k ≤ n - 1`;
  - `isIdealPtePolyPair11_next_powerSum` gives `∑ x_i^11 - ∑ y_i^11 = -11 * c`;
  - `isIdealPtePolyPair11_constant_eq_prod_sub`: for `n = 11`, `c = (∏ y_i) - (∏ x_i)`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ProuhetTarryEscott11

open scoped BigOperators
open Polynomial Finset

export TruthMines.Core.IdealPte (tuplePowerSum HasEqualPowerSumsUpTo monicTuplePoly
  IsIdealPtePolyPair HasPointwisePolyDiff eval_monicTuplePoly isIdealPtePolyPair_to_pointwise
  monicTuplePoly_coeff_sub)

/-- An `n`-tuple `a` has vanishing odd moments `1, 3, ..., 2m + 1`, the moment condition for an
odd-size symmetric PTE pair `(a, -a)`. -/
def HasVanishingOddMomentsUpTo {R : Type*} [CommRing R] {n : ℕ}
    (m : ℕ) (a : Fin n → R) : Prop :=
  ∀ r : ℕ, r ≤ m → tuplePowerSum (2 * r + 1) a = 0

/-- Ideal size-11 integer PTE solution in full generality (no symmetry assumed). -/
def IsIdealIntegerPte11 (x y : Fin 11 → ℤ) (c : ℤ) : Prop :=
  c ≠ 0 ∧ HasEqualPowerSumsUpTo 10 x y ∧ HasPointwisePolyDiff x y c

/-- Symmetric ideal size-11 integer PTE solution `(a, -a)` with constant `c ≠ 0`. -/
def IsSymmetricIdealIntegerPte11 (a : Fin 11 → ℤ) (c : ℤ) : Prop :=
  c ≠ 0 ∧ HasVanishingOddMomentsUpTo 4 a ∧ HasPointwisePolyDiff a (fun i => -a i) c

/-- Evaluating `∏ (z - x_i) - ∏ (z - y_i) = c` at `z = 0` for `n = 11` gives
`c = (∏ i, y i) - (∏ i, x i)`. -/
theorem pointwisePolyDiff11_constant_eq_prod_sub {R : Type*} [CommRing R]
    {x y : Fin 11 → R} {c : R} (h : HasPointwisePolyDiff x y c) :
    c = (∏ i : Fin 11, y i) - ∏ i : Fin 11, x i := by
  have h0 := h 0
  have hneg : ∀ u : Fin 11 → R, (∏ i : Fin 11, ((0 : R) - u i)) = -∏ i : Fin 11, u i := by
    intro u
    have heq : (∏ i : Fin 11, ((0 : R) - u i)) = ∏ i : Fin 11, ((-1 : R) * u i) :=
      Finset.prod_congr rfl fun i _ => by ring
    rw [heq, Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [hneg x, hneg y] at h0
  rw [← h0]
  ring

theorem isIdealPtePolyPair11_constant_eq_prod_sub {R : Type*} [CommRing R]
    {x y : Fin 11 → R} {c : R} (h : IsIdealPtePolyPair x y c) :
    c = (∏ i : Fin 11, y i) - ∏ i : Fin 11, x i :=
  pointwisePolyDiff11_constant_eq_prod_sub (isIdealPtePolyPair_to_pointwise h)

/-- Odd-size symmetric evaluation at `z = 0`: for `n = 11`, `(a, -a)` has constant
`c = -2 * ∏ i, a i`. -/
theorem symmetric11_constant_eq_neg_2_mul_prod {R : Type*} [CommRing R]
    {a : Fin 11 → R} {c : R} (h : HasPointwisePolyDiff a (fun i => -a i) c) :
    c = -2 * ∏ i : Fin 11, a i := by
  rw [pointwisePolyDiff11_constant_eq_prod_sub h]
  have hneg : (∏ i : Fin 11, -a i) = -∏ i : Fin 11, a i := by
    have heq : (∏ i : Fin 11, -a i) = ∏ i : Fin 11, ((-1 : R) * a i) :=
      Finset.prod_congr rfl fun i _ => by ring
    rw [heq, Finset.prod_mul_distrib]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    ring
  rw [hneg]
  ring

/-- Every symmetric ideal size-11 integer PTE solution is a general ideal size-11 integer
PTE solution. -/
theorem isSymmetricIdealIntegerPte11_to_general {a : Fin 11 → ℤ} {c : ℤ}
    (h : IsSymmetricIdealIntegerPte11 a c) :
    IsIdealIntegerPte11 a (fun i => -a i) c := by
  refine ⟨h.1, ?_, h.2.2⟩
  intro k hk hkle
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · unfold tuplePowerSum
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : (-a i) ^ (r + r) = ((-a i) ^ 2) ^ r := by rw [← pow_mul]; congr 1; omega
    have h2 : (a i) ^ (r + r) = ((a i) ^ 2) ^ r := by rw [← pow_mul]; congr 1; omega
    rw [h1, h2]
    ring
  · have hr : r ≤ 4 := by omega
    have hvan := h.2.1 r hr
    have hneg : tuplePowerSum (2 * r + 1) (fun i => -a i) = -tuplePowerSum (2 * r + 1) a := by
      unfold tuplePowerSum
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [pow_add, pow_one, pow_mul, neg_sq]
      ring
    rw [hneg, hvan]
    ring

/-- If `monicTuplePoly x - monicTuplePoly y = C c`, then `x` and `y` share all elementary
symmetric polynomials `esymm_j` for `0 ≤ j < n`. -/
theorem esymm_eq_of_isIdealPtePolyPair {R : Type*} [CommRing R] {n : ℕ}
    {x y : Fin n → R} {c : R} (h : IsIdealPtePolyPair x y c) {j : ℕ} (hj : j < n) :
    MvPolynomial.eval x (MvPolynomial.esymm (Fin n) R j) =
      MvPolynomial.eval y (MvPolynomial.esymm (Fin n) R j) := by
  exact Core.IdealPte.esymm_eq_of_const_diff h.2 hj

/-- Division-free Vieta–Newton consequence: `IsIdealPtePolyPair x y c` implies matching `k`-th
power sums `HasEqualPowerSumsUpTo (n - 1) x y` over **any** commutative ring `R`. -/
theorem isIdealPtePolyPair_hasEqualPowerSumsUpTo {R : Type*} [CommRing R] {n : ℕ}
    {x y : Fin n → R} {c : R} (h : IsIdealPtePolyPair x y c) :
    HasEqualPowerSumsUpTo (n - 1) x y := by
  exact Core.IdealPte.moments_of_const_diff h.2

/-- Division-free Newton identity at degree `n = 11`: for any `IsIdealPtePolyPair x y c` of size
`11` over any commutative ring `R`, `tuplePowerSum 11 x - tuplePowerSum 11 y = -(11 : R) * c`. -/
theorem isIdealPtePolyPair11_next_powerSum {R : Type*} [CommRing R]
    {x y : Fin 11 → R} {c : R} (h : IsIdealPtePolyPair x y c) :
    tuplePowerSum 11 x - tuplePowerSum 11 y = -(11 : R) * c := by
  simpa using Core.IdealPte.next_moment_of_const_diff h.2 (by decide)

/-- Over any characteristic-zero integral domain (e.g. `ℤ_[3]`), a symmetric size-11 ideal pair
`IsIdealPtePolyPair a (-a) c` has vanishing odd moments `1, 3, 5, 7, 9`. -/
theorem isIdealPtePolyPair11_hasVanishingOddMomentsUpTo4 {R : Type*} [CommRing R]
    [IsDomain R] [CharZero R] {a : Fin 11 → R} {c : R}
    (h : IsIdealPtePolyPair a (fun i => -a i) c) :
    HasVanishingOddMomentsUpTo 4 a := by
  have hmom := isIdealPtePolyPair_hasEqualPowerSumsUpTo h
  intro r hr
  have heq := hmom (2 * r + 1) (by omega) (by omega)
  have hneg : tuplePowerSum (2 * r + 1) (fun i => -a i) = -tuplePowerSum (2 * r + 1) a := by
    unfold tuplePowerSum
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_add, pow_one, pow_mul, neg_sq]
    ring
  rw [hneg] at heq
  have htwo : (2 : R) * tuplePowerSum (2 * r + 1) a = 0 := by
    calc
      (2 : R) * tuplePowerSum (2 * r + 1) a =
          tuplePowerSum (2 * r + 1) a - (-tuplePowerSum (2 * r + 1) a) := by ring
      _ = 0 := sub_eq_zero.mpr heq
  exact (mul_eq_zero.mp htwo).resolve_left (Nat.cast_ne_zero.mpr (by decide : (2 : ℕ) ≠ 0))

end TruthMines.ProuhetTarryEscott11
