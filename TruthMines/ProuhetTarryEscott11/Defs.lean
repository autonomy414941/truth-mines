import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Data.Fintype.BigOperators
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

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
  - `isIdealPtePolyPair_next_powerSum`: `∑ x_i^n - ∑ y_i^n = (-1)^n * n * c`;
  - `isIdealPtePolyPair11_constant_eq_prod_sub`: for `n = 11`, `c = (∏ y_i) - (∏ x_i)`.
-/

set_option autoImplicit false

namespace TruthMines.ProuhetTarryEscott11

open scoped BigOperators
open Polynomial Finset

/-- The `k`-th power sum `∑ i, (x i) ^ k` of an `n`-tuple over a commutative semiring. -/
def tuplePowerSum {R : Type*} [CommSemiring R] {n : ℕ} (k : ℕ) (x : Fin n → R) : R :=
  ∑ i : Fin n, (x i) ^ k

/-- Two `n`-tuples `x` and `y` have matching `k`-th moments for all `1 ≤ k ≤ m`. -/
def HasEqualPowerSumsUpTo {R : Type*} [CommSemiring R] {n : ℕ}
    (m : ℕ) (x y : Fin n → R) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ m → tuplePowerSum k x = tuplePowerSum k y

/-- An `n`-tuple `a` has vanishing odd moments `1, 3, ..., 2m + 1`, the moment condition for an
odd-size symmetric PTE pair `(a, -a)`. -/
def HasVanishingOddMomentsUpTo {R : Type*} [CommRing R] {n : ℕ}
    (m : ℕ) (a : Fin n → R) : Prop :=
  ∀ r : ℕ, r ≤ m → tuplePowerSum (2 * r + 1) a = 0

/-- The monic polynomial `∏ i, (X - C (x i))` associated to an `n`-tuple `x`. -/
noncomputable def monicTuplePoly {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) : R[X] :=
  ∏ i : Fin n, (X - C (x i))

/-- Polynomial formulation of an ideal size-`n` Prouhet–Tarry–Escott pair `(x, y)` with constant
difference `c`: `∏ i, (X - x_i) - ∏ i, (X - y_i) = C c` with `c ≠ 0`. -/
def IsIdealPtePolyPair {R : Type*} [CommRing R] {n : ℕ}
    (x y : Fin n → R) (c : R) : Prop :=
  c ≠ 0 ∧ monicTuplePoly x - monicTuplePoly y = C c

/-- Pointwise evaluation form of the constant monic polynomial difference:
for every `z : R`, `∏ i, (z - x_i) - ∏ i, (z - y_i) = c`. -/
def HasPointwisePolyDiff {R : Type*} [CommRing R] {n : ℕ}
    (x y : Fin n → R) (c : R) : Prop :=
  ∀ z : R, (∏ i : Fin n, (z - x i)) - (∏ i : Fin n, (z - y i)) = c

/-- Ideal size-11 integer PTE solution in full generality (no symmetry assumed). -/
def IsIdealIntegerPte11 (x y : Fin 11 → ℤ) (c : ℤ) : Prop :=
  c ≠ 0 ∧ HasEqualPowerSumsUpTo 10 x y ∧ HasPointwisePolyDiff x y c

/-- Symmetric ideal size-11 integer PTE solution `(a, -a)` with constant `c ≠ 0`. -/
def IsSymmetricIdealIntegerPte11 (a : Fin 11 → ℤ) (c : ℤ) : Prop :=
  c ≠ 0 ∧ HasVanishingOddMomentsUpTo 4 a ∧ HasPointwisePolyDiff a (fun i => -a i) c

lemma eval_monicTuplePoly {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (z : R) :
    (monicTuplePoly x).eval z = ∏ i : Fin n, (z - x i) := by
  unfold monicTuplePoly
  rw [eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-- Any `IsIdealPtePolyPair` satisfies `HasPointwisePolyDiff` with the same constant `c`. -/
theorem isIdealPtePolyPair_to_pointwise {R : Type*} [CommRing R] {n : ℕ}
    {x y : Fin n → R} {c : R} (h : IsIdealPtePolyPair x y c) :
    HasPointwisePolyDiff x y c := by
  intro z
  have hsub := congrArg (Polynomial.eval z) h.2
  simpa [eval_sub, eval_C, eval_monicTuplePoly] using hsub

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

/-! ## Division-Free Vieta–Newton Identities for `IsIdealPtePolyPair` over Any `CommRing` -/

/-- Vieta coefficient identity for `monicTuplePoly`: for `j ≤ n`, the `(n - j)`-th coefficient of
`∏ i : Fin n, (X - C (x i))` is `(-1)^j * esymm_j(x)`. -/
theorem monicTuplePoly_coeff_sub {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R)
    {j : ℕ} (hj : j ≤ n) :
    (monicTuplePoly x).coeff (n - j) =
      (-1 : R) ^ j * MvPolynomial.eval x (MvPolynomial.esymm (Fin n) R j) := by
  have hprod : monicTuplePoly x = ((univ : Finset (Fin n)).val.map x |>.map (fun t => X - C t)).prod := by
    unfold monicTuplePoly Finset.prod
    rw [Multiset.map_map]
    rfl
  have hcard : Multiset.card ((univ : Finset (Fin n)).val.map x) = n := by
    simp
  have hk : n - j ≤ Multiset.card ((univ : Finset (Fin n)).val.map x) := by
    rw [hcard]; omega
  rw [hprod, Multiset.prod_X_sub_C_coeff _ hk, hcard, Nat.sub_sub_self hj]
  have heval : MvPolynomial.eval x (MvPolynomial.esymm (Fin n) R j) =
      ((univ : Finset (Fin n)).val.map x).esymm j := by
    simpa using (MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin n) R j x)
  rw [heval]

/-- If `monicTuplePoly x - monicTuplePoly y = C c`, then `x` and `y` share all elementary
symmetric polynomials `esymm_j` for `0 ≤ j < n`. -/
theorem esymm_eq_of_isIdealPtePolyPair {R : Type*} [CommRing R] {n : ℕ}
    {x y : Fin n → R} {c : R} (h : IsIdealPtePolyPair x y c) {j : ℕ} (hj : j < n) :
    MvPolynomial.eval x (MvPolynomial.esymm (Fin n) R j) =
      MvPolynomial.eval y (MvPolynomial.esymm (Fin n) R j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp [MvPolynomial.esymm_zero]
  · have hcoeff := congrArg (fun P : R[X] => P.coeff (n - j)) h.2
    have hpos : n - j ≠ 0 := by omega
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_of_ne_zero hpos,
      monicTuplePoly_coeff_sub x (le_of_lt hj),
      monicTuplePoly_coeff_sub y (le_of_lt hj), sub_eq_zero] at hcoeff
    have hmul := congrArg (fun r : R => (-1 : R) ^ j * r) hcoeff
    change (-1 : R) ^ j * ((-1 : R) ^ j * MvPolynomial.eval x (MvPolynomial.esymm (Fin n) R j)) =
      (-1 : R) ^ j * ((-1 : R) ^ j * MvPolynomial.eval y (MvPolynomial.esymm (Fin n) R j)) at hmul
    rw [← mul_assoc, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨j, rfl⟩, one_mul, one_mul] at hmul
    exact hmul

/-- Division-free Vieta–Newton consequence: `IsIdealPtePolyPair x y c` implies matching `k`-th
power sums `HasEqualPowerSumsUpTo (n - 1) x y` over **any** commutative ring `R`. -/
theorem isIdealPtePolyPair_hasEqualPowerSumsUpTo {R : Type*} [CommRing R] {n : ℕ}
    {x y : Fin n → R} {c : R} (h : IsIdealPtePolyPair x y c) :
    HasEqualPowerSumsUpTo (n - 1) x y := by
  suffices hall : ∀ k : ℕ, 1 ≤ k → k < n →
      MvPolynomial.eval x (MvPolynomial.psum (Fin n) R k) =
        MvPolynomial.eval y (MvPolynomial.psum (Fin n) R k) by
    intro k hk1 hkle
    have hklt : k < n := by omega
    simpa [tuplePowerSum, MvPolynomial.psum] using hall k hk1 hklt
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk1 hklt
    have H (u : Fin n → R) :=
      congrArg (MvPolynomial.eval u) (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin n) R k hk1)
    simp only [map_sub, map_mul, map_natCast, map_sum, map_pow, map_neg, map_one] at H
    rw [H x, H y, esymm_eq_of_isIdealPtePolyPair h hklt]
    congr 1
    refine Finset.sum_congr rfl ?_
    rintro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo] at hab
    rw [esymm_eq_of_isIdealPtePolyPair h (lt_trans hab.2.2 hklt),
      ih b (by omega) (by omega) (by omega)]

/-- Division-free Newton identity at degree `n = 11`: for any `IsIdealPtePolyPair x y c` of size
`11` over any commutative ring `R`, `tuplePowerSum 11 x - tuplePowerSum 11 y = -(11 : R) * c`. -/
theorem isIdealPtePolyPair11_next_powerSum {R : Type*} [CommRing R]
    {x y : Fin 11 → R} {c : R} (h : IsIdealPtePolyPair x y c) :
    tuplePowerSum 11 x - tuplePowerSum 11 y = -(11 : R) * c := by
  have H (u : Fin 11 → R) :=
    congrArg (MvPolynomial.eval u)
      (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin 11) R 11 (by decide))
  simp only [map_sub, map_mul, map_natCast, map_sum, map_pow, map_neg, map_one] at H
  have htop : ∀ u : Fin 11 → R,
      MvPolynomial.eval u (MvPolynomial.esymm (Fin 11) R 11) = ∏ i : Fin 11, u i := by
    intro u
    have he : powersetCard 11 (univ : Finset (Fin 11)) = {univ} := by
      simpa using powersetCard_self (univ : Finset (Fin 11))
    simp [MvPolynomial.esymm, he]
  have hmom := isIdealPtePolyPair_hasEqualPowerSumsUpTo h
  have hsum :
      (∑ p ∈ antidiagonal 11 with p.1 ∈ Set.Ioo 0 11,
        (-1 : R) ^ p.1 * MvPolynomial.eval x (MvPolynomial.esymm (Fin 11) R p.1) *
          MvPolynomial.eval x (MvPolynomial.psum (Fin 11) R p.2)) =
      (∑ p ∈ antidiagonal 11 with p.1 ∈ Set.Ioo 0 11,
        (-1 : R) ^ p.1 * MvPolynomial.eval y (MvPolynomial.esymm (Fin 11) R p.1) *
          MvPolynomial.eval y (MvPolynomial.psum (Fin 11) R p.2)) := by
    refine Finset.sum_congr rfl ?_
    rintro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo] at hab
    have hp_eq : MvPolynomial.eval x (MvPolynomial.psum (Fin 11) R b) =
        MvPolynomial.eval y (MvPolynomial.psum (Fin 11) R b) := by
      simpa [tuplePowerSum, MvPolynomial.psum] using hmom b (by omega) (by omega)
    rw [esymm_eq_of_isIdealPtePolyPair h hab.2.2, hp_eq]
  have hx : tuplePowerSum 11 x = MvPolynomial.eval x (MvPolynomial.psum (Fin 11) R 11) := by
    simp [tuplePowerSum, MvPolynomial.psum]
  have hy : tuplePowerSum 11 y = MvPolynomial.eval y (MvPolynomial.psum (Fin 11) R 11) := by
    simp [tuplePowerSum, MvPolynomial.psum]
  rw [hx, hy, H x, H y, htop x, htop y, hsum, isIdealPtePolyPair11_constant_eq_prod_sub h]
  ring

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
