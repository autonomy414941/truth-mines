module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.RingTheory.Polynomial.Vieta
public import Mathlib.Tactic.Ring

/-!
# Division-free power sums of two split monic polynomials

Over any commutative ring the identity ∏ (X − xᵢ) − ∏ (X − yᵢ) = c
implies equality of the first n−1 moments. The gap at n is −nc.
Neither direction of this computation needs a nonzero constant.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Algebra.IdealPte

open Polynomial Finset

/-- The `k`-th power sum `∑ i, (x i) ^ k` of an `n`-tuple over a commutative semiring. -/
def tuplePowerSum {R : Type*} [CommSemiring R] {n : ℕ} (k : ℕ) (x : Fin n → R) : R :=
  ∑ i : Fin n, (x i) ^ k

/-- Two `n`-tuples `x` and `y` have matching `k`-th moments for all `1 ≤ k ≤ m`. -/
def HasEqualPowerSumsUpTo {R : Type*} [CommSemiring R] {n : ℕ}
    (m : ℕ) (x y : Fin n → R) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ m → tuplePowerSum k x = tuplePowerSum k y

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

lemma eval_monicTuplePoly {R : Type*} [CommRing R] {n : ℕ} (x : Fin n → R) (z : R) :
    (monicTuplePoly x).eval z = ∏ i : Fin n, (z - x i) := by
  unfold monicTuplePoly
  rw [eval_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

/-- A list of n distinct roots accounts for a monic polynomial of degree n. -/
theorem monicTuplePoly_eq_of_roots {R : Type*} [CommRing R] [IsDomain R] {n : ℕ}
    {x : Fin n → R} {P : R[X]} (hm : P.Monic) (hd : P.natDegree = n)
    (hi : Function.Injective x) (hr : ∀ i, P.eval (x i) = 0) : monicTuplePoly x = P := by
  refine (eq_of_monic_of_dvd_of_natDegree_le
    (monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (x i)) hm ?_ ?_).symm
  · have hs : (univ.val.map x) ≤ P.roots := by
      rw [Multiset.le_iff_subset (univ.nodup.map hi)]
      intro a ha
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp ha
      exact (mem_roots hm.ne_zero).mpr (hr i)
    have h := (Multiset.prod_X_sub_C_dvd_iff_le_roots hm.ne_zero _).mpr hs
    rw [Multiset.map_map] at h
    exact h
  · rw [natDegree_finsetProd_X_sub_C_eq_card, card_univ, Fintype.card_fin, hd]

/-- Any `IsIdealPtePolyPair` satisfies `HasPointwisePolyDiff` with the same constant `c`. -/
theorem isIdealPtePolyPair_to_pointwise {R : Type*} [CommRing R] {n : ℕ}
    {x y : Fin n → R} {c : R} (h : IsIdealPtePolyPair x y c) :
    HasPointwisePolyDiff x y c := by
  intro z
  have hsub := congrArg (Polynomial.eval z) h.2
  simpa [eval_sub, eval_C, eval_monicTuplePoly] using hsub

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
theorem esymm_eq_of_const_diff {R : Type*} [CommRing R] {n : ℕ}
    {x y : Fin n → R} {c : R} (h : monicTuplePoly x - monicTuplePoly y = C c) {j : ℕ} (hj : j < n) :
    MvPolynomial.eval x (MvPolynomial.esymm (Fin n) R j) =
      MvPolynomial.eval y (MvPolynomial.esymm (Fin n) R j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp [MvPolynomial.esymm_zero]
  · have hcoeff := congrArg (fun P : R[X] => P.coeff (n - j)) h
    have hpos : n - j ≠ 0 := by omega
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_of_ne_zero hpos,
      monicTuplePoly_coeff_sub x (le_of_lt hj),
      monicTuplePoly_coeff_sub y (le_of_lt hj), sub_eq_zero] at hcoeff
    have hmul := congrArg (fun r : R => (-1 : R) ^ j * r) hcoeff
    change (-1 : R) ^ j * ((-1 : R) ^ j * MvPolynomial.eval x (MvPolynomial.esymm (Fin n) R j)) =
      (-1 : R) ^ j * ((-1 : R) ^ j * MvPolynomial.eval y (MvPolynomial.esymm (Fin n) R j)) at hmul
    rw [← mul_assoc, ← mul_assoc, ← pow_add, Even.neg_one_pow ⟨j, rfl⟩, one_mul, one_mul] at hmul
    exact hmul

/-- A constant polynomial difference implies matching `k`-th
power sums `HasEqualPowerSumsUpTo (n - 1) x y` over **any** commutative ring `R`. -/
theorem moments_of_const_diff {R : Type*} [CommRing R] {n : ℕ}
    {x y : Fin n → R} {c : R} (h : monicTuplePoly x - monicTuplePoly y = C c) :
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
    rw [H x, H y, esymm_eq_of_const_diff h hklt]
    congr 1
    refine Finset.sum_congr rfl ?_
    rintro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo] at hab
    rw [esymm_eq_of_const_diff h (lt_trans hab.2.2 hklt),
      ih b (by omega) (by omega) (by omega)]

/-- The next moment gap is minus n times the constant, with the
same sign for odd and even n. -/
theorem next_moment_of_const_diff {R : Type*} [CommRing R] {n : ℕ}
    {x y : Fin n → R} {c : R} (h : monicTuplePoly x - monicTuplePoly y = C c) (hn : 0 < n) :
    tuplePowerSum n x - tuplePowerSum n y = -(n : R) * c := by
  have H (u : Fin n → R) :=
    congrArg (MvPolynomial.eval u)
      (MvPolynomial.psum_eq_mul_esymm_sub_sum (Fin n) R n hn)
  simp only [map_sub, map_mul, map_natCast, map_sum, map_pow, map_neg, map_one] at H
  have hc := congrArg (fun P : R[X] => P.coeff (n - n)) h
  rw [coeff_sub, monicTuplePoly_coeff_sub x le_rfl, monicTuplePoly_coeff_sub y le_rfl,
    Nat.sub_self, coeff_C_zero] at hc
  have hmom := moments_of_const_diff h
  have hsum :
      (∑ p ∈ antidiagonal n with p.1 ∈ Set.Ioo 0 n,
        (-1 : R) ^ p.1 * MvPolynomial.eval x (MvPolynomial.esymm (Fin n) R p.1) *
          MvPolynomial.eval x (MvPolynomial.psum (Fin n) R p.2)) =
      (∑ p ∈ antidiagonal n with p.1 ∈ Set.Ioo 0 n,
        (-1 : R) ^ p.1 * MvPolynomial.eval y (MvPolynomial.esymm (Fin n) R p.1) *
          MvPolynomial.eval y (MvPolynomial.psum (Fin n) R p.2)) := by
    refine Finset.sum_congr rfl ?_
    rintro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, Finset.mem_antidiagonal, Set.mem_Ioo] at hab
    have hp_eq : MvPolynomial.eval x (MvPolynomial.psum (Fin n) R b) =
        MvPolynomial.eval y (MvPolynomial.psum (Fin n) R b) := by
      simpa [tuplePowerSum, MvPolynomial.psum] using hmom b (by omega) (by omega)
    rw [esymm_eq_of_const_diff h hab.2.2, hp_eq]
  have hx : tuplePowerSum n x = MvPolynomial.eval x (MvPolynomial.psum (Fin n) R n) := by
    simp [tuplePowerSum, MvPolynomial.psum]
  have hy : tuplePowerSum n y = MvPolynomial.eval y (MvPolynomial.psum (Fin n) R n) := by
    simp [tuplePowerSum, MvPolynomial.psum]
  rw [hx, hy, H x, H y, hsum, ← hc, pow_succ]
  ring

end TruthMines.Core.Algebra.IdealPte
