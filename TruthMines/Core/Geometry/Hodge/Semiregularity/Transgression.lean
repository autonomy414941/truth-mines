module

public import TruthMines.Core.Geometry.Hodge.Semiregularity.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-!
# Traces of powers in curved superalgebras

The transgression parameter here is a fresh central indeterminate. Even
when the coefficient ring is noncommutative, differentiating under the
graded trace puts every term into the same cyclic order.
-/

@[expose] public section
noncomputable section

namespace TruthMines.Core.Geometry.Hodge.Semiregularity

open TruthMines.Core.Geometry.Hodge.PolynomialCylinder

open Polynomial

variable {A B : Type*} [Ring A] [Ring B]

variable {s : A →+* A} {d : A →+ A} {f : A} {tr : A →+ B}

theorem IsTrace.polynomial (h : IsTrace s d tr) :
    IsTrace (mapRingHom s) (coeffMap d) (coeffMap tr) where
  cyclic p q := by
    induction p using Polynomial.induction_on' with
    | add p w hp hw => simp only [add_mul, map_add, hp, hw, mul_add]
    | monomial i a =>
      induction q using Polynomial.induction_on' with
      | add q w hq hw => simp only [mul_add, map_add, hq, hw, add_mul]
      | monomial j b =>
        change _ = coeffMap tr (monomial j b * (monomial i a).map s)
        rw [map_monomial, monomial_mul_monomial, monomial_mul_monomial, coeffMap_monomial,
          coeffMap_monomial, h.cyclic, Nat.add_comm i j]
  closed p := by
    ext i
    rw [coeff_coeffMap, coeff_coeffMap, h.closed, coeff_zero]

theorem IsCurved.polynomial (h : IsCurved s d f) :
    IsCurved (mapRingHom s) (coeffMap d) (C f) where
  involutive := map_involutive s h.involutive
  odd := coeffMap_map_anti s d h.odd
  leibniz := coeffMap_mul s d h.leibniz
  square p := by
    ext i
    simp only [coeff_coeffMap, coeff_sub, coeff_C_mul, coeff_mul_C, h.square]
  even := by simp [h.even]
  bianchi := by rw [coeffMap_C, h.bianchi, map_zero]

/-- Curvature of an odd perturbation. -/
def twist (d : A →+ A) (f a : A) : A := f + d a + a * a

theorem IsCurved.twist_even (h : IsCurved s d f) {a : A} (ha : s a = -a) :
    s (twist d f a) = twist d f a := by
  have hd := h.odd a
  rw [ha, map_neg, neg_inj] at hd
  simp only [twist, map_add, h.even, ← hd, map_mul, ha, neg_mul_neg]

/-- Bianchi identity for the perturbed differential. -/
theorem IsCurved.twist_bianchi (h : IsCurved s d f) {a : A} (ha : s a = -a) :
    d (twist d f a) = twist d f a * a - a * twist d f a := by
  simp only [twist, map_add, h.bianchi, h.square, h.leibniz, ha]
  noncomm_ring

private theorem IsCurved.twist_pow (h : IsCurved s d f) {a : A} (ha : s a = -a) (j : ℕ) :
    d (twist d f a ^ j) = twist d f a ^ j * a - a * twist d f a ^ j := by
  induction j with
  | zero =>
    have hd := h.leibniz 1 1
    rw [one_mul, map_one s, mul_one, one_mul] at hd
    have : d 1 = 0 := by simpa using hd.symm
    simp [this]
  | succ j ih =>
    rw [pow_succ, h.leibniz, ih, h.twist_bianchi ha, map_pow, h.twist_even ha]
    noncomm_ring

theorem variation (h : IsCurved s d f) (T : IsTrace s d tr)
    {a b : A} (ha : s a = -a) (hb : s b = -b) (j : ℕ) :
    tr ((d b + b * a + a * b) * (twist d f a ^ j)) = 0 := by
  let K := twist d f a ^ j
  have hx := T.closed (b * K)
  rw [h.leibniz, hb, show d K = K * a - a * K from h.twist_pow ha j,
    neg_mul, mul_sub, neg_sub, ← mul_assoc b K a, ← mul_assoc b a K,
    map_add, map_sub] at hx
  change tr ((d b + b * a + a * b) * K) = 0
  rw [add_mul, add_mul, map_add, map_add, mul_assoc a, T.cyclic a (b * K),
    ha, mul_neg, map_neg]
  simpa only [sub_eq_add_neg, add_assoc] using hx

private theorem trace_derivative_aux {s' : Polynomial A →+* Polynomial A}
    {g : Polynomial A →+ Polynomial A} {t : Polynomial A →+ Polynomial B}
    (T : IsTrace s' g t) (p : Polynomial A) (he : s' p = p)
    (hd : ∀ j : ℕ, t (derivative p * p ^ j) = 0) (m n : ℕ) :
    t (derivative (p ^ m) * p ^ n) = 0 := by
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, derivative_mul, add_mul, map_add, mul_assoc, ← pow_succ',
      ih, zero_add, mul_assoc, T.cyclic (p ^ m), map_pow, he,
      mul_assoc, ← pow_add, hd]

theorem origin_X : constantCoeff (X : Polynomial A) = 0 := coeff_X_zero
theorem origin_C (x : A) : constantCoeff (C x) = x := coeff_C_zero

private def atOne (A : Type*) [Ring A] : Polynomial A →+* A :=
  eval₂RingHom' (RingHom.id A) 1 (fun _ => Commute.one_right _)

@[simp] private theorem atOne_C (x : A) : atOne A (C x) = x := by
  rw [atOne, eval₂RingHom'_apply, eval₂_C]
  rfl

@[simp] private theorem atOne_X : atOne A X = 1 := by
  rw [atOne, eval₂RingHom'_apply, eval₂_X]

private theorem atOne_coeffMap (g : A →+ B) (p : Polynomial A) :
    atOne B (coeffMap g p) = g (atOne A p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | monomial i a =>
    simp only [coeffMap_monomial, atOne, eval₂RingHom'_apply, eval₂_monomial,
      one_pow, mul_one, RingHom.id_apply]

/-- Invariance of every traced power under an arbitrary odd perturbation of
a curved differential. There is no nilpotence or commutativity restriction
on the perturbation. -/
theorem IsCurved.trace_twist_pow [HasUniqueDiv B] (h : IsCurved s d f)
    (T : IsTrace s d tr) {a : A} (ha : s a = -a) (j : ℕ) :
    tr (twist d f a ^ j) = tr (f ^ j) := by
  let v : Polynomial A := X * C a
  let K := twist (coeffMap d) (C f) v
  have hv : mapRingHom s v = -v := by
    simp [v, ha, coe_mapRingHom]
  have hc : mapRingHom s (C a) = -C a := by
    simp [ha, coe_mapRingHom]
  have hdv : derivative v = C a := by simp [v, derivative_mul]
  have hdK : derivative K = coeffMap d (C a) + C a * v + v * C a := by
    dsimp only [K, twist]
    rw [map_add, map_add, derivative_C, zero_add, ← coeffMap_derivative, hdv, derivative_mul, hdv,
      add_assoc]
  have hcalc (n : ℕ) : coeffMap tr (derivative K * K ^ n) = 0 := by
    rw [hdK]
    exact variation h.polynomial T.polynomial hv hc n
  have hz : derivative (coeffMap tr (K ^ j)) = 0 := by
    rw [← coeffMap_derivative]
    simpa only [pow_zero, mul_one] using
      trace_derivative_aux T.polynomial K (h.polynomial.twist_even hv) hcalc j 0
  have he := congrArg (atOne B) (eq_C_of_derivative_eq_zero hz)
  rw [atOne_coeffMap, atOne_C, coeff_coeffMap] at he
  have h0 : (K ^ j).coeff 0 = f ^ j := by
    change constantCoeff (K ^ j) = _
    simp only [K, twist, v, coeffMap_X_mul, coeffMap_C, map_pow, map_add, map_mul,
      origin_X, origin_C, zero_mul, add_zero]
  rw [h0, map_pow] at he
  simpa only [K, twist, map_add, atOne_coeffMap, map_mul, atOne_C, v, atOne_X,
    one_mul] using he

end TruthMines.Core.Geometry.Hodge.Semiregularity
