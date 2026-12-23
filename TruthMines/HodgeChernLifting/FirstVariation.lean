module

public import TruthMines.HodgeChernLifting.Adic
public import TruthMines.HodgeChernLifting.Periods
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NoncommRing

/-!
# Extracting the first variation of the Chern equations

All estimates are in the ideal of the parameter ring. The polynomial
variable records holomorphic degree. A term with two curvature errors
is negligible at the current order even when the two factors do not
commute with the mixed curvature.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open TruthMines.Core.Geometry.Hodge.PolynomialCylinder

open Polynomial

variable {A R : Type*} [CommRing A] [Ring R] [Algebra A R] {I : Ideal A}

theorem thick_pow_sub {p q : R} (h : p - q ∈ thick R I) (n : ℕ) :
    p^n - q^n ∈ thick R I := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, show p^n * p - q^n * q =
      (p^n-q^n)*p + q^n*(p-q) by noncomm_ring]
    exact Submodule.add_mem _ (thick_map (LinearMap.mulRight A p) ih)
      (thick_map (LinearMap.mulLeft A (q^n)) h)

private theorem linear_term (T : R →ₗ[A] A) {p q : R} (h : p - q ∈ thick R I)
    (hc : ∀ z, T (q*z) = T (z*q)) (n k : ℕ) :
    T ((p^(n+1) - q^(n+1))*q^k) - (n+1) • T ((p-q)*q^(n+k)) ∈ I*I := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    have hh := ih (k+1)
    have ht := thick_coeff T (thick_map (LinearMap.mulRight A (q^k))
      (thick_mul h (thick_pow_sub h (n+1))))
    change T ((p-q)*(p^(n+1)-q^(n+1))*q^k) ∈ I*I at ht
    rw [mul_sub, sub_mul, map_sub, mul_assoc (p-q) (q^(n+1)), ← pow_add] at ht
    have e : T ((p^(n+2)-q^(n+2))*q^k) =
        T ((p-q)*p^(n+1)*q^k) + T ((p^(n+1)-q^(n+1))*q^(k+1)) := by
      rw [pow_succ' p (n+1), pow_succ' q (n+1),
        show p * p^(n+1) - q * q^(n+1) =
          (p-q)*p^(n+1) + q*(p^(n+1)-q^(n+1)) by noncomm_ring,
        add_mul, map_add, mul_assoc q, hc, mul_assoc _ (q^k), ← pow_succ]
    rw [e, succ_nsmul, show n+1+k = n+(k+1) by omega]
    rw [show n+1+k = n+(k+1) by omega] at ht
    convert Submodule.add_mem (I*I) ht hh using 1
    abel

private def constant : R →ₗ[A] R[X] where
  toFun := C
  map_add' := map_add _
  map_smul' a x := (smul_C a x).symm

private def takeCoeff (j : ℕ) : R[X] →ₗ[A] R where
  toFun p := p.coeff j
  map_add' p q := coeff_add p q j
  map_smul' a p := coeff_smul a p j

private theorem total_zero_pow (b c : R) (n : ℕ) :
    total 0 b c ^ n = X^n * (C b + X * C c)^n := by
  simp only [total, map_zero, zero_add]
  exact (commute_X _).mul_pow n

private theorem total_zero_coeff (b c : R) (j : ℕ) :
    (total 0 b c ^ j).coeff j = b^j := by
  rw [total_zero_pow, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  change constantCoeff ((C b + X * C c)^j) = _
  rw [map_pow, map_add, map_mul, origin_X, origin_C, zero_mul, add_zero]

theorem coeffTest (l : R →ₗ[A] A) (j : ℕ) (x z b c : R) :
    l (((C x + X * C z) * total 0 b c ^ j).coeff j) = l (x * b^j) := by
  rw [add_mul, coeff_add, coeff_C_mul, total_zero_coeff]
  have h : (X * C z * total 0 b c ^ j).coeff j = 0 := by
    rw [total_zero_pow, ← mul_assoc, mul_assoc X (C z), ← ((commute_X (C z)).pow_left j).eq,
      ← mul_assoc X, ← pow_succ', mul_assoc, coeff_X_pow_mul', ite_eq_right (Nat.not_succ_le_self _)]
  rw [h, add_zero]

theorem strip_error (l : R →ₗ[A] A) (a : R[X]) (b c : R) {f : R}
    (hf : f ∈ thick R I) (j : ℕ) :
    l ((a * total f b c ^ j).coeff j) - l ((a * total 0 b c ^ j).coeff j) ∈ I := by
  have h : total f b c - total 0 b c ∈ thick R[X] I := by
    simp only [total, map_zero, zero_add, add_sub_cancel_right]
    exact thick_map constant hf
  have e := thick_coeff (l.comp (takeCoeff j))
    (thick_map (LinearMap.mulLeft A a) (thick_pow_sub h j))
  change l ((a*(total f b c ^ j - total 0 b c ^ j)).coeff j) ∈ I at e
  rwa [mul_sub, coeff_sub, map_sub] at e

/-- The leading Chern restriction is the usual mixed power trace.
We keep the integer multiplicity explicit. -/
theorem first_chern (l : R →ₗ[A] A) {s : R →+* R}
    (hcyc : ∀ u v, l (u*v) = l (v*s u))
    (b c : R) {f : R} (hf : f ∈ thick R I)
    (he : mapRingHom s (total 0 b c) = total 0 b c)
    (j : ℕ) (hp : l ((total f b c ^ (j+1)).coeff j) = 0) :
    (j+1) • l (f * b^j) ∈ I*I := by
  let p := total f b c
  let q := total 0 b c
  let T := l.comp (takeCoeff j)
  have hd : p - q = C f := by simp [p, q, total]
  have h : p - q ∈ thick R[X] I := by rw [hd]; exact thick_map constant hf
  have hc : ∀ z, T (q*z) = T (z*q) := by
    have htr : IsTrace s 0 l.toAddMonoidHom := ⟨hcyc,fun _ => map_zero _⟩
    intro z
    have h₀ := htr.polynomial.cyclic q z
    rw [show mapRingHom s q = q from he] at h₀
    have e := congrArg (fun r : A[X] => r.coeff j) h₀
    simp only [coeff_coeffMap] at e
    exact e
  have hz : (q^(j+1)).coeff j = 0 := by
    unfold q
    rw [total_zero_pow, coeff_X_pow_mul', ite_eq_right (Nat.not_succ_le_self _)]
  have ht := linear_term T h hc j 0
  rw [hd, add_zero, pow_zero, mul_one] at ht
  change l ((p^(j+1) - q^(j+1)).coeff j) - (j+1) • l ((C f * q^j).coeff j) ∈ I*I at ht
  rw [coeff_sub, map_sub, show l ((p^(j+1)).coeff j) = 0 from hp, hz,
    map_zero, sub_zero, zero_sub, coeff_C_mul, show (q^j).coeff j = b^j from
      total_zero_coeff b c j] at ht
  simpa only [neg_neg] using Submodule.neg_mem _ ht

end TruthMines.HodgeChernLifting
