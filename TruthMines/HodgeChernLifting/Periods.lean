module

public import TruthMines.HodgeChernLifting.Transgression
import Mathlib.Tactic.NoncommRing

/-!
# The nonlinear restriction on the first curvature error

Write t for the formal parameter and u for the polynomial marker. At
error order n we substitute t^n u for u. Dividing the curvature by t^n
and specializing gives z + u b₀. The coefficients below degree j of
the normalized traced j-th power vanish. The comparison retains
the nonlinear trace equations, in particular when their differentials
at z = 0 vanish.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

variable {A B R S : Type*} [Ring A] [Ring B] [Ring R] [Ring S]

section Polynomial

open Polynomial

theorem pencil_apply (d e : A →+ A) (v : Polynomial A) :
    pencil d e v = onCoeffs d v + X * onCoeffs e v := rfl

private theorem pencil_trace {s : A →+* A} {d e : A →+ A} {tr : A →+ B}
    (h : IsTrace s d tr) (h' : ∀ x, tr (e x) = 0) :
    IsTrace (mapRingHom s) (pencil d e) (onCoeffs tr) where
  cyclic := h.polynomial.cyclic
  closed p := by
    have he : onCoeffs tr (onCoeffs e p) = 0 := by
      ext i
      simp only [coeff_onCoeffs, h', coeff_zero]
    rw [pencil_apply, map_add, h.polynomial.closed, onCoeffs_X_mul, he, mul_zero, add_zero]

theorem constant_pencil (d e : A →+ A) (p : Polynomial A) :
    constantCoeff (pencil d e p) = d (constantCoeff p) := by
  rw [pencil_apply, map_add, map_mul, origin_X, zero_mul, add_zero]
  exact coeff_onCoeffs d p 0

theorem constant_total (f b c : A) :
    constantCoeff (total f b c) = f := by
  rw [total, map_add, origin_C, map_mul, origin_X, zero_mul, add_zero]

variable (L : Family R)

theorem Family.odd {x : PowerSeries R} (hx : ∀ i, PowerSeries.coeff i x ∈ L.one) :
    mapRingHom (PowerSeries.map L.parity) (C x) = -C x := by
  have he : PowerSeries.map L.parity x = -x := by
    apply PowerSeries.ext
    intro i
    rw [PowerSeries.coeff_map, map_neg, L.one_odd _ (hx i)]
  rw [coe_mapRingHom, map_C, he, map_neg]

theorem total_twist (d e : A →+ A) (f b c x : A) :
    twist (pencil d e) (total f b c) (C x) =
      total (twist d f x) (b + e x) c := by
  simp only [twist, pencil_apply, total, onCoeffs_C, map_add, map_mul, mul_add]
  abel

/-- Bianchi on the (0,2) component, obtained by setting u = 0. -/
theorem Family.bianchi {x : PowerSeries R} (hx : ∀ i, PowerSeries.coeff i x ∈ L.one) :
    L.d (L.error x) = L.error x * x - x * L.error x := by
  have h := L.curved.twist_bianchi (L.odd hx)
  rw [total_twist] at h
  simpa only [constant_pencil, constant_total, map_sub, map_mul, origin_C, twist, Family.error]
    using congrArg constantCoeff h

private theorem unique_poly [HasUniqueDiv B] : HasUniqueDiv (Polynomial B) where
  nsmul_right_injective := by
    intro n hn a b h
    refine Polynomial.ext fun i => ?_
    apply nsmul_right_injective hn
    simpa only [coeff_smul] using congrArg (fun p : Polynomial B => p.coeff i) h

/-- Chern powers of the whole pencil are independent of the odd correction. -/
theorem IsCurved.pencil_invariant [HasUniqueDiv B] {s : A →+* A}
    {d e : A →+ A} {f b c : A} {tr : A →+ B}
    (h : IsCurved (mapRingHom s) (pencil d e) (total f b c))
    (htr : IsTrace s d tr) (he : ∀ y, tr (e y) = 0)
    {x : A} (hx : mapRingHom s (C x) = -C x) (j : ℕ) :
    onCoeffs tr (total (twist d f x) (b + e x) c ^ j) =
      onCoeffs tr (total f b c ^ j) := by
  let _ := unique_poly (B := B)
  rw [← total_twist]
  exact h.trace_twist_pow (pencil_trace htr he) hx j

variable [HasUniqueDiv S]

private theorem unique_series : HasUniqueDiv (PowerSeries S) where
  nsmul_right_injective := by
    intro n hn a b h
    refine PowerSeries.ext fun k => ?_
    apply nsmul_right_injective hn
    simpa only [map_nsmul] using congrArg (PowerSeries.coeff k) h

variable {L} (T : PeriodTrace L S)

/-- All traced curvature polynomials are unchanged by adding an arbitrary
(0,1) power series. -/
theorem PeriodTrace.invariant {x : PowerSeries R} (hx : ∀ i, PowerSeries.coeff i x ∈ L.one)
    (j : ℕ) :
    onCoeffs T.tr (total (L.error x) (L.b + L.e x) L.c ^ j) =
      onCoeffs T.tr (total L.f L.b L.c ^ j) := by
  let _ := unique_series (S := S)
  exact L.curved.pencil_invariant T.traceD T.closedE (L.odd hx) j

theorem PeriodTrace.periods_of_hasLift {r : ℕ} (h : L.HasLift r) : T.Periods := by
  obtain ⟨x, hx, _, he⟩ := h
  intro j
  rw [← T.invariant hx j, he, total, map_zero, zero_add,
    (Polynomial.commute_X _).mul_pow, onCoeffs_X_pow_mul]
  exact dvd_mul_right _ _

end Polynomial

open PowerSeries

theorem map_X_pow_left (g : PowerSeries R →+ PowerSeries S)
    (h : ∀ x, g (X * x) = X * g x) (i : ℕ) (a : PowerSeries R) :
    g (X ^ i * a) = X ^ i * g a := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', mul_assoc, h, ih, ← mul_assoc, ← pow_succ']

section Dilation

variable (s : R) (hs : ∀ a, Commute a s)

private def dilate (hs : ∀ a, Commute a s) : Polynomial R →+* Polynomial R :=
  Polynomial.eval₂RingHom' Polynomial.C (Polynomial.C s * Polynomial.X)
    (fun a => ((hs a).map Polynomial.C).mul_right (Polynomial.commute_X _).symm)

private theorem dilate_C (a : R) :
    dilate s hs (Polynomial.C a) = Polynomial.C a := by
  rw [dilate, Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_C]

private theorem dilate_X :
    dilate s hs Polynomial.X = Polynomial.C s * Polynomial.X := by
  rw [dilate, Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_X]

private theorem dilate_coeff (k : ℕ) (p : Polynomial R) :
    (dilate s hs p).coeff k = s^k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, Polynomial.coeff_add, Polynomial.coeff_add, hp, hq, mul_add]
  | monomial i a =>
    rw [dilate, Polynomial.eval₂RingHom'_apply, Polynomial.eval₂_monomial,
      (Polynomial.commute_X _).symm.mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial,
      Polynomial.coeff_monomial, ((hs a).pow_right i).eq]
    split
    · subst i; rfl
    · rw [mul_zero]

include hs in
/-- Give the curvature error and the degree marker the same central
scale. Comparing weight k in the j-th power works in any source ring. -/
theorem leading_comparison (k j : ℕ) (z b c : R) :
    s^k * (total (s * z) b c ^ j).coeff k =
      s^j * (total z b (s * c) ^ j).coeff k := by
  have hc (q : Polynomial R) : Commute (Polynomial.C s) q := by
    show _ * q = q * _
    ext i
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_mul_C, (hs _).eq]
  have h : dilate s hs (total (s * z) b c) =
      Polynomial.C s * total z b (s * c) := by
    unfold total
    rw [map_add (dilate s hs), dilate_C, map_mul (dilate s hs), dilate_X,
      map_add (dilate s hs), dilate_C, map_mul (dilate s hs), dilate_X, dilate_C,
      map_mul Polynomial.C, map_mul Polynomial.C, mul_add _ (Polynomial.C z),
      ← mul_assoc, (hc Polynomial.X).eq, mul_assoc Polynomial.X]
    simp only [mul_assoc]
  rw [← dilate_coeff s hs, map_pow, h, (hc _).mul_pow, ← map_pow,
    Polynomial.coeff_C_mul]

end Dilation

variable {L : Family R} (T : PeriodTrace L S)

/-- The special trace depends solely on the constant term. -/
theorem PeriodTrace.special_const (a : PowerSeries R) :
    T.special (constantCoeff a) = constantCoeff (T.tr a) := by
  obtain ⟨q, hq⟩ := X_dvd_iff.mpr
    (show constantCoeff (a - C (constantCoeff a)) = 0 by simp)
  have h := congrArg (fun y => constantCoeff (T.tr y)) hq
  simp only [map_sub, T.trX, map_mul, constantCoeff_X, zero_mul] at h
  exact (sub_eq_zero.mp h).symm

/-- Every individual obstruction-degree component vanishes, with all word
orders retained. No dimension hypothesis enters this restriction. -/
theorem PeriodTrace.error_moments [HasUniqueDiv S] (hT : T.Periods)
    {x : PowerSeries R} (hx : ∀ i, coeff i x ∈ L.one)
    (hx0 : X ∣ x) {n : ℕ} (hn : n ≠ 0) {z : PowerSeries R} (he : L.error x = X^n * z) :
    T.Vanishing (constantCoeff z) := by
  intro j k hk
  obtain ⟨q, hq⟩ := hT j
  have h := T.invariant hx j
  rw [he, hq] at h
  have hv := congrArg (fun p => Polynomial.coeff p k) h
  rw [coeff_onCoeffs, Polynomial.coeff_X_pow_mul', ite_eq_right (Nat.not_le.mpr hk)] at hv
  have ht := congrArg T.tr (leading_comparison (X^n) (fun a => commute_X_pow a n)
    k j z (L.b + L.e x) L.c)
  rw [← pow_mul, ← pow_mul] at ht
  rw [map_X_pow_left T.tr T.trX, map_X_pow_left T.tr T.trX, hv, mul_zero] at ht
  have ht' := congrArg constantCoeff
    (X_pow_mul_cancel (ht.symm.trans (mul_zero (X ^ (n*j) : PowerSeries S)).symm))
  rw [← T.special_const, map_zero, ← Polynomial.coeff_map, ← Polynomial.coe_mapRingHom,
    map_pow] at ht'
  obtain ⟨a, ha⟩ := hx0
  have he0 : constantCoeff (L.e x) = 0 := by
    rw [ha, L.eX, map_mul, constantCoeff_X, zero_mul]
  simpa only [total, Polynomial.coe_mapRingHom, Polynomial.map_add, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_C, map_add, he0, add_zero, map_mul, map_pow,
    constantCoeff_X, zero_pow hn, zero_mul, map_zero, mul_zero] using ht'

end TruthMines.HodgeChernLifting
