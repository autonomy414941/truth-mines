module

public import TruthMines.HodgeChernLifting.Periods
import Mathlib.Tactic.Abel

/-!
# Independence of the surviving representative

The linear and higher tests depend only on the initial classes modulo
initial boundaries, including for r > 0. The mixed curvature need not
belong to the (0,2) subgroup. Its closedness to the needed precision
follows from the coefficient of u in the Bianchi identity.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

variable {R S : Type*} [Ring R] [Ring S]

section Specialize
open Polynomial

variable {A : Type*} [Ring A]

private theorem constant_map (s : A →+* A) (p : Polynomial A) :
    constantCoeff (mapRingHom s p) = s (constantCoeff p) :=
  coeff_map s 0

variable (L : Family R)

theorem Family.baseCurved : IsCurved (PowerSeries.map L.parity) L.d L.f where
  involutive x := by
    simpa only [constant_map, origin_C] using congrArg constantCoeff (L.curved.involutive (C x))
  odd x := by
    simpa only [constant_map, constant_pencil, origin_C, map_neg]
      using congrArg constantCoeff (L.curved.odd (C x))
  leibniz x y := by
    simpa only [constant_pencil, map_mul constantCoeff, map_add constantCoeff, origin_C, constant_map]
      using congrArg constantCoeff (L.curved.leibniz (C x) (C y))
  square x := by
    simpa only [constant_pencil, map_sub, map_mul constantCoeff, origin_C, constant_total]
      using congrArg constantCoeff (L.curved.square (C x))
  even := by
    simpa only [constant_map, constant_total] using congrArg constantCoeff L.curved.even
  bianchi := by
    simpa only [constant_pencil, constant_total, map_zero]
      using congrArg constantCoeff L.curved.bianchi

theorem Family.mixed_bianchi : L.d L.b + L.e L.f = 0 := by
  have h := congrArg (fun p => Polynomial.coeff p 1) L.curved.bianchi
  have h1 : (total L.f L.b L.c).coeff 1 = L.b := by
    rw [total, coeff_add, coeff_C, ite_eq_right (by decide : 1 ≠ (0:ℕ)), zero_add,
      coeff_X_mul]
    change constantCoeff (C L.b + X * C L.c) = _
    rw [map_add, origin_C, map_mul, origin_X, zero_mul, add_zero]
  rw [pencil_apply, coeff_add, coeff_X_mul, coeff_onCoeffs, coeff_onCoeffs, h1,
    show (total L.f L.b L.c).coeff 0 = L.f from constant_total _ _ _, coeff_zero] at h
  exact h

end Specialize

open PowerSeries

variable {L : Family R} {r : ℕ} (T : PeriodTrace L S)

theorem left_multiple {r : ℕ} {x : PowerSeries R} (h : X^r ∣ x) (y : PowerSeries R) :
    X^r ∣ x * y := by
  obtain ⟨a, rfl⟩ := h
  exact ⟨a*y, mul_assoc _ _ _⟩

theorem right_multiple {r : ℕ} {x : PowerSeries R} (h : X^r ∣ x) (y : PowerSeries R) :
    X^r ∣ y * x := by
  obtain ⟨a, rfl⟩ := h
  refine ⟨y*a, ?_⟩
  rw [← mul_assoc, (commute_X_pow y r).eq, mul_assoc]

/-- At the prescribed precision the boundary space lies inside the
surviving degree-two space, even though the differential is curved. -/
theorem Family.Boundary.survives {z : R} (h : L.Boundary r z) (hf : X^(2*r+1) ∣ L.f) :
    L.Survives r z := by
  obtain ⟨a, b, ha, hd, rfl⟩ := h
  refine ⟨b, ?_, rfl, ?_⟩
  · intro i
    have hh := L.d_mem a ha (i+r)
    rwa [hd, coeff_X_pow_mul] at hh
  · have hdd := L.baseCurved.square a
    rw [hd, map_X_pow_left L.d L.dX] at hdd
    obtain ⟨c, hc⟩ := dvd_sub (left_multiple hf a) (right_multiple hf a)
    rw [show 2*r+1 = r+(r+1) by omega, pow_add, mul_assoc] at hc
    exact ⟨c, X_pow_mul_cancel (hdd.trans hc)⟩

theorem Family.Survives.sub {z w : R} (hz : L.Survives r z) (hw : L.Survives r w) :
    L.Survives r (z-w) := by
  obtain ⟨a, ha, rfl, hda⟩ := hz
  obtain ⟨b, hb, rfl, hdb⟩ := hw
  refine ⟨a-b, fun i => ?_, map_sub _ _ _, ?_⟩
  · rw [map_sub]
    exact L.two.sub_mem (ha i) (hb i)
  · rw [map_sub]
    exact dvd_sub hda hdb

/-- Survivors in the full ring, with no restriction to any particular degree. -/
private def closedRing (L : Family R) (r : ℕ) : Subring R where
  carrier := {z | ∃ a : PowerSeries R, constantCoeff a = z ∧ X^(r+1) ∣ L.d a}
  zero_mem' := ⟨0, map_zero _, by rw [map_zero]; exact dvd_zero _⟩
  one_mem' := by
    have hd := L.baseCurved.leibniz 1 1
    rw [one_mul, map_one (PowerSeries.map L.parity), mul_one, one_mul] at hd
    have h : L.d 1 = 0 := by simpa using hd.symm
    exact ⟨1, map_one _, by rw [h]; exact dvd_zero _⟩
  add_mem' := by
    rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    exact ⟨a+b, map_add _ _ _, by rw [map_add]; exact dvd_add ha hb⟩
  neg_mem' := by
    rintro _ ⟨a, rfl, ha⟩
    exact ⟨-a, map_neg _ _, by rw [map_neg]; exact dvd_neg.mpr ha⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
    refine ⟨a*b, map_mul _ _ _, ?_⟩
    rw [L.baseCurved.leibniz]
    exact dvd_add (left_multiple ha _) (right_multiple hb _)

private theorem closed_mixed (hf : X^(2*r+1) ∣ L.f) :
    constantCoeff L.b ∈ closedRing L r := by
  refine ⟨L.b, rfl, ?_⟩
  rw [eq_neg_of_add_eq_zero_left L.mixed_bianchi, dvd_neg]
  obtain ⟨a, ha⟩ := dvd_trans (pow_dvd_pow X (by omega : r+1 ≤ 2*r+1)) hf
  exact ⟨L.e a, by rw [ha, map_X_pow_left L.e L.eX]⟩

private theorem trace_initial_boundary {z w : R} (hz : L.Boundary r z)
    (hw : w ∈ closedRing L r) : T.special (z * w) = 0 := by
  obtain ⟨a, b, _, ha, rfl⟩ := hz
  obtain ⟨y, rfl, hy⟩ := hw
  have h := T.traceD.closed (a*y)
  rw [L.baseCurved.leibniz, ha, mul_assoc, map_add, map_X_pow_left T.tr T.trX] at h
  obtain ⟨c, hc⟩ := right_multiple hy (PowerSeries.map L.parity a)
  rw [hc, map_X_pow_left T.tr T.trX, pow_succ, mul_assoc, ← mul_add] at h
  have hv := congrArg constantCoeff (X_pow_mul_cancel (h.trans (mul_zero (X^r)).symm))
  rw [map_add, map_mul constantCoeff, constantCoeff_X, zero_mul, add_zero, map_zero] at hv
  rw [← map_mul, T.special_const, hv]

private theorem closed_parity {z : R} (hz : z ∈ closedRing L r) :
    L.parity z ∈ closedRing L r := by
  obtain ⟨a, rfl, b, hb⟩ := hz
  refine ⟨PowerSeries.map L.parity a, ?_, ?_⟩
  · simpa only [coeff_zero_eq_constantCoeff_apply] using coeff_map L.parity 0 a
  · rw [L.baseCurved.odd, hb, map_mul, map_pow, map_X, dvd_neg]
    exact dvd_mul_right _ _

private theorem cyclic_special (z w : R) : T.special (z*w) = T.special (w * L.parity z) := by
  simp only [PeriodTrace.special, map_mul C, T.traceD.cyclic (C z), map_C]

/-- Coefficients invisible to all surviving right multipliers. -/
private def PeriodTrace.invisible (r : ℕ) : AddSubgroup R where
  carrier := {z | ∀ w ∈ closedRing L r, T.special (z*w) = 0}
  zero_mem' := by intro w _; simp [PeriodTrace.special]
  add_mem' := by
    intro x y hx hy w hw
    have e : T.special ((x+y)*w) = T.special (x*w) + T.special (y*w) := by
      simp only [PeriodTrace.special, add_mul, map_add]
    rw [e, hx w hw, hy w hw, add_zero]
  neg_mem' := by
    intro x hx w hw
    have e : T.special (-x*w) = -T.special (x*w) := by
      simp only [PeriodTrace.special, neg_mul, map_neg]
    rw [e, hx w hw, neg_zero]

private theorem invisible_right {x y : R} (hx : x ∈ T.invisible r) (hy : y ∈ closedRing L r) :
    x*y ∈ T.invisible r := by
  intro w hw
  rw [mul_assoc]
  exact hx _ ((closedRing L r).mul_mem hy hw)

private theorem invisible_left {x y : R} (hx : x ∈ closedRing L r) (hy : y ∈ T.invisible r) :
    x*y ∈ T.invisible r := by
  intro w hw
  rw [mul_assoc, cyclic_special T x, mul_assoc]
  exact hy _ ((closedRing L r).mul_mem hw (closed_parity hx))

private theorem coeff_closed {p q : Polynomial R}
    (hp : ∀ i, p.coeff i ∈ closedRing L r) (hq : ∀ i, q.coeff i ∈ closedRing L r) (k : ℕ) :
    (p * q).coeff k ∈ closedRing L r := by
  rw [Polynomial.coeff_mul]
  exact (closedRing L r).sum_mem fun i _ => (closedRing L r).mul_mem (hp i.1) (hq i.2)

private theorem pow_closed {p : Polynomial R} (hp : ∀ i, p.coeff i ∈ closedRing L r)
    (j k : ℕ) : (p ^ j).coeff k ∈ closedRing L r := by
  induction j generalizing k with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split <;> simp
  | succ j ih =>
    rw [pow_succ]
    exact coeff_closed ih hp k

private theorem pow_congr {p q : Polynomial R} (hp : ∀ i, p.coeff i ∈ closedRing L r)
    (hq : ∀ i, q.coeff i ∈ closedRing L r)
    (he : ∀ i, (p-q).coeff i ∈ T.invisible r)
    (j k : ℕ) : (p ^ j - q ^ j).coeff k ∈ T.invisible r := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    have eq : p^(j+1) - q^(j+1) = (p^j - q^j) * p + q^j * (p-q) := by
      rw [pow_succ, pow_succ, sub_mul, mul_sub]
      abel
    rw [eq, Polynomial.coeff_add, Polynomial.coeff_mul, Polynomial.coeff_mul]
    apply (T.invisible r).add_mem
    · exact (T.invisible r).sum_mem fun i _ => invisible_right T (ih i.1) (hp i.2)
    · exact (T.invisible r).sum_mem fun i _ => invisible_left T (pow_closed hq j i.1) (he i.2)

private theorem coeff_representative (hf : X^(2*r+1) ∣ L.f) {z : R}
    (hz : L.Survives r z) (k : ℕ) :
    (Polynomial.C z + Polynomial.X * Polynomial.C (constantCoeff L.b)).coeff k ∈ closedRing L r := by
  obtain ⟨a, _, ha, hd⟩ := hz
  have hm : z ∈ closedRing L r := ⟨a, ha, hd⟩
  rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.X_mul,
    show Polynomial.C (constantCoeff L.b) * Polynomial.X =
      Polynomial.monomial 1 (constantCoeff L.b) by rw [← Polynomial.C_mul_X_pow_eq_monomial, pow_one],
    Polynomial.coeff_monomial]
  apply (closedRing L r).add_mem
  · split
    · exact hm
    · exact (closedRing L r).zero_mem
  · split
    · exact closed_mixed hf
    · exact (closedRing L r).zero_mem

/-- Every single trace coefficient factors through surviving classes
modulo initial boundaries. This includes the mixed noncommutative terms. -/
theorem PeriodTrace.moment_congr (hf : X^(2*r+1) ∣ L.f) {z w : R}
    (hz : L.Survives r z) (he : L.Boundary r (z-w))
    (j k : ℕ) :
    T.special (((Polynomial.C z + Polynomial.X * Polynomial.C (constantCoeff L.b)) ^ j).coeff k) =
    T.special (((Polynomial.C w + Polynomial.X * Polynomial.C (constantCoeff L.b)) ^ j).coeff k) := by
  have hw := hz.sub (he.survives hf)
  rw [sub_sub_cancel] at hw
  have hi : z-w ∈ T.invisible r := fun _ hy => trace_initial_boundary T he hy
  have h := pow_congr T (coeff_representative hf hz) (coeff_representative hf hw)
    (by
      intro i
      rw [add_sub_add_right_eq_sub, ← map_sub, Polynomial.coeff_C]
      split
      · exact hi
      · exact (T.invisible r).zero_mem) j k
  have hv := h 1 (closedRing L r).one_mem
  rw [mul_one, Polynomial.coeff_sub] at hv
  simpa only [PeriodTrace.special, map_sub, sub_eq_zero] using hv

/-- The vanishing locus is a property of the page class. -/
theorem PeriodTrace.vanishing_congr (hf : X^(2*r+1) ∣ L.f) {z w : R}
    (hz : L.Survives r z) (he : L.Boundary r (z-w)) :
    T.Vanishing z ↔ T.Vanishing w := by
  unfold Vanishing
  simp only [T.moment_congr hf hz he]

end TruthMines.HodgeChernLifting
