module

public import TruthMines.HodgeChernLifting.Descent
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Abel

/-!
# Lifting through nonzero degree-two obstruction spaces

The initial error has order at least 2r+1. A correction to an error of
order n loses at most r orders, so its square has order strictly above n.
The Bianchi identity and all trace powers are used before looking for
the correction. The coefficientwise limit is a single formal solution.
-/

@[expose] public section
noncomputable section

namespace TruthMines.HodgeChernLifting

open PowerSeries

variable {R S : Type*} [Ring R] [Ring S]

private theorem ordered_product {i j : ℕ} {x y : PowerSeries R}
    (hx : X^i ∣ x) (hy : X^j ∣ y) : X^(i+j) ∣ x*y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  refine ⟨a*b, ?_⟩
  rw [pow_add, mul_assoc, ← mul_assoc a, (commute_X_pow a j).eq, mul_assoc, mul_assoc]

private theorem weaker_order {i j : ℕ} (h : i ≤ j) {x : PowerSeries R}
    (hx : X^j ∣ x) : X^i ∣ x :=
  dvd_trans (pow_dvd_pow X h) hx

private theorem order_one {r : ℕ} {x : PowerSeries R} (h : X ^ (r+1) ∣ x) :
    X ∣ x := by
  simpa using weaker_order (i := 1) (by omega) h

variable (L : Family R)

private theorem error_mem {x : PowerSeries R} (hx : ∀ i, coeff i x ∈ L.one) (i : ℕ) :
    coeff i (L.error x) ∈ L.two := by
  rw [Family.error, map_add, map_add, coeff_mul]
  refine L.two.add_mem (L.two.add_mem (L.f_mem i) (L.d_mem x hx i)) ?_
  exact L.two.sum_mem (fun k _ => L.mul_mem _ (hx k.1) _ (hx k.2))

/-- Division by the error order exhibits a surviving two-class. -/
theorem Family.surviving_error {r n : ℕ} {x z : PowerSeries R}
    (hx : ∀ i, coeff i x ∈ L.one) (hxv : X ^ (r+1) ∣ x)
    (he : L.error x = X ^ n * z) : L.Survives r (constantCoeff z) := by
  refine ⟨z, ?_, rfl, ?_⟩
  · intro i
    have hz := error_mem L hx (i+n)
    rwa [he, coeff_X_pow_mul] at hz
  · have hb := L.bianchi hx
    rw [he, map_X_pow_left L.d L.dX, mul_assoc, ← mul_assoc x,
      (commute_X_pow x n).eq, mul_assoc, ← mul_sub] at hb
    rw [X_pow_mul_cancel hb]
    exact dvd_sub (right_multiple hxv z) (left_multiple hxv z)

private theorem improves {r n : ℕ} (hn : 2*r+1 ≤ n)
    {x z a b : PowerSeries R} (hxv : X ^ (r+1) ∣ x)
    (he : L.error x = X ^ n * z) (ha : L.d a = X ^ r * b)
    (hb : constantCoeff b = constantCoeff z) :
    X ^ (n+1) ∣ L.error (x - X^(n-r) * a) := by
  let w := X^(n-r) * a
  have hw : X^(n-r) ∣ w := ⟨a, rfl⟩
  have hd : L.d w = X^n * b := by
    unfold w
    rw [ map_X_pow_left L.d L.dX, ha, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (by omega : r ≤ n)]
  have hmain : X^(n+1) ∣ L.error x - L.d w := by
    rw [he, hd, ← mul_sub]
    have hv : X ∣ z - b := X_dvd_iff.mpr (by rw [map_sub, hb, sub_self])
    obtain ⟨q, hq⟩ := hv
    refine ⟨q, ?_⟩
    rw [hq, ← mul_assoc, pow_succ]
  have hexp : L.error (x - w) =
      L.error x - L.d w - x*w - w*x + w*w := by
    simp only [Family.error, map_sub]
    noncomm_ring
  change X^(n+1) ∣ L.error (x - w)
  rw [hexp]
  exact dvd_add (dvd_sub (dvd_sub hmain
    (weaker_order (by omega) (ordered_product hxv hw)))
    (weaker_order (by omega) (ordered_product hw hxv)))
    (weaker_order (by omega) (ordered_product hw hw))

variable {L} [HasUniqueDiv S] (T : PeriodTrace L S)

private theorem lift_step {r n : ℕ} (hn : 2*r+1 ≤ n)
    (hT : T.Periods) (hdet : T.Detects r)
    {x : PowerSeries R} (hx : ∀ i, coeff i x ∈ L.one) (hxv : X ^ (r+1) ∣ x)
    (he : X ^ n ∣ L.error x) :
    ∃ y : PowerSeries R, (∀ i, coeff i y ∈ L.one) ∧ X ^ (r+1) ∣ y ∧
      X ^ (n+1) ∣ L.error y ∧ X ^ (n-r) ∣ y - x := by
  obtain ⟨z, hz⟩ := he
  obtain ⟨a, b, ha, hd, hb⟩ := hdet _ (L.surviving_error hx hxv hz)
    (T.error_moments hT hx (order_one hxv) (by omega) hz)
  refine ⟨x - X^(n-r)*a, ?_, ?_, improves L hn hxv hz hd hb, ?_⟩
  · intro i
    rw [map_sub, coeff_X_pow_mul']
    refine L.one.sub_mem (hx i) ?_
    split
    · exact ha _
    · exact L.one.zero_mem
  · exact dvd_sub hxv (weaker_order (j := n-r) (by omega) ⟨a, rfl⟩)
  · refine ⟨-a, ?_⟩
    rw [mul_neg]
    abel

private theorem error_congr (L : Family R) {x y : PowerSeries R} {k : ℕ}
    (hd : X^k ∣ x-y) : X^k ∣ L.error x - L.error y := by
  have hd' : X^k ∣ L.d (x-y) := by
    obtain ⟨a, ha⟩ := hd
    exact ⟨L.d a, by rw [ha, map_X_pow_left L.d L.dX]⟩
  have he : L.error x - L.error y = L.d (x-y) + (x-y)*x + y*(x-y) := by
    simp only [Family.error, map_sub]
    noncomm_ring
  rw [he]
  exact dvd_add (dvd_add hd' (left_multiple hd x)) (right_multiple hd y)

private theorem compatible_limit (x : ℕ → PowerSeries R)
    (h : ∀ k, X^(k+1) ∣ x (k+1) - x k) :
    ∃ a : PowerSeries R, ∀ k, X^(k+1) ∣ a - x k := by
  refine ⟨PowerSeries.mk fun i => coeff i (x i), ?_⟩
  intro k
  refine X_pow_dvd_iff.mpr fun i hi => ?_
  rw [map_sub, coeff_mk, sub_eq_zero]
  have hik : i ≤ k := by omega
  clear hi
  induction k, hik using Nat.le_induction with
  | base => rfl
  | succ k hik ih =>
    have he := X_pow_dvd_iff.mp (h k) i (by omega)
    rw [map_sub, sub_eq_zero] at he
    exact ih.trans he.symm

/-- **Nonlinear Chern-period lifting criterion.** With a reference jet flat
modulo t^(2r+1), the degree-two page may be nonzero. Only survivors satisfying
*all* the mixed power identities must already be initial boundaries.
Under this test a formal solution preserving the r-jet exists exactly when
the reference Chern periods obey the Hodge filtration bound. -/
theorem chernPeriodCriterion (r : ℕ) (hF : X ^ (2*r+1) ∣ L.f)
    (h : T.Detects r) : L.HasLift r ↔ T.Periods := by
  refine ⟨T.periods_of_hasLift, fun hP => ?_⟩
  let Good (k : ℕ) := {x : PowerSeries R // (∀ i, coeff i x ∈ L.one) ∧
    X^(r+1) ∣ x ∧ X^(2*r+1+k) ∣ L.error x}
  let init : Good 0 := ⟨0, by simp, dvd_zero _, by simpa [Family.error] using hF⟩
  have next_step (k : ℕ) (x : Good k) : ∃ y : Good (k+1), X^(k+1) ∣ y.val - x.val := by
    obtain ⟨y, hy, hyv, he, hd⟩ := lift_step T (n := 2*r+1+k) (by omega) hP h
      x.property.1 x.property.2.1 x.property.2.2
    exact ⟨⟨y, hy, hyv, he⟩, weaker_order (by omega) hd⟩
  let seq : ∀ k, Good k := Nat.rec init (fun k x => (next_step k x).choose)
  have hs (k : ℕ) : X^(k+1) ∣ (seq (k+1)).val - (seq k).val :=
    (next_step k (seq k)).choose_spec
  obtain ⟨x, hx⟩ := compatible_limit (fun k => (seq k).val) hs
  refine ⟨x, ?_, ?_, ?_⟩
  · intro i
    have he := X_pow_dvd_iff.mp (hx i) i (by omega)
    rw [map_sub, sub_eq_zero] at he
    rw [he]
    exact (seq i).property.1 i
  · have hd := dvd_add (hx r) (seq r).property.2.1
    rwa [sub_add_cancel] at hd
  · refine PowerSeries.ext fun k => ?_
    have hd := error_congr L (hx k)
    have he := weaker_order (i := k+1) (by omega) (seq k).property.2.2
    have hq := dvd_add hd he
    rw [sub_add_cancel] at hq
    rw [map_zero]
    exact X_pow_dvd_iff.mp hq k (by omega)

end TruthMines.HodgeChernLifting
