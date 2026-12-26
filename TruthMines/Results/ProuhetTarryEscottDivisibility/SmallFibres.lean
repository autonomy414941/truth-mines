module

public import TruthMines.Results.ProuhetTarryEscottDivisibility.SplitFibres
public import Mathlib.Tactic.FinCases

/-!
# Single-class obstructions at 2 and 3

If all n roots of one fibre have residue c, translate c to zero.
Modulo p² the polynomial then has only degrees n−1, n and n+1.
At 3, vanishing of the first derivative at both other residues forces
9 ∣ n. At 2, a constant outside factor removes degree n+1, and
vanishing of the first two Taylor coefficients forces 8 ∣ n when 4 ∣ n.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ProuhetTarryEscottDivisibility.ThickRoots.Fibre

open Finset Polynomial

variable {p d : ℕ} [Fact p.Prime] {ι : Type*} (A B : Fibre p ι)

private lemma single (c : ZMod (p^2)) (hn : A.inside.card = d+1)
    (hc : A.mult (red p c) = A.inside.card) :
    ∃ Q : (ZMod (p^2))[X], A.poly.comp (X + C c) = X^d * Q ∧
      Q.natDegree ≤ A.outside.natDegree + 1 ∧ IsUnit (Q.coeff 1) := by
  let : Fact (1 < p^2) := ⟨Nat.one_lt_pow (by decide) (Fact.out : p.Prime).one_lt⟩
  have hd := X_sub_C_pow_dvd_iff.mp (A.retained c)
  rw [hc, hn, Nat.add_sub_cancel] at hd
  obtain ⟨Q, hQ⟩ := hd
  have hr : Q.map (red p) = C (red p A.u) * X := by
    have h := congrArg (Polynomial.map (red p)) hQ
    rw [map_comp, A.reduce_poly, Polynomial.map_add, map_X, map_C, mul_comp, C_comp,
      Polynomial.prod_comp, Polynomial.map_mul, Polynomial.map_pow, map_X] at h
    have he : (∏ i ∈ A.inside, (X - C (red p (A.roots i))).comp (X + C (red p c))) =
        X^A.inside.card := by
      rw [← prod_const]
      refine prod_congr rfl fun i hi => ?_
      rw [sub_comp, X_comp, C_comp, card_filter_eq_iff.mp hc i hi, add_sub_cancel_right]
    rw [he, hn, pow_succ X d, mul_left_comm] at h
    exact mul_left_cancel₀ (pow_ne_zero d X_ne_zero) h.symm
  refine ⟨Q, hQ, ?_, unit_of_red ?_⟩
  · by_cases hz : Q = 0
    · simp [hz]
    have h₁ : (A.poly.comp (X + C c)).natDegree ≤ A.outside.natDegree + (d+1) := by
      refine natDegree_comp_le.trans ?_
      rw [natDegree_X_add_C, mul_one]
      refine natDegree_mul_le.trans ?_
      rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
      simp [hn]
    rw [hQ, (monic_X_pow d).natDegree_mul' hz, natDegree_X_pow] at h₁
    omega
  · rw [← coeff_map, hr, coeff_C_mul, coeff_X_one, mul_one]
    exact A.nz

private lemma vanish {c z : ZMod (p^2)} (he : A.poly - B.poly = C z)
    (t : ZMod (p^2)) {j : ℕ} (hj : 0 < j) (ht : j+2 ≤ B.mult (red p (c+t))) :
    ((A.poly.comp (X + C c)).comp (X + C t)).coeff j = 0 := by
  have h := X_pow_dvd_iff.mp (X_sub_C_pow_dvd_iff.mp (B.retained (c+t))) j (by omega)
  rw [comp_assoc, add_comp, X_comp, C_comp, add_assoc, ← map_add, add_comm t c,
    sub_eq_iff_eq_add.mp he, add_comp, C_comp, coeff_add, coeff_C_of_ne_zero hj.ne', zero_add]
  exact h

section Three

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

private lemma triadic_single (A B : Fibre 3 ι) {z : ZMod (3^2)} (he : A.poly - B.poly = C z)
    (c : ZMod (3^2)) (hc : A.mult (red 3 c) = A.inside.card) (hn : 2 ≤ A.inside.card)
    (h₁ : 3 ≤ B.mult (red 3 (c+1))) (h₂ : 3 ≤ B.mult (red 3 (c+ -1))) :
    9 ∣ A.inside.card := by
  obtain ⟨l, hl⟩ : ∃ l, A.inside.card = l+1+1 := ⟨A.inside.card - 2, by omega⟩
  obtain ⟨Q, hQ, hdeg, hunit⟩ := A.single c hl hc
  let a := Q.coeff 0
  let b := Q.coeff 1
  let e := Q.coeff 2
  have hform : A.poly.comp (X + C c) = C a * X^(l+1) + C b * X^(l+1+1) +
      C e * X^(l+1+1+1) := by
    have hq := Q.as_sum_range_C_mul_X_pow' (n := 3) (by have := A.size; omega)
    simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, mul_one, pow_one] at hq
    rw [hQ]
    unfold a b e
    conv => lhs; rw [hq]
    ring
  have ht (t : ZMod (3^2)) (hu : IsUnit t) (hm : 3 ≤ B.mult (red 3 (c+t))) :
      a * (↑(l+1 : ℕ) : ZMod (3^2)) + b * (↑(l+1+1 : ℕ) : ZMod (3^2)) * t + e * (↑(l+1+1+1 : ℕ) : ZMod (3^2)) * t^2 = 0 := by
    have hv := A.vanish B he t (by decide : 0 < 1) hm
    rw [hform] at hv
    simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp, coeff_add, coeff_C_mul,
      coeff_X_add_C_pow, Nat.choose_one_right, Nat.add_sub_cancel] at hv
    apply (hu.pow l).mul_right_eq_zero.mp
    convert hv using 1
    ring
  have hpos := ht 1 isUnit_one h₁
  have hneg := ht (-1) isUnit_one.neg h₂
  have hu : IsUnit (2 : ZMod (3^2)) := by
    exact unit_of_red (p := 3) (by decide +kernel)
  rw [hl, ← ZMod.natCast_eq_zero_iff]
  apply (hu.mul (show IsUnit b from hunit)).mul_right_eq_zero.mp
  convert sub_eq_zero.mpr (hpos.trans hneg.symm) using 1
  ring

private lemma sum_three (A : Fibre 3 ι) :
    A.mult 0 + A.mult 1 + A.mult 2 = A.inside.card := by
  have h := A.sum_mult
  rw [show (univ : Finset (ZMod 3)) = {0, 1, 2} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_singleton, ← add_assoc] at h
  exact h

private lemma triadic_obstruction (A B : Fibre 3 ι) {z : ZMod (3^2)}
    (he : A.poly - B.poly = C z) (hsize : A.inside.card = B.inside.card)
    (ht : ∀ t, (A.mult t = 0 ∧ 3 ≤ B.mult t ∧ ¬ 9 ∣ B.mult t) ∨
      (B.mult t = 0 ∧ 3 ≤ A.mult t ∧ ¬ 9 ∣ A.mult t))
    (hs : A.mult 0 = A.inside.card ∨ A.mult 1 = A.inside.card ∨
      A.mult 2 = A.inside.card) : False := by
  have ha := A.sum_three
  have hb := B.sum_three
  have h0 := ht 0
  have h1 := ht 1
  have h2 := ht 2
  rcases hs with h | h | h
  · have hh := A.triadic_single B he 0 (by rw [map_zero, h]) (by omega)
      (by rw [show red 3 (0+1) = 1 by decide]; omega)
      (by rw [show red 3 (0+ -1) = 2 by decide]; omega)
    omega
  · have hh := A.triadic_single B he 1 (by rw [map_one, h]) (by omega)
      (by rw [show red 3 (1+1) = 2 by decide]; omega)
      (by rw [show red 3 (1+ -1) = 0 by decide]; omega)
    omega
  · have hh := A.triadic_single B he 2 (by rw [show red 3 2 = 2 by decide, h]) (by omega)
      (by rw [show red 3 (2+1) = 0 by decide]; omega)
      (by rw [show red 3 (2+ -1) = 1 by decide]; omega)
    omega

/-- If the three discrepancies agree modulo 9 they vanish exactly. -/
theorem equal_mult_three (A B : Fibre 3 ι) (hsize : A.inside.card = B.inside.card)
    {z : ZMod (3^2)} (he : A.poly - B.poly = C z)
    (hg : ∀ t : ZMod 3, (9 : ℤ) ∣ ((A.mult t : ℤ) - B.mult t) -
      ((A.mult 0 : ℤ) - B.mult 0)) (t : ZMod 3) : A.mult t = B.mult t := by
  by_cases hh : (9 : ℤ) ∣ (A.mult 0 : ℤ) - B.mult 0
  · apply A.equal_mult B hsize he (m := 2) (by decide)
    intro u
    exact (dvd_sub_left hh).mp (hg u)
  obtain heq | ⟨_, hdis⟩ := A.equal_or_disjoint B he
  · exact heq t
  have ha := A.sum_three
  have hb := B.sum_three
  have h3 : (3 : ℤ) ∣ (A.mult 0 : ℤ) - B.mult 0 := by
    have := hg 1
    have := hg 2
    omega
  have ht (u) : (A.mult u = 0 ∧ 3 ≤ B.mult u ∧ ¬ 9 ∣ B.mult u) ∨
      (B.mult u = 0 ∧ 3 ≤ A.mult u ∧ ¬ 9 ∣ A.mult u) := by
    have := hg u
    rcases hdis u with h | h
    · left; omega
    · right; omega
  have hs : (A.mult 0 = A.inside.card ∨ A.mult 1 = A.inside.card ∨
      A.mult 2 = A.inside.card) ∨ (B.mult 0 = B.inside.card ∨ B.mult 1 = B.inside.card ∨
        B.mult 2 = B.inside.card) := by
    have := hdis 0
    have := hdis 1
    have := hdis 2
    omega
  rcases hs with hs | hs
  · exact (A.triadic_obstruction B he hsize ht hs).elim
  · have he' : B.poly - A.poly = C (-z) := by rw [map_neg, ← he, neg_sub]
    exact (B.triadic_obstruction A he' hsize.symm (fun u => (ht u).symm) hs).elim

end Three

section Two

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private lemma dyadic_single (A B : Fibre 2 ι) {z : ZMod (2^2)} (he : A.poly - B.poly = C z)
    (c : ZMod (2^2)) (hc : A.mult (red 2 c) = A.inside.card)
    (hn : 4 ∣ A.inside.card) (hp : 4 ≤ A.inside.card)
    (h₁ : 4 ≤ B.mult (red 2 (c+1))) (h₀ : A.outside.natDegree = 0) :
    8 ∣ A.inside.card := by
  obtain ⟨l, hl⟩ : ∃ l, A.inside.card = l+1 := ⟨A.inside.card - 1, by omega⟩
  obtain ⟨Q, hQ, hdeg, hunit⟩ := A.single c hl hc
  have hform : A.poly.comp (X + C c) = C (Q.coeff 1) * X^(l+1) + C (Q.coeff 0) * X^l := by
    rw [hQ]
    conv => lhs; rw [eq_X_add_C_of_natDegree_le_one (by omega : Q.natDegree ≤ 1)]
    ring
  have hn' : (↑(l+1 : ℕ) : ZMod (2^2)) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, ← hl]
    exact hn
  have hzero : Q.coeff 0 = 0 := by
    have hv := A.vanish B (c := c) he 1 (by decide : 0 < 1) (by omega)
    rw [hform] at hv
    simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp, coeff_add, coeff_C_mul,
      coeff_X_add_C_pow, Nat.choose_one_right, one_pow, one_mul, hn', mul_zero, zero_add] at hv
    have hu : IsUnit (l : ZMod (2^2)) := by
      rw [Nat.cast_add, Nat.cast_one, ← eq_neg_iff_add_eq_zero] at hn'
      rw [hn']
      exact isUnit_one.neg
    exact hu.mul_left_eq_zero.mp hv
  have hv := A.vanish B he 1 (by decide : 0 < 2) h₁
  rw [hform, hzero, map_zero, zero_mul, add_zero, mul_comp, pow_comp, C_comp, X_comp,
    coeff_C_mul, coeff_X_add_C_pow, one_pow, one_mul, hunit.mul_right_eq_zero,
    ZMod.natCast_eq_zero_iff, ← hl] at hv
  have hc' : Nat.Coprime 8 (A.inside.card - 1) :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (by omega : ¬ 2 ∣ A.inside.card - 1)).pow_left 3
  apply hc'.dvd_of_dvd_mul_right
  have hmul := dvd_mul_of_dvd_left hn (A.inside.card - 1)
  rw [Nat.choose_two_right] at hv
  omega

lemma sum_two (A : Fibre 2 ι) : A.mult 0 + A.mult 1 = A.inside.card := by
  have h := A.sum_mult
  rw [show (univ : Finset (ZMod 2)) = {0, 1} by decide,
    sum_insert (by decide), sum_singleton] at h
  exact h

/-- In a binary split a discrepancy forces every entry on a given
side into a single residue class. -/
lemma dyadic_count (A B : Fibre 2 ι) (hsize : A.inside.card = B.inside.card)
    {z : ZMod (2^2)} (he : A.poly - B.poly = C z)
    (hn : A.mult 0 ≠ B.mult 0) :
    (A.mult 0 = A.inside.card ∧ B.mult 1 = A.inside.card ∧ B.mult 0 = 0) ∨
    (A.mult 1 = A.inside.card ∧ B.mult 0 = A.inside.card ∧ A.mult 0 = 0) := by
  obtain heq | ⟨_, hdis⟩ := A.equal_or_disjoint B he
  · exact (hn (heq 0)).elim
  have := A.sum_two
  have := B.sum_two
  have := hdis 0
  have := hdis 1
  omega

/-- An even outside contribution rules out a discrepancy divisible by 4. -/
theorem equal_mult_two (A B : Fibre 2 ι) (hsize : A.inside.card = B.inside.card)
    {z : ZMod (2^2)} (he : A.poly - B.poly = C z)
    (hg : (4 : ℤ) ∣ (A.mult 0 : ℤ) - B.mult 0)
    (hout : ¬ (8 : ℤ) ∣ (A.mult 0 : ℤ) - B.mult 0 → A.outside.natDegree = 0) :
    A.mult 0 = B.mult 0 := by
  have ha := A.sum_two
  have hb := B.sum_two
  by_cases hh : (8 : ℤ) ∣ (A.mult 0 : ℤ) - B.mult 0
  · apply A.equal_mult B hsize he (m := 3) (by decide)
    intro t
    change (8 : ℤ) ∣ _
    fin_cases t
    · exact hh
    · change (8 : ℤ) ∣ (A.mult 1 : ℤ) - B.mult 1
      omega
  by_contra hn
  rcases A.dyadic_count B hsize he hn with ⟨h, h', h''⟩ | ⟨h, h', h''⟩
  · have := A.dyadic_single B he 0 (by rw [map_zero, h]) (by omega) (by omega)
      (by rw [show red 2 (0+1) = 1 by decide]; omega) (hout hh)
    omega
  · have := A.dyadic_single B he 1 (by rw [map_one, h]) (by omega) (by omega)
      (by rw [show red 2 (1+1) = 0 by decide]; omega) (hout hh)
    omega

end Two

end TruthMines.Results.ProuhetTarryEscottDivisibility.ThickRoots.Fibre
