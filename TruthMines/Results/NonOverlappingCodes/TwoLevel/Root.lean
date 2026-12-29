/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TruthMines.Results.NonOverlappingCodes.TwoLevel.Localization

/-!
# Scaling and the location of the root

If a profile beats every alphabet split, its left root in alphabet units
lies strictly between the integers on either side of the continuous split
optimum. The two comparisons here use just Bernoulli's inequality.
-/

@[expose] public section

namespace TruthMines.NonOverlappingCodes.TwoLevel

open Finset
noncomputable section

variable {n q : ℕ}

def leftAt (F : FeasibleProfile q n) (z : ℝ) (i : ℕ) : ℝ := F.l i * z^i

def rightAt (F : FeasibleProfile q n) (z : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then -1 else if i = n then F.size * z^i else F.r i * z^i

lemma rightAt_middle (F : FeasibleProfile q n) (z : ℝ) {i : ℕ} (hi : 1 ≤ i) (hin : i < n) :
    rightAt F z i = F.r i * z^i := by
  simp [rightAt, show i ≠ 0 by omega, hin.ne]

lemma rightAt_last (F : FeasibleProfile q n) (z : ℝ) (hn : 1 ≤ n) :
    rightAt F z n = F.size * z^n := by
  simp [rightAt, show n ≠ 0 by omega]

lemma scaled_of_mass (F : FeasibleProfile q n) {z : ℝ} (hz : 0 < z) (hn : 4 ≤ n)
    (ht : ∑ i ∈ Icc 1 (n-1), leftAt F z i = 1) : Scaled n (leftAt F z) (rightAt F z) := by
  refine ⟨hn, fun i => ?_, ?_, by simp [rightAt], ht, ?_⟩
  · unfold leftAt
    positivity
  · intro i hi _
    unfold rightAt
    rw [ite_eq_right (by omega : i ≠ 0)]
    split <;> positivity
  intro m hm hmn
  have hw : rightAt F z m + (if m < n then leftAt F z m else 0) =
      (∑ i ∈ Icc 1 (m-1), F.l i * F.r (m-i) : ℕ) * z^m := by
    by_cases hlt : m < n
    · rw [← F.level_step m hm (by omega), rightAt_middle F z (by omega) hlt,
        ite_eq_left hlt]
      unfold leftAt
      push_cast
      ring
    · obtain rfl : m = n := by omega
      rw [ite_eq_right (by omega), add_zero, rightAt_last F z (by omega)]
      rfl
  rw [hw]
  push_cast
  rw [sum_mul]
  refine sum_congr rfl fun i hi => ?_
  have := mem_Icc.mp hi
  rw [rightAt_middle F z (by omega) (by omega)]
  unfold leftAt
  have he : z^m = z^i*z^(m-i) := by rw [← pow_add]; congr 1; omega
  rw [he]
  ring

private lemma scale_term {x t q' : ℝ} (ht : 0 < t) (i m : ℕ) (him : i ≤ m) :
    t^m * (x * (1/(q'*t))^i) = x / q'^i * t^(m-i) := by
  rw [one_div, inv_pow, mul_pow, mul_inv, ← div_eq_mul_inv]
  rw [show t^m = t^(m-i)*t^i by rw [← pow_add, Nat.sub_add_cancel him]]
  field_simp

/-- Chee's root identity in unnormalized alphabet units, with the
entire tail retained. -/
theorem root_data (F : FeasibleProfile q n) (hq : 2 ≤ q) (hn : 4 ≤ n) (hs : 0 < F.size) :
    ∃ z : ℝ, 0 < z ∧ Scaled n (leftAt F z) (rightAt F z) ∧
      rightAt F z n + tailMass n (leftAt F z) (rightAt F z) = q*z-1 := by
  obtain ⟨t, hlt, _, ht⟩ := exists_chee_root hq (by omega) F hs
  have hq' : 0 < (q:ℝ) := by positivity
  have ht' : 0 < t := lt_of_lt_of_le (by unfold lBar; have := F.l1_pos; positivity) hlt
  let z := 1/((q:ℝ)*t)
  have hz : 0 < z := by unfold z; positivity
  have hmass : ∑ i ∈ Icc 1 (n-1), leftAt F z i = 1 := by
    apply mul_left_cancel₀ (pow_pos ht' (n-1)).ne'
    rw [mul_one, mul_sum]
    conv_rhs => rw [← ht]
    refine sum_congr rfl fun i hi => ?_
    exact scale_term ht' i (n-1) (mem_Icc.mp hi).2
  refine ⟨z, hz, scaled_of_mass F hz hn hmass, ?_⟩
  have htail : t^(2*n-2) * tailMass n (leftAt F z) (rightAt F z) = polyTail F t := by
    unfold tailMass polyTail
    rw [mul_sum]
    refine sum_congr rfl fun p hp => ?_
    simp only [tailIndexSet, mem_filter, mem_product, mem_Icc] at hp
    rw [rightAt_middle F z (by omega) (by omega)]
    unfold leftAt
    rw [mul_mul_mul_comm (F.l p.1 : ℝ), ← pow_add]
    rw [scale_term ht' _ _ (by omega)]
    unfold lBar rBar
    rw [div_mul_div_comm, pow_add]
  have hid := polyL_sub_mul_polyR_sub hq (by omega) F t
  rw [ht, sub_self, zero_mul] at hid
  have hobj : t^(2*n-2) * rightAt F z n = t^(n-2) * MBar F := by
    rw [rightAt_last F z (by omega), scale_term ht' _ _ (by omega),
      show 2*n-2-n = n-2 by omega, mul_comm]
    rfl
  have he : t^(2*n-2) * (q*z-1) = t^(n-2) * (t^(n-1)*(1-t)) := by
    rw [show t^(2*n-2) = t^(n-2)*t^(n-1)*t by
      rw [← pow_add, ← pow_succ]; congr 1; omega]
    unfold z
    field_simp
  apply mul_left_cancel₀ (pow_pos ht' (2*n-2)).ne'
  rw [mul_add, hobj, htail, he]
  linarith


/-- Left alphabet size for the only trial split needed in addition
to Blackburn's construction. -/
def pivot (n q : ℕ) : ℕ := (n-1)*q/n

lemma pivot_bounds (hn : 2 ≤ n) (hq : n+2 ≤ q) :
    n ≤ pivot n q ∧ pivot n q + 2 ≤ q := by
  have hn' : 0 < n := by omega
  constructor
  · rw [pivot, Nat.le_div_iff_mul_le hn']
    have h := Nat.mul_le_mul_left (n-1) hq
    have hh : n*n ≤ (n-1)*(n+2) := by
      obtain ⟨k, rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
      simp only [show k+2-1 = k+1 by omega]
      nlinarith
    exact hh.trans h
  · have hs : pivot n q*n ≤ (n-1)*q := Nat.div_mul_le_self _ _
    have h1 : (n-1)*q + q = n*q := by
      rw [← Nat.succ_mul, show (n-1).succ = n by omega]
    by_contra h
    have := Nat.mul_le_mul_right n (show q ≤ pivot n q + 1 by omega)
    nlinarith

private lemma split_sign {M s : ℕ} {z : ℝ} (hz : 0 < z) (hn : 2 ≤ n) (hval : s^(n-1)*(q-s) ≤ M) (hsq : s < q)
    (hbetter : (M : ℝ) * z^n < q*z-1) :
    (s*z-1) * (((n:ℝ)-1) * (q-s:ℝ) * z - 1) < 0 := by
  have h0 : ((s:ℝ)*z)^(n-1) * (((q:ℝ)-s)*z) < q*z-1 := by
    refine lt_of_le_of_lt ?_ hbetter
    have ht : (s:ℝ)^(n-1) * (q-s:ℝ) ≤ M := by
      have hh := (Nat.cast_le (α := ℝ)).mpr hval
      rwa [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hsq.le] at hh
    calc
      _ = (s:ℝ)^(n-1) * (q-s:ℝ) * z^n := by
        rw [mul_pow, show z^n = z^(n-1)*z by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ht (by positivity)
  have he := one_add_mul_le_pow (show (-2:ℝ) ≤ s*z-1 by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) s) hz.le]) (n-1)
  rw [show (1:ℝ)+(s*z-1) = s*z by ring, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at he
  have hsq' : (s:ℝ) < q := by exact_mod_cast hsq
  linarith only [mul_le_mul_of_nonneg_right he (mul_nonneg (sub_nonneg.mpr hsq'.le) hz.le), h0]

private lemma bracket_of_split {M : ℕ} {z : ℝ} (hz : 0 < z) (hn : 2 ≤ n) (hq : n+2 ≤ q)
    (hleft : pivot n q^(n-1)*(q-pivot n q) ≤ M)
    (hright : (pivot n q+1)^(n-1)*(q-(pivot n q+1)) ≤ M)
    (hbetter : (M : ℝ) * z^n < q*z-1) :
    pivot n q * z < 1 ∧ 1 < ((pivot n q:ℝ)+1) * z ∧ ((n:ℝ)-1)*q < ((pivot n q:ℝ)+1)*n := by
  obtain ⟨hlo, hhi⟩ := pivot_bounds hn hq
  have h1 : (pivot n q:ℝ)*n ≤ ((n:ℝ)-1)*q := by
    have hh : pivot n q*n ≤ (n-1)*q := Nat.div_mul_le_self _ _
    have hcast := (Nat.cast_le (α := ℝ)).mpr hh
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hcast
    exact hcast
  have h2 : ((n:ℝ)-1)*q < ((pivot n q:ℝ)+1)*n := by
    have hh : (n-1)*q < (pivot n q+1)*n :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < n)).mp (Nat.lt_succ_self _)
    have hcast := (Nat.cast_lt (α := ℝ)).mpr hh
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_one] at hcast
    exact hcast
  refine ⟨?_, ?_, h2⟩
  · have h := split_sign (s := pivot n q) hz hn hleft (by omega) hbetter
    by_contra! hh
    have hp : 0 ≤ ((n:ℝ)-1) * ((q:ℝ)-pivot n q) * z - 1 := by
      linarith only [hh, mul_le_mul_of_nonneg_right h1 hz.le]
    exact h.not_ge (mul_nonneg (sub_nonneg.mpr hh) hp)
  · have h := split_sign (s := pivot n q+1) hz hn hright (by omega) hbetter
    rw [Nat.cast_add, Nat.cast_one] at h
    by_contra! hh
    have hp : ((n:ℝ)-1) * ((q:ℝ)-((pivot n q:ℝ)+1)) * z - 1 ≤ 0 := by
      linarith only [hh, mul_le_mul_of_nonneg_right h2.le hz.le]
    exact h.not_ge (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hh) hp)

lemma pivot_bracket {z : ℝ} (hz : 0 < z) (hn : 2 ≤ n) (hq : n+2 ≤ q)
    (hbetter : (blackburnBound n q : ℝ) * z^n < q*z-1) :
    pivot n q * z < 1 ∧ 1 < ((pivot n q:ℝ)+1) * z ∧ ((n:ℝ)-1)*q < ((pivot n q:ℝ)+1)*n := by
  obtain ⟨hlo,hhi⟩ := pivot_bounds hn hq
  exact bracket_of_split hz hn hq (le_blackburnBound _ _ _ (by omega) (by omega))
    (le_blackburnBound _ _ _ (by omega) (by omega)) hbetter

/-- Only the two integers on either side of the continuous optimum
are needed for the split comparison. -/
def adjacent (n q : ℕ) : ℕ :=
  max (pivot n q^(n-1)*(q-pivot n q)) ((pivot n q+1)^(n-1)*(q-(pivot n q+1)))

lemma split_eq (hn : 2 ≤ n) (hq : n+2 ≤ q) :
    blackburnBound n q = adjacent n q := by
  obtain ⟨hlo,hhi⟩ := pivot_bounds hn hq
  refine le_antisymm (blackburnBound_le_iff.mpr ?_)
    (max_le (le_blackburnBound _ _ _ (by omega) (by omega))
      (le_blackburnBound _ _ _ (by omega) (by omega)))
  intro s hs hsq
  by_contra! h
  let z : ℝ := 1/s
  have hz : 0 < z := by unfold z; positivity
  have hbetter : (adjacent n q : ℝ)*z^n < q*z-1 := by
    have hh := (Nat.cast_lt (α := ℝ)).mpr h
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hsq.le] at hh
    refine lt_of_lt_of_eq (mul_lt_mul_of_pos_right hh (pow_pos hz n)) ?_
    have he : (s:ℝ)*z = 1 := by unfold z; field_simp
    calc
      _ = ((s:ℝ)*z)^(n-1)*((q:ℝ)-s)*z := by
        rw [mul_pow, show z^n = z^(n-1)*z by rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
        ring
      _ = _ := by rw [he, one_pow]; linarith
  obtain ⟨hl,hr,_⟩ := bracket_of_split hz hn hq (le_max_left _ _) (le_max_right _ _) hbetter
  have he : (s:ℝ)*z = 1 := by unfold z; field_simp
  rcases le_or_gt s (pivot n q) with hle | hgt
  · have hs' : (s:ℝ) ≤ pivot n q := by exact_mod_cast hle
    nlinarith
  · have hs' : (pivot n q:ℝ)+1 ≤ s := by exact_mod_cast hgt
    nlinarith

theorem pivot_scale {z : ℝ} (hz : 0 < z) (hn : 11 ≤ n) (hq : n+2 ≤ q)
    (hbetter : (blackburnBound n q : ℝ) * z^n < q*z-1) :
    Scale n (1-pivot n q*z) (q*z-1) z := by
  obtain ⟨hlo, hhi⟩ := pivot_bounds (by omega) hq
  obtain ⟨h1,h2,h3⟩ := pivot_bracket hz (by omega : 2 ≤ n) hq hbetter
  have h4 : (n:ℝ) ≤ pivot n q := by exact_mod_cast hlo
  have h5 : (pivot n q : ℝ) + 2 ≤ q := by exact_mod_cast hhi
  have hn' : (11:ℝ) ≤ n := by exact_mod_cast hn
  have hnz : (n:ℝ)*z ≤ 1 := by nlinarith
  have hd : z ≤ q*z-1 := by nlinarith
  refine ⟨hn, hz, sub_nonneg.mpr h1.le, by linarith, hd, ?_, hnz, ?_, ?_⟩
  · have hh : ((n:ℝ)-1)*(q*z-1) ≤ 2 := by
      linarith only [mul_le_mul_of_nonneg_right h3.le hz.le, mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg (α := ℝ) n), hnz]
    nlinarith
  · have hh : 1 - pivot n q*z ≤ z := by linarith
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_right h4 hz.le]
  · by_cases hx : ((n:ℝ)+1)*z ≤ 1
    · nlinarith
    · have hq' : (n:ℝ)+2 ≤ q := by exact_mod_cast hq
      have hz1 : z ≤ 1 := by nlinarith
      linarith [mul_nonneg (sub_nonneg.mpr (le_of_not_ge hx)) (sub_nonneg.mpr hz1),
        mul_le_mul_of_nonneg_right hq' hz.le]

end

end TruthMines.NonOverlappingCodes.TwoLevel
