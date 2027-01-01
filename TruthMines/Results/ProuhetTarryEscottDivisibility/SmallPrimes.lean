module

public import TruthMines.Results.ProuhetTarryEscottDivisibility.PadicTransfer
public import TruthMines.Results.ProuhetTarryEscottDivisibility.SmallFibres
public import TruthMines.Results.ProuhetTarryEscottDivisibility.SmallDifferences

/-!
# Improved residue thresholds for 2 and 3

The last step needs fewer full periods at the two small primes.
At 3, degree 3^(s+1) suffices for modulus 3^(s+1).
At 2, degree 5·2^s suffices for modulus 2^(s+2).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ProuhetTarryEscottDivisibility.Padic

open Finset Polynomial ThickRoots Core.Algebra.IdealPte Core.Algebra.MixedDifferences fwdDiff

variable {p s k j N : ℕ} [Fact p.Prime]

private noncomputable def discrepancy (x y : Fin (k+1) → ℤ_[p]) (s : ℕ) (r : ℤ_[p]) : ℤ :=
  (residueCount x p s r : ℤ) - residueCount y p s r

private lemma discrepancy_repr (x y : Fin (k+1) → ℤ_[p]) (r : ℤ_[p]) (u : ℤ)
    (hu : (p : ℤ_[p])^s ∣ r - (u : ℤ_[p])) (hs : s ≤ N) :
    discrepancy x y s r = gap (reprAt N ∘ x) (reprAt N ∘ y) (hit (p^s) u) := by
  rw [discrepancy, count_repr x r u hu hs, count_repr y r u hu hs, gap_hit]

private lemma shift_repr (r : ℤ_[p]) (hs : s ≤ N) (j : ℕ) :
    (p : ℤ_[p])^s ∣ (r + (p : ℤ_[p])^j) - ((reprAt N r + ↑(p^j : ℕ) : ℤ) : ℤ_[p]) := by
  rw [Int.cast_add, Int.cast_natCast, Nat.cast_pow, add_sub_add_right_eq_sub]
  exact (pow_dvd_pow _ hs).trans (repr_spec N r)

section Three

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

variable {x y : Fin (k+1) → ℤ_[3]} {c : ℤ_[3]}

private lemma triple_gap (he : monicTuplePoly x - monicTuplePoly y = C c)
    (hb : ∀ r, residueCount x 3 s r = residueCount y 3 s r)
    (ht : 3^(s+1) ≤ k) (r : ℤ_[3]) :
    (9 : ℤ) ∣ discrepancy x y (s+1) r - discrepancy x y (s+1) (r + 3^s) := by
  let N := 2 + (denominator (3^s) (3 * 3^s)).factorization 3 + s + 1
  have hs : s+1 ≤ N := by unfold N; omega
  have hr := (pow_dvd_pow (3 : ℤ_[3]) hs).trans (repr_spec N r)
  have hg := dvd_repr_gap (N := N) (T := 2) he hb (by omega)
    (show 3 * 3^s ≤ k by rwa [← pow_succ']) (by unfold N; omega) _
    (triple_difference (hit_periodic _ (reprAt N r + ↑(3^s : ℕ))))
  rw [gap_step_hit, add_sub_cancel_right] at hg
  have hu := shift_repr r hs s
  simp only [Nat.cast_ofNat] at hu
  rw [discrepancy_repr x y r _ hr hs, discrepancy_repr x y _ _ hu hs]
  exact hg

/-- All residue counts modulo 3^t agree once k ≥ 3^t. -/
theorem balanced_three (he : monicTuplePoly x - monicTuplePoly y = C c)
    (ht : 3^(s+1) ≤ k) :
    ∀ r, residueCount x 3 (s+1) r = residueCount y 3 (s+1) r := by
  have hb : ∀ j ≤ s, ∀ r, residueCount x 3 j r = residueCount y 3 j r := by
    rintro (_ | j) hj
    · simp [residueCount]
    refine balanced_totient (s := j) (m := 2) he (by decide) ?_
    have h := Nat.pow_le_pow_right (by decide : 0 < 3) (by omega : j+1+1 ≤ s+1)
    rw [pow_succ, pow_succ] at h
    omega
  intro r
  obtain ⟨A, B, z, hz, hsize, _, ha, hy, _⟩ :=
    normalized_pair (PadicInt.toZModPow 2) reduction he hb r
  have hg := triple_gap he (hb s le_rfl) ht
  have hg' (t : ZMod 3) : (9 : ℤ) ∣ ((A.mult t : ℤ) - B.mult t) -
      ((A.mult 0 : ℤ) - B.mult 0) := by
    rw [ha, hy, ha, hy]
    have h₀ := hg r
    have h₁ := hg (r + 3^s)
    unfold discrepancy at h₀ h₁
    rcases (show ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 by decide) t with rfl | rfl | rfl
    · simp
    · simp only [show (1 : ZMod 3).val = 1 by decide, ZMod.val_zero, Nat.cast_zero,
        Nat.cast_one, mul_zero, mul_one, add_zero, Nat.cast_ofNat]
      exact dvd_sub_comm.mp h₀
    · simp only [show (2 : ZMod 3).val = 2 by decide, ZMod.val_zero, Nat.cast_zero,
        mul_zero, add_zero, Nat.cast_ofNat, mul_two, ← add_assoc]
      exact dvd_sub_comm.mp (by simpa only [sub_add_sub_cancel] using dvd_add h₀ h₁)
  simpa [ha, hy] using A.equal_mult_three B hsize hz hg' 0

/-- At every positive level t, the factor 3^t on top of k! starts
no later than degree 3^t. -/
theorem three_factorial (he : monicTuplePoly x - monicTuplePoly y = C c)
    (ht : 3^(s+1) ≤ k) : (3 : ℤ_[3])^(s+1) * k.factorial ∣ c := by
  simpa using factorial_mul_dvd he (balanced_three he ht)

end Three

section Two

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {x y : Fin (k+1) → ℤ_[2]} {c : ℤ_[2]}

private lemma pair_gap (he : monicTuplePoly x - monicTuplePoly y = C c)
    (hb : ∀ r, residueCount x 2 (s+1) r = residueCount y 2 (s+1) r)
    (ht : 5 * 2^s ≤ k) (r : ℤ_[2]) :
    (4 : ℤ) ∣ discrepancy x y (s+2) r ∧
    (8 : ℤ) ∣ discrepancy x y (s+2) r + discrepancy x y (s+2) (r + 2^s) := by
  let d (l : ℕ) := (denominator (2^(s+1)) l).factorization 2
  let N := 3 + d (5 * 2^s) + d (2 * (2^(s+1) * (2-1))) + s + 2
  have hs : s+2 ≤ N := by unfold N; omega
  have hr := (pow_dvd_pow (2 : ℤ_[2]) hs).trans (repr_spec N r)
  have hu := shift_repr r hs s
  simp only [Nat.cast_ofNat] at hu
  rw [discrepancy_repr x y r _ hr hs, discrepancy_repr x y _ _ hu hs,
    ← gap_pairTest_hit]
  constructor
  · have hj : 2 * (2^(s+1) * (2-1)) ≤ k := by rw [pow_succ]; omega
    exact dvd_repr_gap (T := 2) he hb (by omega) hj (by unfold N d; omega) _
      (prime_power_difference Nat.prime_two (s+1) 2 _ (hit_periodic _ _))
  · exact dvd_repr_gap (T := 3) he hb (by omega) ht (by unfold N d; omega) _
      (pair_difference (hit_periodic _ _))

/-- The extra half-period forces a second discrepancy in the other child
of the parent class. That child then has even size, so the outside
product in the original fibre is constant modulo 4. -/
theorem balanced_two (he : monicTuplePoly x - monicTuplePoly y = C c)
    (ht : 5 * 2^s ≤ k) :
    ∀ r, residueCount x 2 (s+2) r = residueCount y 2 (s+2) r := by
  have hb : ∀ j ≤ s+1, ∀ r, residueCount x 2 j r = residueCount y 2 j r := by
    rintro (_ | j) hj
    · simp [residueCount]
    refine balanced_totient (s := j) (m := 3) he (by decide) ?_
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j ≤ s)
    omega
  intro r
  have hg := pair_gap he (hb (s+1) le_rfl) ht
  obtain ⟨A, B, z, hz, hsize, _, ha, hy, hout⟩ :=
    normalized_pair (PadicInt.toZModPow 2) reduction he hb r
  have hgap : (A.mult 0 : ℤ) - B.mult 0 = discrepancy x y (s+2) r := by
    simp [ha, hy, discrepancy]
  suffices A.mult 0 = B.mult 0 by simpa [ha, hy] using this
  apply A.equal_mult_two B hsize hz (by rw [hgap]; exact (hg r).1)
  intro h8
  rw [hgap] at h8
  apply hout rfl
  intro j hj
  obtain rfl : j = s := by omega
  let t := r + 2^j
  have hn : discrepancy x y (j+2) t ≠ 0 := by
    intro heq
    have hh := (hg r).2
    rw [show discrepancy x y (j+2) (r + 2^j) = 0 from heq, add_zero] at hh
    exact h8 hh
  obtain ⟨D, E, w, hw, hcard, hc, hd, he', _⟩ :=
    normalized_pair (PadicInt.toZModPow 2) reduction he hb t
  have hh : (D.mult 0 : ℤ) - E.mult 0 = discrepancy x y (j+2) t := by
    simp [hd, he', discrepancy]
  have h4 := (hg t).1
  change 2 ∣ residueCount x 2 (j+1) t
  rw [← hc]
  rcases D.dyadic_count E hcard hw (by omega) with h | h <;> omega

end Two

end TruthMines.Results.ProuhetTarryEscottDivisibility.Padic
