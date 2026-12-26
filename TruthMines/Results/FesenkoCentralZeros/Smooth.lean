module

public import TruthMines.Results.FesenkoCentralZeros.Directions

/-!
# Smooth radicands with the two specified divisors
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.FesenkoCentralZeros

open Filter Finset
open scoped Classical Topology

variable {A B C a b : ℤ} {X p q : ℕ} {r : ℕ → ℤ}

theorem scale_leaves_room (hx : 2*scale A B C < X) : 2 ≤ X := by
  unfold scale at hx
  omega

theorem binary_bound (ha : a.natAbs ≤ 2*X) (hb : b.natAbs ≤ 2*X) :
    (binary A B C a b).natAbs ≤ scale A B C * X^3 := by
  unfold binary
  refine (Int.natAbs_add_le _ _).trans ?_
  refine le_trans (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) ?_
  refine le_trans (Nat.add_le_add_right
    (Nat.add_le_add_right (Int.natAbs_add_le _ _) _) _) ?_
  simp only [Int.natAbs_mul, Int.natAbs_pow]
  calc
    _ ≤ (2*X)^3 + A.natAbs*(2*X)^2*(2*X) + B.natAbs*(2*X)*(2*X)^2 + C.natAbs*(2*X)^3 := by
      gcongr
    _ = _ := by unfold scale; ring

theorem Lift.small (h : Lift A B C X r p q a b) (hx : 2*scale A B C < X) :
    (binary A B C a b).natAbs < X^4 ∧ (radicand A B C a b).natAbs < X^5 := by
  have hX := scale_leaves_room hx
  have hf := binary_bound (A := A) (B := B) (C := C) h.smallA h.smallB
  constructor
  · exact hf.trans_lt ((Nat.mul_lt_mul_of_pos_right (show scale A B C < X by omega)
      (show 0 < X^3 by positivity)).trans_eq (by ring))
  · rw [radicand, Int.natAbs_mul]
    refine (Nat.mul_le_mul h.smallB hf).trans_lt ?_
    rw [show 2*X*(scale A B C * X^3) = (2*scale A B C)*X^4 by ring,
      show X^5 = X * X^4 by ring]
    exact Nat.mul_lt_mul_of_pos_right hx (by positivity)

theorem reducesTo.cast (h : reducesTo r p a b) : (a : ZMod p) = (r p : ZMod p)*b := by
  rw [reducesTo, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
    Int.cast_sub, Int.cast_mul, sub_eq_zero] at h
  exact h

theorem goodRoot.dvd (hp : goodRoot A B C X r p) (ha : reducesTo r p a b) :
    (p : ℤ) ∣ binary A B C a b := by
  have h := hp.2.2.2.1
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
  unfold binary at h ⊢
  push_cast at h ⊢
  rw [ha.cast]
  linear_combination (b : ZMod p)^3 * h

theorem Lift.smooth {K : Type*} [Field K] [NumberField K]
    (h : Lift A B C X r p q a b) (hx : 2 ≤ X)
    (hp : goodRoot A B C X r p) (hq : goodRoot A B C X r q) (hne : p ≠ q)
    (hk : ∀ t : ℤ, t.natAbs ≤ scale A B C * X → IsSquare (t : K)) :
    IsSquare (radicand A B C a b : K) := by
  have hf := binary_bound (A := A) (B := B) (C := C) h.smallA h.smallB
  have hd : (↑(p*q) : ℤ) ∣ binary A B C a b := Int.natCast_dvd.mpr
    (((Nat.coprime_primes hp.1 hq.1).mpr hne).mul_dvd_of_dvd_of_dvd
      (Int.natCast_dvd.mp (hp.dvd h.redP)) (Int.natCast_dvd.mp (hq.dvd h.redQ)))
  obtain ⟨k, he⟩ := hd
  have hsmall : k.natAbs ≤ scale A B C * X := by
    rw [he, Int.natAbs_mul, Int.natAbs_natCast] at hf
    apply Nat.le_of_mul_le_mul_left (c := X*X) _ (by positivity)
    calc
      _ ≤ p*q*k.natAbs := Nat.mul_le_mul_right _ (Nat.mul_le_mul hp.2.1.le hq.2.1.le)
      _ ≤ _ := hf.trans_eq (by ring)
  have hsc : 2*X ≤ scale A B C * X := Nat.mul_le_mul_right _ (by unfold scale; omega)
  have hsq (l : ℕ) (hl : l ≤ 2*X) : IsSquare (l : K) := by
    simpa using hk l (by rw [Int.natAbs_natCast]; exact hl.trans hsc)
  rw [radicand, he]
  push_cast
  exact (hk _ (h.smallB.trans hsc)).mul
    (((hsq p hp.2.2.1).mul (hsq q hq.2.2.1)).mul (hk k hsmall))

theorem exact_divisor (hp : goodRoot A B C X r p) (ha : reducesTo r p a b)
    (hu : ¬(p : ℤ) ∣ b) (hs : ¬(p : ℤ)^2 ∣ binary A B C a b) :
    (p : ℤ) ∣ radicand A B C a b ∧ ¬(p : ℤ)^2 ∣ radicand A B C a b := by
  obtain ⟨k, hk⟩ := hp.dvd ha
  rw [radicand, hk, mul_left_comm b]
  refine ⟨dvd_mul_right _ _, fun hd ↦ hs ?_⟩
  rw [hk]
  rw [sq] at hd ⊢
  exact mul_dvd_mul_left _ (((int_prime hp.1).dvd_or_dvd
    (Int.dvd_of_mul_dvd_mul_left (int_prime hp.1).ne_zero hd)).resolve_left hu)

end TruthMines.Results.FesenkoCentralZeros
