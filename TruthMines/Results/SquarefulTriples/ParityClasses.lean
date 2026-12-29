module

public import TruthMines.Results.SquarefulTriples.Statement
public import TruthMines.Results.SquarefulTriples.MultipleEstimate

/-!
# The two parity classes in the factorization of a difference of squares

For odd entries require squarefulness. For even entries require that
twice the entry is squareful. The latter condition already forces even
parity and is equivalent to squarefulness of the odd part for even entries.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

variable {d n : ℕ} {t r : ℝ}

def side (e : Bool) (d n : ℕ) :=
  if e then multiple (2*d) (2*n) else omitPrime 2 d n

lemma even_iff : side true d n ↔ d ∣ n ∧ Squareful (2*n) := by
  exact and_congr_left' ⟨Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2),mul_dvd_mul_left 2⟩

lemma odd_iff : side false d n ↔ (d ∣ n ∧ Squareful n) ∧ ¬2 ∣ n := Iff.rfl

lemma side_even (h : side true d n) : 2 ∣ n := by
  have he := (even_iff.mp h).2 2 Nat.prime_two (dvd_mul_right _ _)
  rw [sq] at he
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) he

lemma side_divisor (e : Bool) : side e d n ↔ d ∣ n ∧ side e 1 n := by
  cases e
  · rw [odd_iff,odd_iff]; simp [and_assoc]
  · rw [even_iff,even_iff]; simp

lemma even_total (d : ℕ) (t : ℝ) :
    total (side true d) t = total (multiple (2*d)) (2*t) := by
  have he (m : ℕ) : multiple (2*d) m ↔ dilate 2 (side true d) m := by
    constructor
    · intro h
      obtain ⟨k,rfl⟩ : 2 ∣ m := (dvd_mul_right _ _).trans h.1
      exact ⟨k,rfl,h⟩
    rintro ⟨k,rfl,hk⟩
    exact hk
  rw [total_congr _ he,total_dilate _ (by decide : 0 < 2),Nat.cast_ofNat,
    mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]

lemma odd_total (hc : Nat.Coprime 2 d) (t : ℝ) :
    total (side false d) t = total (multiple d) t - total (multiple (2*d)) t := by
  rw [omit_split hc,add_sub_cancel_left]
  rfl

lemma parity_pos (e : Bool) (hr : 0 < r) : 0 < parity e r := by
  unfold parity
  split
  · exact mul_pos (by positivity) (localMass_pos (by decide) _)
  exact sub_pos.mpr (localMass_lt Nat.prime_two hr)

lemma two_scale (hr : r ≤ 1) : (2:ℝ)^r ≤ 2 := by
  simpa using rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hr

lemma parity_le (e : Bool) (hr : 0 < r) (hu : r ≤ 1) : parity e r ≤ 2 := by
  have he := localMass_lt Nat.prime_two hr
  have hh := localMass_pos (by decide : 0 < 2) r
  unfold parity
  split
  · exact (mul_le_of_le_one_right (by positivity) he.le).trans (two_scale hu)
  linarith

lemma main_two : mainWeight 2 ≤ 2 := by
  unfold mainWeight
  linarith [decay_lt_one Nat.prime_two (show (0:ℝ) < 2/3 by norm_num)]

lemma error_two : errorWeight 2 ≤ 10 := by
  unfold errorWeight
  linarith [decay_lt_one Nat.prime_two (show (0:ℝ) < 2/5 by norm_num)]

end SquarefulTriples.Hyperbola
