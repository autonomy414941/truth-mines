module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# The prime-degree design obstruction

A row of a symmetric design of size k in degree p has squared norm k.
A rational orthogonal transformation to the two levels b+t and b
forces t² to be integral by comparison with a second row.
-/

@[expose] public section

namespace TruthMines.Results.UnitLengths

theorem design_singleton {p k l : ℕ} [hp : Fact p.Prime] (hk : 0 < k)
    (hsmall : 2 * k ≤ p) {t b : ℚ} (hs : t + p*b = k)
    (hn : t^2 + 2*t*b + p*b^2 = k) (ho : 2*t*b + p*b^2 = l) : k = 1 := by
  have he : t^2 + (l : ℚ) = k := by linarith
  have hl : l ≤ k := by exact_mod_cast (show (l : ℚ) ≤ k by nlinarith [sq_nonneg t])
  have ht : ((k-l : ℕ) : ℚ) = t*t := by rw [Nat.cast_sub hl]; nlinarith
  obtain ⟨r,hr⟩ := Rat.isSquare_natCast_iff.mp (show IsSquare ((k-l : ℕ) : ℚ) from ⟨t,ht⟩)
  have hle : r*r ≤ k := hr ▸ Nat.sub_le k l
  have hrk : r ≤ k := by nlinarith
  have htr : t^2 = (r : ℚ)^2 := by rw [sq, ← ht, hr, Nat.cast_mul,sq]
  have hq : (p : ℚ)*k + r^2 = k^2 + p*r^2 := by
    rw [← htr]
    linear_combination -(p : ℚ)*hn + (t + p*b + k)*hs
  have hz : p*k + r^2 = k^2 + p*r^2 := by exact_mod_cast hq
  have hm := congrArg (Nat.cast : ℕ → ZMod p) hz
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,ZMod.natCast_self,zero_mul,zero_add,
    add_zero] at hm
  have hr' : r = k := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hm with h | h
    · have h0 : p ∣ k - r := (ZMod.natCast_eq_zero_iff _ _).mp (by
        rw [Nat.cast_sub hrk,h,sub_self])
      have := Nat.eq_zero_of_dvd_of_lt h0 (by omega)
      omega
    · have h0 : p ∣ r + k := (ZMod.natCast_eq_zero_iff _ _).mp (by
        rw [Nat.cast_add,h,neg_add_cancel])
      have := Nat.le_of_dvd (by omega) h0
      omega
  rw [hr'] at hle
  nlinarith

end TruthMines.Results.UnitLengths
