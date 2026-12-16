import TruthMines.EulerianRotation.Lower
import TruthMines.EulerianRotation.Upper

/-!
# Exact reset thresholds at even orders

The inverse rotation nearest n/2-1 in the allowed range is n/2-1 at
multiples of four and n/2-2 at orders congruent to two modulo four.
Both choices are units. The resulting thresholds are n²/2-3 and n²/2-5.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.EulerianRotation

variable {n u : ℕ} [NeZero n] {s : ZMod n}

/-- Exact threshold as a function of the inverse rotation u. -/
theorem rotation_threshold (h : Parameters s u) :
    (rot s).IsStronglyConnected ∧
    (∀ x, #((rot s).preimage {x} [false]) + #((rot s).preimage {x} [true]) = 2) ∧
    (rot s).IsSynchronizing ∧
    ((rot s).resetThreshold:ℤ) + 3 = 2*((u:ℤ)+1)*((n:ℤ)-u-1) := by
  obtain ⟨w,hw,hl⟩ := upper h
  have hs : (rot s).IsSynchronizing := ⟨w,hw⟩
  refine ⟨EulerianBinary.connected_of_balanced (balance s) hs,
    fun x => by simpa using balance s {x},hs,?_⟩
  have hu := (rot s).resetThreshold_le_of_isResetWord hw
  obtain ⟨v,hv,hr⟩ := (rot s).exists_resetWord_of_isSynchronizing hs
  have hh := lower h hr
  rw [arrival_full h] at hl hh
  omega

def choice (n : ℕ) := if n%4 = 0 then n/2-1 else n/2-2

def exampleAt (n : ℕ) : Automaton (ZMod n) Bool := rot ((choice n : ZMod n)⁻¹)

omit [NeZero n] in
private lemma param (hn : 4 ≤ n) (he : Even n) :
    Parameters ((choice n : ZMod n)⁻¹) (choice n) := by
  obtain ⟨k,hk⟩ := he
  have hc : (choice n).Coprime 2 := by
    rw [Nat.coprime_two_right,Nat.odd_iff]
    unfold choice
    split <;> omega
  have hu : (choice n).Coprime n := by
    by_cases h : n%4 = 0
    · have ha : n = 2+2*choice n := by rw [choice,ite_eq_left h]; omega
      conv_rhs => rw [ha]
      exact (Nat.coprime_add_mul_right_right _ 2 2).mpr hc
    have ha : n = 4+2*choice n := by rw [choice,ite_eq_right h]; omega
    conv_rhs => rw [ha]
    exact (Nat.coprime_add_mul_right_right _ 4 2).mpr (hc.pow_right 2)
  exact ⟨ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime ..).mpr hu),
    by unfold choice; split <;> omega,by unfold choice; split <;> omega⟩

/-- At every even n ≥ 4, explicit binary Eulerian examples reach
n²/2-3 for n divisible by four and n²/2-5 otherwise. -/
theorem even_eulerian_threshold (n : ℕ) [NeZero n] (hn : 4 ≤ n) (he : Even n) :
    Fintype.card (ZMod n) = n ∧
    (exampleAt n).IsStronglyConnected ∧
    (∀ x, #((exampleAt n).preimage {x} [false]) +
      #((exampleAt n).preimage {x} [true]) = 2) ∧
    (exampleAt n).IsSynchronizing ∧
    2*(exampleAt n).resetThreshold + (if n%4 = 0 then 6 else 10) = n^2 := by
  obtain ⟨hc,hi,hs,hr⟩ := rotation_threshold (param hn he)
  refine ⟨ZMod.card _,hc,hi,hs,?_⟩
  obtain ⟨k,hk⟩ := he
  unfold exampleAt
  have ha : (n:ℤ) = 2*choice n + (if n%4 = 0 then 2 else 4) := by
    unfold choice
    split <;> omega
  have hb : 2*(2*((choice n:ℤ)+1)*((n:ℤ)-choice n-1)-3) +
      (if n%4 = 0 then 6 else 10) = (n:ℤ)^2 := by
    rw [ha]
    split <;> ring
  rw [← Int.natCast_pow] at hb
  split_ifs at hb ⊢ <;> omega

end TruthMines.EulerianRotation
