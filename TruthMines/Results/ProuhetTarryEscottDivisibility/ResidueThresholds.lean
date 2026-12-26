module

public import TruthMines.Results.ProuhetTarryEscottDivisibility.ResidueLifting
public import TruthMines.Results.ProuhetTarryEscottDivisibility.Primorial

/-!
# Prime-power periods at a constant multiple of the totient

Only the *fixed* lower bound 5 ≤ p^m is needed on the modulus of the
count discrepancies. There is no comparison with the length of the lists.
For p ≥ 5 a single block of φ(p^(s+1)) differences therefore suffices.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.ProuhetTarryEscottDivisibility

open Finset Polynomial ThickRoots

variable {p s m k n : ℕ}

/-- Iterate the local obstruction, given a source of congruences for the
next residue counts at every level up to the target. -/
theorem equal_residueCounts {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    [Fact p.Prime] (σ : R →+* ZMod (p^2))
    (hσ : ∀ x : R, red p (σ x) = 0 ↔ (p : R) ∣ x)
    {a b : Fin (k+1) → R} {c : R}
    (he : (∏ i, (X - C (a i))) - (∏ i, (X - C (b i))) = C c)
    (hh : 5 ≤ p^m) (ht : m * (p^s * (p-1)) ≤ k)
    (hg : ∀ j, m * (p^j * (p-1)) ≤ k →
      (∀ r, residueCount a p j r = residueCount b p j r) →
      ∀ r, (p : ℤ)^m ∣ (residueCount a p (j+1) r : ℤ) - residueCount b p (j+1) r) :
    ∀ r, residueCount a p (s+1) r = residueCount b p (s+1) r := by
  suffices ∀ j ≤ s+1, ∀ r, residueCount a p j r = residueCount b p j r from
    this _ le_rfl
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    cases j with
    | zero => simp [residueCount]
    | succ j =>
      have hb : ∀ i ≤ j, ∀ r, residueCount a p i r = residueCount b p i r :=
        fun i hi => ih i (by omega) (by omega)
      have ht' : m * (p^j * (p-1)) ≤ k := le_trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (Fact.out : p.Prime).pos (by omega : j ≤ s)))) ht
      apply lift_residue_counts σ hσ he hb hh
      simpa only [Nat.cast_pow] using hg j ht' (hb j le_rfl)

lemma int_residueCount (a : Fin n → ℤ) (p s : ℕ) (r : ℤ) :
    residueCount a p s r = count a (p^s) r := by
  simp only [residueCount, count, Nat.cast_pow]
  congr 1
  ext i
  simp

lemma int_balanced_of_counts {a b : Fin n → ℤ} (hp : p.Prime)
    (hb : ∀ r, residueCount a p s r = residueCount b p s r) :
    Balanced a b (p^s) := by
  apply balanced_of_gap_hit (pow_pos hp.pos _)
  intro r
  rw [gap_hit, ← int_residueCount, ← int_residueCount, hb, sub_self]

end TruthMines.Results.ProuhetTarryEscottDivisibility
