module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Coefficients
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.GCDMonoid.Nat

/-!
# An infinite sequence of distinct rational squareclasses

The successive values are pairwise coprime. Their common residue
in the field of order seven excludes squares. No squarefree sieve
or assertion about primes in polynomial sequences is needed.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

open TruthMines.MixedRamification
open Matrix Entries
open scoped Matrix

namespace Bend


namespace Pencil

def value (r n : ℕ) := factor (n^2*r)

def parameter (r : ℕ) : ℕ → ℕ
  | 0 => 2
  | i+1 => parameter r i * value r (parameter r i)^2

variable {r : ℕ}

theorem residue (hr : (r : ZMod 7) = 1) (i : ℕ) :
    (parameter r i : ZMod 7) = 2 ∧ (value r (parameter r i) : ZMod 7) = 6 := by
  have h (n : ℕ) (e : (n : ZMod 7) = 2) : (value r n : ZMod 7) = 6 := by
    unfold value factor
    push_cast
    rw [e,hr]
    decide
  suffices e : (parameter r i : ZMod 7) = 2 from ⟨e,h _ e⟩
  induction i with
  | zero => simp [parameter]
  | succ i ih =>
    rw [parameter,Nat.cast_mul,Nat.cast_pow,h _ ih,ih]
    decide

theorem not_square (hr : (r : ZMod 7) = 1) (i : ℕ) : ¬ IsSquare (value r (parameter r i)) := by
  rintro ⟨x,h⟩
  have e := (residue hr i).2
  rw [h,Nat.cast_mul] at e
  have hh : ∀ x : ZMod 7, x*x ≠ 6 := by decide
  exact hh _ e

private theorem divides (r : ℕ) {i j : ℕ} (h : i < j) : value r (parameter r i) ∣ parameter r j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [parameter]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with e|e
    · exact dvd_mul_of_dvd_left (ih e) _
    · subst j
      exact dvd_mul_of_dvd_right (dvd_pow_self _ (by decide : 2 ≠ 0)) _

theorem coprime (r : ℕ) {i j : ℕ} (h : i < j) :
    Nat.Coprime (value r (parameter r i)) (value r (parameter r j)) := by
  obtain ⟨k,e⟩ := divides r h
  have t : value r (parameter r j) =
      1 + value r (parameter r i) * (12177*k*parameter r j*r + 18435681*k*parameter r j^3*r^2) := by
    unfold value factor
    rw [e]
    unfold value factor
    ring
  rw [t, Nat.coprime_add_mul_left_right]
  exact Nat.coprime_one_right _

theorem nonsquare_prod (hr : (r : ZMod 7) = 1) {i j : ℕ} (h : i < j) :
    ¬ IsSquare (value r (parameter r i) * value r (parameter r j)) := by
  rintro ⟨k,hk⟩
  have hcop := coprime r h
  have hu : IsUnit (GCDMonoid.gcd (value r (parameter r i)) (value r (parameter r j))) := by
    change IsUnit (Nat.gcd _ _)
    rw [hcop.gcd_eq_one]
    exact isUnit_one
  rw [← sq] at hk
  obtain ⟨d,he⟩ := exists_eq_pow_of_mul_eq_pow hu hk
  exact not_square hr i ⟨d,he.trans (sq d)⟩

end Pencil

end Bend

end

end TruthMines.ElevenTwist
