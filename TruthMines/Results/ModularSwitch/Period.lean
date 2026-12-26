module

public import TruthMines.Results.ModularSwitch.Statement
public import Mathlib.Data.Nat.Multiplicity
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Tactic.Positivity

/-!
# Binomial functions of a prime-power residue
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.ModularSwitch

open Finset

variable {p a k n : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]

/-- Low binomial coefficients do not change at a prime-power shift. -/
theorem choose_step (K : Type) [Field K] [CharP K p] (hk : k < p^a) (n : ℕ) :
    ((p^a + n).choose k : K) = n.choose k := by
  rw [Nat.add_choose_eq, Nat.cast_sum, sum_eq_single (0,k)]
  · simp
  · rintro ⟨i,j⟩ h hne
    have hij : i+j = k := mem_antidiagonal.mp h
    have hi : i ≠ 0 := by
      intro e
      exact hne (Prod.ext e (by simpa [e] using hij))
    have hi' : i ≠ p^a := by omega
    have hzero : ((p^a).choose i : K) = 0 :=
      (CharP.cast_eq_zero_iff K p _).mpr ((Fact.out : Nat.Prime p).dvd_choose_pow hi hi')
    rw [Nat.cast_mul, hzero, zero_mul]
  · simp

theorem choose_period (K : Type) [Field K] [CharP K p] (hk : k < p^a) (n : ℕ) :
    (n.choose k : K) = ((n % p^a).choose k : K) := by
  have plus (u v : ℕ) : ((u+p^a*v).choose k : K) = (u.choose k : K) := by
    induction v with
    | zero => simp
    | succ v ih =>
      rw [Nat.mul_succ, ← add_assoc, add_comm _ (p^a), choose_step K hk, ih]
  exact (congrArg (fun j : ℕ => (j.choose k : K)) (Nat.mod_add_div n (p^a))).symm.trans
    (plus _ _)

/-- The last binomial coordinate recognizes one residue exactly. -/
theorem residue_delta (K : Type) [Field K] [CharP K p] (a n : ℕ) (u : ZMod (p^a)) :
    (((n + (p^a-1-u.val)).choose (p^a-1)) : K) =
      if (n : ZMod (p^a)) = u then 1 else 0 := by
  have hP : 0 < p^a := Nat.pow_pos (Fact.out : Nat.Prime p).pos
  have hv := u.val_lt
  have hlt : p^a-1 < p^a := by omega
  rw [choose_period K hlt]
  let v := (n + (p^a-1-u.val)) % p^a
  have he : v = p^a-1 ↔ (n : ZMod (p^a)) = u := by
    have h₁ : v = p^a-1 ↔ ((n + (p^a-1-u.val) : ℕ) : ZMod (p^a)) =
        ((u.val + (p^a-1-u.val) : ℕ) : ZMod (p^a)) := by
      rw [ZMod.natCast_eq_natCast_iff]
      change v = _ ↔ v = (u.val + (p^a-1-u.val)) % p^a
      rw [Nat.add_sub_of_le (by omega : u.val ≤ p^a-1), Nat.mod_eq_of_lt hlt]
    rw [h₁, Nat.cast_add, Nat.cast_add, ZMod.natCast_zmod_val, add_left_inj]
  change (v.choose (p^a-1):K) = _
  by_cases h : (n : ZMod (p^a)) = u
  · simp [he.mpr h, h]
  · have hv' : v < p^a := Nat.mod_lt _ hP
    have hn := mt he.mp h
    simp [h, Nat.choose_eq_zero_of_lt (by omega : v < p^a-1)]


end TruthMines.Results.ModularSwitch
