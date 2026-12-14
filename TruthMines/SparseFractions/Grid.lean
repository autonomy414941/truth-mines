module

public import TruthMines.SparseFractions.Height
public import TruthMines.ContinuedFractions.Expansion
public import Mathlib.Tactic.Linarith

/-!
# A common grid of exceptional positions

The partial quotients are numbered from zero. The grid location is
allowed to carry the background digit too.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseFractions

open TruthMines.ContinuedFractions
open Filter Finset Real
open TruthMines.Core.NumberTheory.Arith
open scoped Classical Topology

/-- Strictly increasing positions, with consecutive ratios tending to
infinity. The denominator is incremented so that position zero is allowed. -/
structure Grid (u : ℕ → ℕ) : Prop where
  strict : StrictMono u
  grows : ∀ C : ℕ, ∀ᶠ n in atTop, C * (u n + 1) ≤ u (n+1)

/-- The digits are positive and bounded, with a constant background off the grid. -/
structure Sparse (u : ℕ → ℕ) (a : ℤ) (d : ℕ → ℤ) : Prop where
  bounded : ∃ b, Alphabet d b
  outside : ∀ k, k ∉ Set.range u → d k = a

variable {u : ℕ → ℕ} {a : ℤ} {d : ℕ → ℤ}

theorem Grid.gap (h : Grid u) (C : ℝ) :
    ∀ᶠ n in atTop, C * ((u n : ℝ) + 1) < ((u (n+1) - u n : ℕ) : ℝ) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (C+1)
  filter_upwards [h.grows m] with n hn
  have he : (m : ℝ) * (u n + 1) ≤ u (n+1) := by exact_mod_cast hn
  rw [Nat.cast_sub (h.strict.monotone (Nat.le_succ n))]
  linarith [mul_lt_mul_of_pos_right hm (show (0 : ℝ) < u n + 1 by positivity)]

theorem Grid.before (h : Grid u) (n : ℕ) : u n + 1 ≤ u (n+1) :=
  h.strict (Nat.lt_succ_self _)

theorem between_of_strict (h : StrictMono u) {n k : ℕ} (h₁ : u n < k) (h₂ : k < u (n+1)) :
    k ∉ Set.range u := by
  rintro ⟨m,rfl⟩
  have := h.lt_iff_lt.mp h₁
  have := h.lt_iff_lt.mp h₂
  omega

theorem Sparse.run_of_strict (h : Sparse u a d) (hu : StrictMono u) (n : ℕ) :
    word d 0 (u (n+1)) =
      word d 0 (u n+1) * letter a ^ (u (n+1) - (u n+1)) := by
  have he (m : ℕ) (hm : u n+1+m ≤ u (n+1)) :
      word d 0 (u n+1+m) = word d 0 (u n+1) * letter a ^ m := by
    induction m with
    | zero => simp
    | succ k ih =>
      have hd : d (0+(u n+1+k)) = a := h.outside _ (between_of_strict hu (n := n) (by omega) (by omega))
      rw [← Nat.add_assoc, word, hd, ih (by omega), pow_succ, mul_assoc]
  have h₁ : u n + 1 ≤ u (n+1) := hu (Nat.lt_succ_self n)
  have hg := he (u (n+1) - (u n+1)) (by omega)
  rw [Nat.add_sub_of_le h₁] at hg
  exact hg

theorem Sparse.runs_of_strict (h : Sparse u a d) (hu : StrictMono u) (n : ℕ) :
    word d 0 (u (n+1)+1) =
      word d 0 (u n+1) * letter a ^ (u (n+1) - (u n+1)) * letter (d (u (n+1))) := by
  rw [word, Nat.zero_add, h.run_of_strict hu]

theorem Grid.between (h : Grid u) {n k : ℕ} (h₁ : u n < k) (h₂ : k < u (n+1)) :
    k ∉ Set.range u :=
  between_of_strict h.strict h₁ h₂

theorem Sparse.run (h : Sparse u a d) (hu : Grid u) (n : ℕ) :
    word d 0 (u (n+1)) =
      word d 0 (u n+1) * letter a ^ (u (n+1) - (u n+1)) :=
  h.run_of_strict hu.strict n

theorem Sparse.runs (h : Sparse u a d) (hu : Grid u) (n : ℕ) :
    word d 0 (u (n+1)+1) =
      word d 0 (u n+1) * letter a ^ (u (n+1) - (u n+1)) * letter (d (u (n+1))) :=
  h.runs_of_strict hu.strict n

theorem often_of_strict {P : ℕ → Prop} (hu : StrictMono u) (hf : ∃ᶠ k in atTop, P k)
    (hs : ∀ k, k ∉ Set.range u → ¬P k) : ∃ᶠ n in atTop, P (u (n+1)) := by
  rw [frequently_atTop]
  intro n
  obtain ⟨k,hk,hp⟩ := frequently_atTop.mp hf (u (n+1))
  have hm : k ∈ Set.range u := by_contra fun h => hs k h hp
  obtain ⟨m,rfl⟩ := hm
  have := hu.le_iff_le.mp hk
  exact ⟨m-1,by omega,by rwa [Nat.sub_add_cancel (by omega)]⟩

theorem Grid.often {P : ℕ → Prop} (hu : Grid u) (hf : ∃ᶠ k in atTop, P k)
    (hs : ∀ k, k ∉ Set.range u → ¬P k) : ∃ᶠ n in atTop, P (u (n+1)) := by
  exact often_of_strict hu.strict hf hs

end TruthMines.SparseFractions
