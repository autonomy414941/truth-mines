module

public import TruthMines.Results.StanleyPowers.Powers
public import TruthMines.Results.StanleyPowers.Base
import Mathlib.Data.Finset.Sum

/-!
# Restriction to one bidegree in the new variables

Intersect each summand with the exponent slice. A surviving summand
gives a space in the old variables, losing at most two free variables.
-/

@[expose] public section

namespace TruthMines.Results.StanleyPowers

open Finset Core.Combinatorics

variable {W : Type}

private def drop (p : Space (Vars W)) : Space W :=
  ⟨fun i => p.base (.inl i), p.free.toLeft⟩

private def hits (p : Space (Vars W)) (a b : ℕ) :=
  ∃ x, p.contains (pack x a b)

private theorem restrict_iff {p : Space (Vars W)} {a b : ℕ} (h : hits p a b) (x : W → ℕ) :
    (drop p).contains x ↔ p.contains (pack x a b) := by
  obtain ⟨_, h⟩ := h
  constructor
  · intro hx i
    rcases i with i | i
    · simpa [drop, pack] using hx i
    exact h (.inr i)
  intro hx i
  simpa [drop, pack] using hx (.inl i)

variable [Fintype W]

theorem slice {D : Set (Finset W)} {L : Set (Vars W → ℕ)}
    {a b : ℕ} (h : ∀ x, pack x a b ∈ L ↔ supp x ∈ D)
    {P} (hp : Decomposes L P) :
    ∃ Q, StanleyIdeal.Decomposes D Q ∧
      ∀ q ∈ Q, ∃ p ∈ P, p.free.card ≤ q.free.card + 2 := by
  obtain ⟨Q, hq, hf⟩ := hp.comap (D := suppFamily D) (fun x => pack x a b) drop h
    (fun _ _ hh => restrict_iff hh)
  refine ⟨Q, hq, fun q hq' => ?_⟩
  obtain ⟨p, hmem, _, rfl⟩ := hf q hq'
  have hr := card_le_univ p.free.toRight
  rw [Fintype.card_bool] at hr
  exact ⟨_, hmem, p.free.card_toLeft_add_card_toRight.symm.trans_le (Nat.add_le_add_left hr _)⟩

theorem slice_short {D : Set (Finset W)} {L : Set (Vars W → ℕ)}
    {a b k r : ℕ} (h : ∀ x, pack x a b ∈ L ↔ supp x ∈ D)
    (hs : Short D (k + 3) (r + 1)) (P) (hp : Decomposes L P) :
    ∃ p ∈ P, p.free.card + k < r := by
  obtain ⟨Q, hq, hf⟩ := slice h hp
  obtain ⟨q, hmem, hh⟩ := hs Q hq
  obtain ⟨p, hmem', hl⟩ := hf q hmem
  exact ⟨p, hmem', by omega⟩

end TruthMines.Results.StanleyPowers
