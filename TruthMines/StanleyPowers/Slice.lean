module

public import TruthMines.StanleyPowers.Powers
public import TruthMines.StanleyPowers.Base
public import TruthMines.AnalyticSpread.Spaces
import Mathlib.Data.Finset.Sum

/-!
# Restriction to one bidegree in the new variables

Intersect each summand with the exponent slice. A surviving summand
gives a space in the old variables, losing at most two free variables.
-/

@[expose] public section

namespace TruthMines.StanleyPowers

open Finset StanleyDeficit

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
    {a b : ℕ} (h : ∀ x, pack x a b ∈ L ↔ StanleyIdeal.supp x ∈ D)
    {P} (hp : AnalyticSpread.Decomposes L P) :
    ∃ Q, StanleyIdeal.Decomposes D Q ∧
      ∀ q ∈ Q, ∃ p ∈ P, p.free.card ≤ q.free.card + 2 := by
  classical
  let Q := (P.filter (fun p => hits p a b)).image drop
  have mem (q) : q ∈ Q ↔ ∃ p ∈ P, hits p a b ∧ drop p = q := by
    simp only [Q, mem_image, mem_filter, and_assoc]
  refine ⟨Q, ⟨?_, ?_⟩, ?_⟩
  · intro q hq x hx
    obtain ⟨p, hmem, hh, rfl⟩ := (mem q).mp hq
    exact (h x).mp (hp.1 _ hmem _ ((restrict_iff hh x).mp hx))
  · intro x hx
    obtain ⟨p, ⟨hmem, he⟩, hu⟩ := hp.2 _ ((h x).mpr hx)
    have hh : hits p a b := ⟨x, he⟩
    refine ⟨drop p, ⟨(mem _).mpr ⟨p, hmem, hh, rfl⟩, (restrict_iff hh x).mpr he⟩, ?_⟩
    rintro q ⟨hq, hq'⟩
    obtain ⟨z, hz, hz', rfl⟩ := (mem q).mp hq
    exact congrArg drop (hu z ⟨hz, (restrict_iff hz' x).mp hq'⟩)
  intro q hq
  obtain ⟨p, hmem, _, rfl⟩ := (mem q).mp hq
  have hr := card_le_univ p.free.toRight
  rw [Fintype.card_bool] at hr
  exact ⟨_, hmem, p.free.card_toLeft_add_card_toRight.symm.trans_le (Nat.add_le_add_left hr _)⟩

theorem slice_short {D : Set (Finset W)} {L : Set (Vars W → ℕ)}
    {a b k r : ℕ} (h : ∀ x, pack x a b ∈ L ↔ StanleyIdeal.supp x ∈ D)
    (hs : Short D (k + 3) (r + 1)) (P) (hp : AnalyticSpread.Decomposes L P) :
    ∃ p ∈ P, p.free.card + k < r := by
  obtain ⟨Q, hq, hf⟩ := slice h hp
  obtain ⟨q, hmem, hh⟩ := hs Q hq
  obtain ⟨p, hmem', hl⟩ := hf q hmem
  exact ⟨p, hmem', by omega⟩

end TruthMines.StanleyPowers
