module

public import TruthMines.StanleyLimits.Dilate

/-!
# Restriction to a sublattice

Under coordinatewise multiplication by t, the inverse image of a Stanley
space is empty or a single space with the same free coordinates. This
transfers lower bounds backwards and upper bounds forwards.
-/

@[expose] public section

namespace TruthMines.StanleyLimits

open Finset Core.Combinatorics AnalyticSpread

variable {W : Type} {t : ℕ}

private theorem enough (ht : 0 < t) (b : ℕ) : ∃ k, b ≤ t * k :=
  ⟨b, Nat.le_mul_of_pos_left b ht⟩

private def restrictSpace (ht : 0 < t) (p : Space W) : Space W :=
  ⟨fun i => Nat.find (enough ht (p.base i)), p.free⟩

private theorem restrict_iff (ht : 0 < t) {p : Space W}
    (hh : ∃ y, p.contains (times t y)) (x : W → ℕ) :
    (restrictSpace ht p).contains x ↔ p.contains (times t x) := by
  obtain ⟨y, hy⟩ := hh
  have lower (i) : p.base i ≤ t * (restrictSpace ht p).base i :=
    Nat.find_spec (enough ht (p.base i))
  have fixed (i) (hi : i ∉ p.free) : t * (restrictSpace ht p).base i = p.base i := by
    refine le_antisymm ?_ (lower i)
    exact (Nat.mul_le_mul_left _ (Nat.find_min' (enough ht (p.base i))
      (show p.base i ≤ t * y i from (hy i).1))).trans ((hy i).2 hi).le
  constructor
  · intro h i
    refine ⟨(lower i).trans (Nat.mul_le_mul_left _ (h i).1), fun hi => ?_⟩
    change t * x i = p.base i
    rw [(h i).2 hi, fixed i hi]
  intro h i
  refine ⟨Nat.find_min' (enough ht (p.base i)) ((h i).1), fun hi => ?_⟩
  exact Nat.eq_of_mul_eq_mul_left ht (((h i).2 hi).trans (fixed i hi).symm)

variable {D E : Set (W → ℕ)}

theorem restrict_partition (ht : 0 < t) (h : ∀ x, times t x ∈ E ↔ x ∈ D)
    {P} (hp : Decomposes E P) :
    ∃ Q, Decomposes D Q ∧ ∀ q ∈ Q, ∃ p ∈ P, q.free = p.free := by
  obtain ⟨Q, hq, hf⟩ := hp.comap (times t) (restrictSpace ht) h
    (fun _ _ hh => restrict_iff ht hh)
  refine ⟨Q, hq, fun q hq' => ?_⟩
  obtain ⟨p, hm, _, rfl⟩ := hf q hq'
  exact ⟨p, hm, rfl⟩

variable [Fintype W] {d : ℕ}

/-- A decomposition witnessing Stanley depth at least n-d. -/
def Floor (D : Set (W → ℕ)) (d : ℕ) :=
  ∃ P, Decomposes D P ∧ ∀ p ∈ P, Fintype.card W ≤ p.free.card + d

theorem Floor.restrict (he : Floor E d) (ht : 0 < t)
    (h : ∀ x, times t x ∈ E ↔ x ∈ D) : Floor D d := by
  obtain ⟨P, hp, hl⟩ := he
  obtain ⟨Q, hq, hf⟩ := restrict_partition ht h hp
  refine ⟨Q, hq, fun q hq' => ?_⟩
  obtain ⟨p, hp', he'⟩ := hf q hq'
  rw [he']
  exact hl _ hp'

theorem Ceiling.lift (hd : Ceiling D d) (ht : 0 < t)
    (h : ∀ x, times t x ∈ E ↔ x ∈ D) : Ceiling E d := by
  intro P hp
  obtain ⟨Q, hq, hf⟩ := restrict_partition ht h hp
  obtain ⟨q, hq', hl⟩ := hd Q hq
  obtain ⟨p, hp', he⟩ := hf q hq'
  exact ⟨p, hp', he ▸ hl⟩

end TruthMines.StanleyLimits
