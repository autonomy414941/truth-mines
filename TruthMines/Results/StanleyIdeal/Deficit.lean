module

public import TruthMines.Results.StanleyIdeal.Powers
public import TruthMines.Results.StanleyIdeal.Spaces
public import TruthMines.Results.StanleyDeficit.Solution

/-!
# Arbitrarily large deficits for interval partitions of constructible complexes

Lift a putative good partition of the power to a Stanley decomposition
of the face ring and use the tensor power bound.
-/

@[expose] public section

namespace TruthMines.Results.StanleyIdeal

open Finset

open Core.Combinatorics StanleyDeficit

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {K : Set (Finset V)} {r : ℕ}

/-- Lift an interval partition on a join to a decomposition of its face ring. -/
theorem to_power (hk : Complex K) {Q : Set (Finset (I × V) × Finset (I × V))}
    (h : Partitions (power I K) Q) :
    ∃ P : Finset (Space (I × V)), Decomposition K P ∧ ∀ p ∈ P, ∃ q ∈ Q, p.free = q.2 := by
  have hc : ∀ s ∈ power I K, ∀ t ∈ power I K, ∀ u, s ⊆ u → u ⊆ t → u ∈ power I K := by
    intro _ _ t ht u _ hu i
    exact hk.2 _ (ht i) _ fun v hv => mem_row.mpr (hu (mem_row.mp hv))
  obtain ⟨P, hp, he⟩ := lift_partition hc h
  have eq (a : I × V → ℕ) : supp a ∈ power I K ↔ Standard K a := by
    simp only [power, Set.mem_ofPred_eq, row, prodRow, mem_supp, Standard]
  exact ⟨P, ⟨fun p h₁ a h₂ => (eq a).mp (hp.1 p h₁ a h₂),
    fun a h₁ => hp.2 a ((eq a).mpr h₁)⟩, he⟩

omit [DecidableEq V] in
private theorem rank_le (h : Constructible r K) : r ≤ Fintype.card V := by
  induction h with
  | simplex => exact card_le_univ _
  | glue _ _ _ ih _ _ => exact ih

theorem deficits (k : ℕ) :
    ∃ (X : Type) (_ : Fintype X) (_ : Nonempty X) (B : Set (Finset X)) (d : ℕ),
      Constructible d B ∧ d ≤ Fintype.card X ∧
        ∀ Q, Partitions B Q → ∃ q ∈ Q, q.2.card + k < d := by
  classical
  obtain ⟨V, _, K, _, r, hr, hm, hk, _, hb, h⟩ := linear_deficit
  let n := Fintype.card K * (k + 1)
  have hn : 0 < n := Nat.mul_pos hm (Nat.succ_pos _)
  let _ : Nonempty V := Fintype.card_pos_iff.mp (hr.trans_le (rank_le hb))
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hc : Constructible (n * r) (power (Fin n) K) := by
    simpa only [Fintype.card_fin] using power_constructible (Fin n) hb
  refine ⟨Fin n × V, inferInstance, inferInstance, power (Fin n) K, n * r, hc, rank_le hc, ?_⟩
  intro Q hQ
  obtain ⟨P, hp, he⟩ := to_power hk hQ
  obtain ⟨p, hp', ht⟩ := (h n).2 P hp
  obtain ⟨q, hq, hf⟩ := he p hp'
  refine ⟨q, hq, ?_⟩
  rw [hf] at ht
  have hx : Fintype.card K * (q.2.card + (k + 1)) ≤ Fintype.card K * (n * r) := by
    rw [Nat.mul_add]
    exact ht
  have := Nat.le_of_mul_le_mul_left hx hm
  omega

end TruthMines.Results.StanleyIdeal
