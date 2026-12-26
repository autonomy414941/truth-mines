module

public import TruthMines.Results.NonpartitionableSphere.Intervals
public import TruthMines.Results.StanleyIdeal.Deficit

/-!
# Linear deficits on boundaries of iterated joins

Fixing a boundary ridge loses at most one unit of the deficit of
the remaining factors. That deficit grows linearly, so restricting
to the boundary cannot repair it.
-/

@[expose] public section

namespace TruthMines.Results.NonpartitionableSphere

open Finset

open Core.Combinatorics StanleyIdeal StanleyDeficit

variable {V I : Type} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  {K : Set (Finset V)} {d : ℕ}

theorem sphere_bound [Fintype K] (hr : ∀ f, Facet K f → f.card = d + 1)
    (hk : Constructible (d + 1) K) (hb : BoundaryIncidence d K) (hn : ¬Partitionable K)
    {P : Set (Finset (Option I × V) × Finset (Option I × V))}
    (hp : Partitions (boundary (power (Option I) K) (sphereRank I d)) P) :
    ∃ p ∈ P, Fintype.card K * p.2.card + Fintype.card I ≤
      Fintype.card K * (sphereRank I d + 1) := by
  obtain ⟨a, ha⟩ := hb.2
  obtain ⟨Q, hq, htop⟩ := slice_partition hk hr (a := a) ha hp
  obtain ⟨L, hl, hfree⟩ := to_power hk.isComplex hq
  obtain ⟨l, hl', hcost⟩ := power_bound hk.isComplex hr hn hl
  obtain ⟨q, hq', he⟩ := hfree l hl'
  obtain ⟨p, hp', hs⟩ := htop q hq'
  rw [he] at hcost
  refine ⟨p, hp', ?_⟩
  have heq : sphereRank I d + 1 = d + 1 + Fintype.card I * (d + 1) := by
    unfold sphereRank
    omega
  apply (Nat.add_le_add_right (Nat.mul_le_mul_left (Fintype.card K) hs) _).trans
  rw [heq, Nat.mul_add _ (d + 1), Nat.mul_add _ (d + 1), Nat.add_assoc]
  exact Nat.add_le_add_left hcost _

theorem join_ball (hr : ∀ f, Facet K f → f.card = d + 1)
    (hk : Constructible (d + 1) K) (hb : BoundaryIncidence d K) (I : Type)
    [Fintype I] [DecidableEq I] :
    Constructible (sphereRank I d + 1) (power (Option I) K) ∧
    (∀ f, Facet (power (Option I) K) f → f.card = sphereRank I d + 1) ∧
    BoundaryIncidence (sphereRank I d) (power (Option I) K) := by
  have he : Fintype.card (Option I) * (d + 1) = sphereRank I d + 1 := by
    rw [Fintype.card_option, Nat.succ_mul]
    unfold sphereRank
    omega
  refine ⟨he ▸ power_constructible (Option I) hk,
    fun f hf => (pure_power hr f hf).trans he, ?_, ?_⟩
  · intro s hs hc
    exact at_most_two hr hb he hs hc
  obtain ⟨a, ha⟩ := hb.2
  obtain ⟨s, hs, _⟩ := enlarge (power_constructible I hk).isComplex.1
  exact ⟨prepend a s, prepend_ridge hr ha hs⟩

end TruthMines.Results.NonpartitionableSphere
