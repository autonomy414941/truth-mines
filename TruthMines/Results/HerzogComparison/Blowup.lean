module

public import TruthMines.Results.HerzogComparison.Removal
public import TruthMines.Core.Combinatorics.SimplicialComplex.BlockExpansion

/-!
# Lifting a partition to blocks of variables

The preimage of a box requires full blocks on its lower endpoint.
For each site outside its upper endpoint we must exclude one principal
filter. Each exclusion costs at most one unit in the top size.
-/

@[expose] public section

namespace TruthMines.Results.HerzogComparison

open TruthMines.Core.Combinatorics.BlockExpansion

open Finset

variable {V W : Type} [Fintype V] [Fintype W]

private theorem avoid_blocks (p : W → V) (hp : Function.Surjective p) (a S : Finset V) :
    Tiled (Fintype.card W - S.card)
      {t | a ⊆ full p t ∧ ∀ v ∈ S, v ∉ full p t} := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let L := univ.filter (fun z : W => p z ∈ a)
    rw [show {t | a ⊆ full p t ∧ ∀ v ∈ (∅ : Finset V), v ∉ full p t} =
        box L univ by
      ext t
      constructor
      · intro h
        exact ⟨fun z hz => mem_full.mp (h.1 (mem_filter.mp hz).2) z rfl, subset_univ _⟩
      intro h
      exact ⟨fun v hv => mem_full.mpr fun z he =>
        h.1 (mem_filter.mpr ⟨mem_univ _, he.symm ▸ hv⟩), fun _ h => (notMem_empty _ h).elim⟩]
    exact .tile _ _ (subset_univ _) (by simp)
  | @insert v S hv ih =>
    let B := univ.filter (fun z : W => p z = v)
    have mem (t : Finset W) : B ⊆ t ↔ v ∈ full p t :=
      ⟨fun h => mem_full.mpr fun z he => h (mem_filter.mpr ⟨mem_univ _,he⟩),
        fun h z hz => mem_full.mp h z (mem_filter.mp hz).2⟩
    rw [show {t | a ⊆ full p t ∧ ∀ u ∈ insert v S, u ∉ full p t} =
      {t ∈ {t | a ⊆ full p t ∧ ∀ u ∈ S, u ∉ full p t} | ¬ B ⊆ t} by
      ext t
      simp only [Set.mem_ofPred, forall_mem_insert, mem]
      tauto]
    have hn := (card_le_univ (insert v S)).trans (Fintype.card_le_of_surjective p hp)
    rw [card_insert_of_notMem hv] at hn ⊢
    exact (ih.lower (show Fintype.card W - (S.card+1) + 1 ≤ Fintype.card W - S.card by
      omega)).remove B

theorem Tiled.expand [DecidableEq V] {K : Set (Finset V)} {r : ℕ}
    (h : Tiled r K) {p : W → V} (hp : Function.Surjective p) :
    Tiled (Fintype.card W - Fintype.card V + r) (expanded p K) := by
  induction h with
  | empty =>
    rw [show expanded p ∅ = ∅ by rfl]
    exact .empty
  | tile a b _ hb =>
    rw [show expanded p (box a b) =
      {t | a ⊆ full p t ∧ ∀ v ∈ bᶜ, v ∉ full p t} by
      ext t
      constructor
      · exact fun h => ⟨h.1, fun _ hv hx => (mem_compl.mp hv) (h.2 hx)⟩
      exact fun h => ⟨h.1, fun v hv => by_contra fun hn => h.2 v (mem_compl.mpr hn) hv⟩]
    refine (avoid_blocks p hp a bᶜ).lower ?_
    have := Fintype.card_le_of_surjective p hp
    have := card_le_univ b
    rw [card_compl]
    omega
  | join _ _ hd ih jh =>
    exact .join ih jh (fun t ha hb => hd (full p t) ha hb)

end TruthMines.Results.HerzogComparison
