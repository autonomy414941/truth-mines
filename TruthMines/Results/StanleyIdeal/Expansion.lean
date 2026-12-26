module

public import TruthMines.Results.StanleyIdeal.Avoid
public import Mathlib.Data.Fintype.Prod

/-!
# Replacing each vertex by a block of copies

A set of copies is a face exactly when the original vertices whose
entire blocks it contains form a face. This operation preserves
constructibility and raises the rank by the number of extra copies.
-/

@[expose] public section

namespace TruthMines.Results.StanleyIdeal

open Finset

open Core.Combinatorics

variable {V W : Type} [Fintype V] [Fintype W]

open scoped Classical in
noncomputable def full (p : W → V) (t : Finset W) : Finset V :=
  univ.filter fun v => ∀ z, p z = v → z ∈ t

@[simp] theorem mem_full {p : W → V} {t : Finset W} {v : V} :
    v ∈ full p t ↔ ∀ z, p z = v → z ∈ t := by
  classical
  simp [full]

def expanded (p : W → V) (K : Set (Finset V)) := {t | full p t ∈ K}

private theorem simplex_expanded [DecidableEq V] (p : W → V) (s : Finset V) :
    expanded p {t | t ⊆ s} = avoid p univ univ (univ \ s) := by
  ext t
  change full p t ⊆ s ↔ t ⊆ univ ∧ _
  constructor
  · intro hs
    refine ⟨subset_univ _, ?_⟩
    intro v hv
    by_contra hn
    apply (mem_sdiff.mp hv).2
    exact hs (mem_full.mpr (fun z hz => by_contra fun ht => hn ⟨z, mem_univ _, hz, ht⟩))
  rintro ⟨_, h⟩ v hv
  by_contra hn
  obtain ⟨z, _, hz, ht⟩ := h v (mem_sdiff.mpr ⟨mem_univ _, hn⟩)
  exact ht (mem_full.mp hv z hz)

theorem expanded_constructible {K : Set (Finset V)} {r : ℕ} (h : Constructible r K)
    {p : W → V} (hp : Function.Surjective p) :
    Constructible (Fintype.card W - Fintype.card V + r) (expanded p K) := by
  classical
  induction h with
  | simplex s =>
    have he : univ \ s ⊆ (univ : Finset W).image p := by
      intro v _
      obtain ⟨z, rfl⟩ := hp v
      exact mem_image_of_mem _ (mem_univ _)
    have h₁ := avoid_constructible (Finset.Subset.refl _) he
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_univ] at h₁
    have hl := Fintype.card_le_of_surjective p hp
    have hs := card_le_univ s
    rw [simplex_expanded, show Fintype.card W - Fintype.card V + s.card =
      Fintype.card W - (Fintype.card V - s.card) by omega]
    exact h₁
  | glue _ _ _ h₁ h₂ h₃ =>
    exact Constructible.glue h₁ h₂ h₃

end TruthMines.Results.StanleyIdeal
