module

public import TruthMines.Results.MaximumDualVC.Evaluation
public import TruthMines.Results.SharpDualVC.Parameters
import Mathlib.Data.Fintype.EquivFin

/-!
# Realizing all cuts on the incidence rows

Index the columns by all subsets of $2d+1$ points. Use their smaller sides
as the root sets of the evaluation vectors, and reverse precisely those
columns for which we took complements.
-/

@[expose] public section

namespace TruthMines.Results.MaximumDualVC

open Finset SharpDualVC

variable {n m : ℕ}

private theorem dual_shattered {C : Finset (Finset (Fin n))} (f : Fin m → Finset (Fin n))
    (hf : ∀ p, f p ∈ C) (e : Finset (Fin m) → Fin n)
    (he : ∀ p B, e B ∈ f p ↔ p ∈ B) :
    m ≤ (dual C).vcDim := by
  have hi : Function.Injective f := by
    intro p q hpq
    have h : e {p} ∈ f q := hpq ▸ (he p {p}).mpr (mem_singleton_self _)
    exact (mem_singleton.mp ((he q {p}).mp h)).symm
  have hc : (univ.image f).card = m := by
    rw [card_image_of_injective _ hi, card_univ, Fintype.card_fin]
  refine hc.ge.trans (Shatters.card_le_vcDim ?_)
  intro P hp
  let B := univ.filter fun p => f p ∈ P
  refine ⟨C.filter (fun r => e B ∈ r), mem_image.mpr ⟨e B, mem_univ _, rfl⟩, ?_⟩
  ext r
  by_cases hr : r ∈ univ.image f
  · obtain ⟨p, _, rfl⟩ := mem_image.mp hr
    rw [mem_inter, mem_filter, he]
    simp [B, hf]
  · simp [hr, show r ∉ P from fun h => hr (hp h)]

/-- A vector construction with a dually shattered set of $2d+1$ rows. -/
theorem exists_cut_vectors (d : ℕ) :
    ∃ (v : Fin (2 ^ (2 * d + 1)) → Fin (2 * d + 1) → ℚ)
      (O : Finset (Fin (2 ^ (2 * d + 1)))), 2 * d + 1 ≤ (dual (vectorClass v d O)).vcDim := by
  let e : Finset (Fin (2 * d + 1)) ≃ Fin (2 ^ (2 * d + 1)) :=
    Fintype.equivFinOfCardEq (by rw [Fintype.card_finset, Fintype.card_fin])
  let A := fun i => if (e.symm i).card ≤ d then e.symm i else (e.symm i)ᶜ
  let O := univ.filter fun i => (e.symm i).card ≤ d
  have ha (i) : (A i).card ≤ d := by
    unfold A
    split
    · assumption
    · rw [card_compl, Fintype.card_fin]
      omega
  refine ⟨values A, O, dual_shattered (fun p => orient O (star A p))
    (fun p => mem_image.mpr ⟨_, star_mem A ha p, rfl⟩) e ?_⟩
  intro p B
  by_cases h : B.card ≤ d <;> simp [star, O, A, h]

end TruthMines.Results.MaximumDualVC
