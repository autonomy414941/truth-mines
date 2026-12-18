module

public import TruthMines.StrongCancellation.Exception

/-!
# Counting both projections under the distinct-triple condition

If a fixed element has a strictly smaller neighbor in the set,
it cannot also have a strictly larger one. At least one of the
two maps is therefore injective on the entire set.
-/

@[expose] public section

noncomputable section

namespace TruthMines.StrongCancellation

open Finset Real
open scoped Classical
open TruthMines.Core.InformationTheory

variable {L : Type} [Lattice L] {C : Finset L}

/-- Strong cancellation, with exactly the distinct triples from
Bidkhori and Huang, Definition 2.1. -/
def Strong (C : Finset L) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → x ≠ z → y ≠ z →
    x ⊓ y ≠ x ⊓ z ∧ x ⊔ y ≠ x ⊔ z

def down (x : ↥C) (y : ↥C) := x.val ⊓ y.val
def up (x : ↥C) (y : ↥C) := x.val ⊔ y.val

theorem Strong.down_away (h : Strong C) (x : ↥C) : Away (down x) x := by
  intro y z hy hz he
  by_contra hn
  exact (h _ x.property _ y.property _ z.property
    (fun e ↦ hy (Subtype.ext e.symm)) (fun e ↦ hz (Subtype.ext e.symm))
    (fun e ↦ hn (Subtype.ext e))).1 he

theorem Strong.up_away (h : Strong C) (x : ↥C) : Away (up x) x := by
  intro y z hy hz he
  by_contra hn
  exact (h _ x.property _ y.property _ z.property
    (fun e ↦ hy (Subtype.ext e.symm)) (fun e ↦ hz (Subtype.ext e.symm))
    (fun e ↦ hn (Subtype.ext e))).2 he

theorem Strong.either (h : Strong C) (x : ↥C) :
    Function.Injective (down x) ∨ Function.Injective (up x) := by
  by_cases hu : ∀ y, y ≠ x → up x y ≠ up x x
  · exact Or.inr ((h.up_away x).injective hu)
  push Not at hu
  obtain ⟨y,hy,he⟩ := hu
  refine Or.inl ((h.down_away x).injective ?_)
  intro z hz h'
  simp only [up,sup_idem,sup_eq_left] at he
  simp only [down,inf_idem,inf_eq_left] at h'
  have hyx : y.val ≠ x.val := fun e ↦ hy (Subtype.ext e)
  have hyz : y.val ≠ z.val := fun e ↦ hyx (le_antisymm he (h'.trans e.ge))
  exact (h _ y.property _ x.property _ z.property hyx hyz
    (fun e ↦ hz (Subtype.ext e.symm))).1
      ((inf_eq_left.mpr he).trans (inf_eq_left.mpr (he.trans h')).symm)

theorem Strong.info [Nonempty ↥C] (h : Strong C) (x : ↥C) :
    2*log C.card - 2*log 2/C.card ≤ (Law.uniform ↥C).info (up x) +
      (Law.uniform ↥C).info (down x) := by
  rw [← Fintype.card_coe]
  rcases h.either x with h₁|h₁
  · rw [Law.info_injective _ _ h₁,Law.entropy_uniform]
    linarith only [(h.up_away x).lower]
  rw [Law.info_injective _ _ h₁,Law.entropy_uniform]
  linarith only [(h.down_away x).lower]


end TruthMines.StrongCancellation
