module

public import TruthMines.Results.FixedOrderBases.Quiet
public import TruthMines.Results.FixedOrderBases.Masks
public import TruthMines.Results.CyclicTripleBasis.Layout

/-! # The finite array of ordinary columns and its complexity -/

@[expose] public section

open Finset TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.FixedOrderBases

variable {T J : Type} [Fintype J] {L K C : ℕ}

def replaceHigh (d : Family T J) (b : T → ℤ) : Family T J :=
  fun l i => i.elim (d l none) fun j => j.elim (b l) (aux d l)

omit [Fintype J] in
lemma front_replace (d : Family T J) (b : T → ℤ) :
    front (replaceHigh d b) = front d := by
  ext l (_ | i) <;> rfl

theorem starters [Fintype T] {d : Family T J} (hd : Prepared d) (f : Option J ↪ T) :
    ∃ a : Family T J, Full a ∧ front a = front d ∧ ∀ i, a (f i) (some none) = 0 := by
  obtain ⟨b, hb⟩ := complete_masks hd.front.full
  let S := univ.image f
  refine ⟨replaceHigh d (mask S b), ?_, front_replace _ _, ?_⟩
  · intro g x hx
    have hg : ∃ j, g j ∉ S := by
      by_contra! h
      have hh := card_le_card (show univ.image g ⊆ S by
        intro l hl; obtain ⟨j, _, rfl⟩ := mem_image.mp hl; exact h j)
      simp [S, card_image_of_injective _ f.injective, card_image_of_injective _ g.injective,
        AllRows] at hh
    apply hb S g hg x
    rintro (_ | _ | i)
    · exact hx (some none)
    · exact hx none
    · exact hx (some (some i))
  · intro i
    change mask S b (f i) = 0
    exact ite_eq_left (mem_image_of_mem f (mem_univ i))

noncomputable abbrev starts (T J : Type) [Fintype T] [Fintype J] := Fintype.card (Option J ↪ T)

structure Schedule (w : J ↪ T) (L K : ℕ) where
  d : Stage L K → Family T J
  main : ∀ l, Prepared (d (.inl l))
  quiet : ∀ l i, Quiet (d (.inl l)) (w i)
  start : ∀ f : Option J ↪ T, ∃ k, ∀ i, d (.inr k) (f i) (some none) = 0
  all : ∀ t, Full (d t)
  front : ∀ t, Full (FixedOrderBases.front (d t))
  aux : ∀ t, Full (FixedOrderBases.aux (d t))

theorem schedule_exists [Fintype T] (w : J ↪ T) (L : ℕ) :
    Nonempty (Schedule w L (starts T J)) := by
  obtain ⟨a, ha, hq⟩ := quiet_directions w
  choose b hb hf hz using starters ha
  let e := Fintype.equivFin (Option J ↪ T)
  let d : Stage L (starts T J) → Family T J :=
    Sum.elim (fun _ => a) (Fin.cases a (fun i => b (e.symm i)))
  have he (t) : front (d t) = front a := by
    rcases t with l | k
    · rfl
    · cases k using Fin.cases with
      | zero => rfl
      | succ i => exact hf _
  refine ⟨d, fun _ => ha, fun _ => hq, ?_, ?_, ?_, ?_⟩
  · intro f
    refine ⟨(e f).succ, ?_⟩
    simpa [d] using hz f
  · rintro (l | k)
    · exact ha.all.full
    · cases k using Fin.cases with
      | zero => exact ha.all.full
      | succ i => exact hb _
  · intro t; rw [he]; exact ha.front.full
  · intro t; rw [aux, he]; exact ha.front.radial

variable {w : J ↪ T}

structure Schedule.Bounded [DecidableEq J] (a : Schedule w L K) (C : ℕ) : Prop where
  base : 2 ≤ C
  start : complexity (pairMat startX startY) ≤ C
  all : ∀ t f, complexity (columns (a.d t) f) ≤ C
  front : ∀ t f, complexity (columns (FixedOrderBases.front (a.d t)) f) ≤ C
  aux : ∀ t f, complexity (columns (FixedOrderBases.aux (a.d t)) f) ≤ C

theorem Schedule.bounded [Fintype T] [DecidableEq J] (a : Schedule w L K) :
    ∃ C : ℕ, a.Bounded C := by
  let b (u : Stage L K × (AllRows J ↪ T)) := complexity (columns (a.d u.1) u.2)
  let c (u : Stage L K × (Option J ↪ T)) := complexity (columns (FixedOrderBases.front (a.d u.1)) u.2)
  let d (u : Stage L K × (J ↪ T)) := complexity (columns (FixedOrderBases.aux (a.d u.1)) u.2)
  refine ⟨2 + complexity (pairMat startX startY) + univ.sup b + univ.sup c + univ.sup d,
    by omega, by omega, ?_, ?_, ?_⟩
  · intro t f; exact (le_sup (s := univ) (f := b) (mem_univ (t, f))).trans (by omega)
  · intro t f; exact (le_sup (s := univ) (f := c) (mem_univ (t, f))).trans (by omega)
  · intro t f; exact (le_sup (s := univ) (f := d) (mem_univ (t, f))).trans (by omega)

end TruthMines.Results.FixedOrderBases
