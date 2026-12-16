module

public import TruthMines.IntersectionEmbedding.Winners
public import TruthMines.IntersectionEmbedding.Meets

/-!
# Single-coordinate extensions force large stars

A Hamming shortest path from a row to the full row starts by inserting
one coordinate. Iterating this rule and reading the path backwards gives
priorities for the comparison theorem.
-/

@[expose] public section

namespace TruthMines.IntersectionEmbedding

open Finset Function

variable {R X : Type} [DecidableEq X] [Fintype X]

/-- Every non-full row can be enlarged by one coordinate within the class. -/
def CanGrow (D : Finset (Finset X)) : Prop :=
  ∀ s ∈ D, s ≠ univ → ∃ x ∉ s, insert x s ∈ D

/-- All deletions of one point from the full trace occur. -/
def Deletions (D : Finset (Finset X)) (b : Finset X) : Prop :=
  ∀ i ∈ b, ∃ t ∈ D, i ∉ t ∧ ∀ j ∈ b, j ≠ i → j ∈ t

variable {D : Finset (Finset X)}

/-- Order the missing coordinates by insertion time. Immediately before
inserting i, earlier insertions are present and later ones still absent. -/
theorem CanGrow.insertion_times (h : CanGrow D) (s : Finset X) (hs : s ∈ D) :
    ∃ w : X → ℕ, ∀ i ∉ s, ∃ t ∈ D, s ⊆ t ∧ i ∉ t ∧ insert i t ∈ D ∧
      (∀ j ≠ i, w j ≤ w i → j ∈ t) ∧ (∀ j ∉ s, w i ≤ w j → j ∉ t) := by
  by_cases hu : s = univ
  · subst s
    exact ⟨fun _ => 0, fun i hn => (hn (mem_univ i)).elim⟩
  obtain ⟨x, hx, ht⟩ := h s hs hu
  obtain ⟨v, hv⟩ := CanGrow.insertion_times h (insert x s) ht
  refine ⟨fun i => if i = x then 0 else v i + 1, fun i hi => ?_⟩
  by_cases he : i = x
  · subst i
    refine ⟨s, hs, Subset.rfl, hx, ht, fun j hj hj' => ?_, fun _ hj _ => hj⟩
    simp [hj] at hj'
  obtain ⟨t, h₁, h₂, h₃, h₄, early, late⟩ := hv i (by simp [he, hi])
  refine ⟨t, h₁, (subset_insert _ _).trans h₂, h₃, h₄, ?_, ?_⟩
  · intro j hj hj'
    by_cases ej : j = x
    · exact h₂ (mem_insert.mpr (.inl ej))
    exact early j hj (by simpa [he, ej] using hj')
  · intro j hj hj'
    by_cases ej : j = x
    · simp [he, ej] at hj'
    exact late j (by simp [ej, hj]) (by simpa [he, ej] using hj')
termination_by Fintype.card X - s.card
decreasing_by
  have hc := card_lt_card (ssubset_univ_iff.mpr hu)
  rw [card_univ] at hc
  rw [card_insert_of_notMem hx]
  omega

/-- The extra rows will make the conclusion independent of the choice of
which coordinates to flip in the extension. -/
def augment (Z : R → X → Prop) : (R ⊕ Option X) → X → Prop
  | .inl r, x => Z r x
  | .inr none, _ => False
  | .inr (some y), x => x = y

omit [DecidableEq X] [Fintype X] in
theorem CrownFree.augment {Z : R → X → Prop} (hz : CrownFree Z) :
    CrownFree (augment Z) := by
  intro r x h
  have hx : Injective x := by
    intro i j he
    by_contra hn
    have hi := (h i j).mpr hn
    rw [← he] at hi
    exact (h i i).mp hi rfl
  have old (i) : ∃ t, r i = Sum.inl t := by
    have two : ∀ a : Fin 4, ∃ j k : Fin 4, a ≠ j ∧ a ≠ k ∧ j ≠ k := by decide
    obtain ⟨j, k, hj, hk, hjk⟩ := two i
    have ej := (h i j).mpr hj
    have ek := (h i k).mpr hk
    cases e : r i with
    | inl t => exact ⟨t, rfl⟩
    | inr y =>
      rw [e] at ej ek
      cases y with
      | none => exact False.elim ej
      | some v => exact (hjk (hx ((show x j = v from ej).trans (show x k = v from ek).symm))).elim
  choose t ht using old
  apply hz t x
  intro i j
  have he := h i j
  rw [ht] at he
  exact he

/-- Input VC dimension at most three. Every extension admitting paths
to the full row realizes a large family of co-singletons. -/
theorem exists_stars (k : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : DecidableEq Y) (C : Finset (Finset Y)),
      IntersectionClosed C ∧ univ ∈ C ∧ ∅ ∈ C ∧ (∀ y : Y, {y} ∈ C) ∧ C.vcDim ≤ 3 ∧
        ∀ D, C ⊆ D → CanGrow D → ∃ b, b.card = k ∧ Deletions D b := by
  classical
  obtain ⟨A, Y, _, hY, Z, hz, hw⟩ := exists_winners k
  let := Fintype.ofFinite Y
  let M := augment Z
  refine ⟨Y, inferInstance, inferInstance, meets M, meets_intersectionClosed M,
    univ_mem_meets, ?_, ?_, hz.augment.vcDim_le, ?_⟩
  · have he : row M (.inr none) = ∅ := by ext y; simp [M, augment]
    rw [← he]
    exact row_mem_meets _
  · intro y
    have he : row M (.inr (some y)) = {y} := by ext z; simp [M, augment]
    rw [← he]
    exact row_mem_meets _
  intro E hsub h
  choose w hp using fun r : A =>
    h.insertion_times (row M (.inl r)) (hsub (row_mem_meets _))
  obtain ⟨e, he⟩ := hw w
  refine ⟨univ.map e, by simp, ?_⟩
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_map.mp hx
  obtain ⟨r, hr, hm⟩ := he i
  obtain ⟨t, ht, hs, hn, _, hall, _⟩ := hp r (e i) fun h' => hr (mem_row.mp h')
  refine ⟨t, ht, hn, fun y hy hy' => ?_⟩
  obtain ⟨j, _, rfl⟩ := mem_map.mp hy
  by_cases h₁ : Z r (e j)
  · exact hs (mem_row.mpr h₁)
  exact hall _ hy' (hm j (fun hij => hy' (congrArg e hij.symm)) h₁)

end TruthMines.IntersectionEmbedding
