module

public import TruthMines.Results.Interference.Deletion

/-!
# A matching whose endpoints totally dominate the conflict graph

Follow an edge deletion when it preserves the hole and otherwise
pass to the common link. Each passage to the link records a pair
and reduces the degree by one. The deleted vertices are all in the
open conflict neighborhoods of the recorded endpoints.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function
open TruthMines.Core.Distributed.ExecutionCells.Space (pt bind bind_bind)

namespace Graph

variable {E : Type} [DecidableEq E] {n : ℕ} {s A : Finset E}
  {i j : E} {C : E → E → Prop}

def ends (Z : Finset (E × E)) := Z.image Prod.fst ∪ Z.image Prod.snd

/-- The cardinality of the endpoint set enforces disjointness. -/
structure Cover (A : Finset E) (C : E → E → Prop) (n : ℕ) (Z : Finset (E × E)) : Prop where
  size : Z.card = n
  disjoint : (ends Z).card = 2*n
  inside : ends Z ⊆ A
  pairs : ∀ p ∈ Z, ¬ C p.1 p.2
  span : ∀ x ∈ A, ∃ y ∈ ends Z, ¬ C x y

variable {Z : Finset (E × E)}

theorem mem_ends {x : E} : x ∈ ends Z ↔ ∃ p ∈ Z, p.1 = x ∨ p.2 = x := by
  simp only [ends,mem_union,mem_image]
  constructor
  · rintro (⟨p,hp,e⟩ | ⟨p,hp,e⟩)
    · exact ⟨p,hp,.inl e⟩
    exact ⟨p,hp,.inr e⟩
  rintro ⟨p,hp,h | h⟩
  · exact .inl ⟨p,hp,h⟩
  exact .inr ⟨p,hp,h⟩

private theorem restore (h : Cover A (allow C i j) n Z) : Cover A C n Z := by
  refine ⟨h.size,h.disjoint,h.inside,fun p hp e => h.pairs p hp (.inl e),?_⟩
  intro x hx
  obtain ⟨y,hy,ne⟩ := h.span x hx
  exact ⟨y,hy,fun e => ne (.inl e)⟩

private theorem extend (g : GraphLaw C) (hi : i ∈ A) (hj : j ∈ A) (e : ¬ C i j)
    (h : Cover (link A C i j) C n Z) : Cover A C (n+1) (insert (i,j) Z) := by
  classical
  have ni : i ∉ ends Z := fun he => e (mem_link.mp (h.inside he)).2.2
  have nj : j ∉ ends Z := fun he => e (g.symm (mem_link.mp (h.inside he)).2.1)
  have out : (i,j) ∉ Z := fun hp => ni (mem_ends.mpr ⟨_,hp,.inl rfl⟩)
  have he : ends (insert (i,j) Z) = insert i (insert j (ends Z)) := by
    ext x; simp [ends]; tauto
  constructor
  · rw [card_insert_of_notMem out,h.size]
  · rw [he,card_insert_of_notMem (by simp [g.distinct e,ni]),card_insert_of_notMem nj,
      h.disjoint]
    omega
  · rw [he]
    exact insert_subset hi (insert_subset hj fun _ hm => (mem_link.mp (h.inside hm)).1)
  · intro p hp
    rcases mem_insert.mp hp with rfl | hp
    · exact e
    exact h.pairs p hp
  intro x hx
  rw [he]
  by_cases ei : C x i
  · by_cases ej : C x j
    · obtain ⟨y,hy,hy'⟩ := h.span x (mem_link.mpr ⟨hx,ei,ej⟩)
      exact ⟨y,mem_insert_of_mem (mem_insert_of_mem hy),hy'⟩
    exact ⟨j,mem_insert_of_mem (mem_insert_self ..),ej⟩
  exact ⟨i,mem_insert_self ..,ei⟩

private noncomputable def missing (A : Finset E) (C : E → E → Prop) : Finset (E × E) := by
  classical
  exact (A ×ˢ A).filter fun p => ¬ C p.1 p.2

omit [DecidableEq E] in
private theorem fewer (hi : i ∈ A) (hj : j ∈ A) (e : ¬ C i j) :
    (missing A (allow C i j)).card < (missing A C).card := by
  classical
  apply card_lt_card
  constructor
  · intro p hp
    obtain ⟨hm,ne⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hm,fun h => ne (.inl h)⟩
  intro h
  have he : (i,j) ∈ missing A C := mem_filter.mpr ⟨mem_product.mpr ⟨hi,hj⟩,e⟩
  exact (mem_filter.mp (h he)).2 (.inr (.inl ⟨rfl,rfl⟩))

private theorem zero (g : GraphLaw C) (hi : i ∈ A) : Fills (Clique A C) 0 := by
  intro z hz hb
  refine ⟨bind z (fun _ => pt {i}),hz.subst ?_,?_⟩
  · intro _ _
    exact .atom ⟨⟨singleton_subset_iff.mpr hi,by simp [g.refl]⟩,card_singleton _⟩
  rw [bind_bind]
  apply hz.cong (G := pt)
  intro x hx
  simp [del,card_eq_zero.mp hx.2]

theorem dominate {n : ℕ} {A : Finset E} {C : E → E → Prop} (g : GraphLaw C)
    (h : ¬ Fills (Clique A C) n) : ∃ Z, Cover A C n Z := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ha
  · by_cases he : n = 0
    · subst n
      exact ⟨∅,by constructor <;> simp [ends]⟩
    apply (h ?_).elim
    intro z hz _
    have eq := hz.eq_zero (fun s hs => he
      (hs.2.symm.trans (by rw [subset_empty.mp hs.1.1,card_empty])))
    exact ⟨0,.zero,eq.symm⟩
  obtain ⟨a,ha⟩ := ha
  cases n with
  | zero => exact (h (zero g ha)).elim
  | succ n =>
    by_cases total : ∀ i ∈ A, ∀ j ∈ A, C i j
    · apply (h (Simplex.fill_cone a ?_ _)).elim
      intro b hb
      have sub := insert_subset ha hb.1
      exact ⟨sub,fun x hx y hy => total _ (sub hx) _ (sub hy)⟩
    push Not at total
    obtain ⟨i,hi,j,hj,e⟩ := total
    by_cases d : Fills (Clique A (allow C i j)) (n+1)
    · have he : ¬ Fills (Clique (link A C i j) C) n :=
        fun q => h (deletion g hi hj e d q)
      obtain ⟨Z,hZ⟩ := dominate g he
      exact ⟨_,extend g hi hj e hZ⟩
    obtain ⟨Z,hZ⟩ := dominate (g.allow i j) d
    exact ⟨_,restore hZ⟩
termination_by (n,(missing A C).card)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · subst_vars
    exact Prod.Lex.right _ (fewer hi hj e)

end Graph

end TruthMines.Results.Interference
