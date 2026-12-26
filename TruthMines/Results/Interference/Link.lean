module

public import TruthMines.Results.Interference.Simplex

/-!
# Adding a compatibility edge

We work with the complement of the conflict graph. Allowing one more
pair adds the join of that pair with the common link. The following
lemmas track the chain degrees on removing or restoring the pair.
-/

@[expose] public section

namespace TruthMines.Results.Interference

open Finset Function

namespace Graph

variable {E : Type} [DecidableEq E] {n : ℕ} {s A : Finset E}
  {i j : E} {C : E → E → Prop}

structure GraphLaw (C : E → E → Prop) : Prop where
  refl : ∀ i, C i i
  symm : ∀ {i j}, C i j → C j i

def Clique (A : Finset E) (C : E → E → Prop) (s : Finset E) :=
  s ⊆ A ∧ ∀ i ∈ s, ∀ j ∈ s, C i j

def allow (C : E → E → Prop) (i j x y : E) :=
  C x y ∨ (x = i ∧ y = j) ∨ (x = j ∧ y = i)

noncomputable def link (A : Finset E) (C : E → E → Prop) (i j : E) : Finset E := by
  classical
  exact A.filter fun x => C x i ∧ C x j

omit [DecidableEq E] in
theorem mem_link {x : E} : x ∈ link A C i j ↔ x ∈ A ∧ C x i ∧ C x j := by
  classical
  exact mem_filter

omit [DecidableEq E] in
theorem GraphLaw.allow (h : GraphLaw C) (i j : E) : GraphLaw (Graph.allow C i j) := by
  refine ⟨fun x => .inl (h.refl x),?_⟩
  intro x y g
  rcases g with g | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact .inl (h.symm g)
  · exact .inr (.inr ⟨rfl,rfl⟩)
  exact .inr (.inl ⟨rfl,rfl⟩)

omit [DecidableEq E] in
theorem GraphLaw.distinct (g : GraphLaw C) (e : ¬ C i j) : i ≠ j := by
  rintro rfl
  exact e (g.refl _)

omit [DecidableEq E] in
theorem Clique.sub {b : Finset E} (h : Clique A C s) (hb : b ⊆ s) : Clique A C b :=
  ⟨hb.trans h.1,fun i hi j hj => h.2 i (hb hi) j (hb hj)⟩

omit [DecidableEq E] in
theorem Clique.weaken (h : Clique A C s) (i j : E) : Clique A (allow C i j) s :=
  ⟨h.1,fun x hx y hy => .inl (h.2 x hx y hy)⟩

omit [DecidableEq E] in
theorem Clique.restore (h : Clique A (allow C i j) s) (hn : ¬ (i ∈ s ∧ j ∈ s)) :
    Clique A C s := by
  refine ⟨h.1,?_⟩
  intro x hx y hy
  rcases h.2 x hx y hy with g | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact g
  · exact (hn ⟨hx,hy⟩).elim
  exact (hn ⟨hy,hx⟩).elim

theorem extracted (h : Layer (Clique A (allow C i j)) (n+1+1) s)
    (ne : i ≠ j) (hi : i ∈ s) (hj : j ∈ s) :
    Layer (Clique (link A C i j) C) n ((s.erase i).erase j) := by
  have sub : (s.erase i).erase j ⊆ s := (erase_subset ..).trans (erase_subset ..)
  have no : i ∉ (s.erase i).erase j := fun v => notMem_erase i s (mem_erase.mp v).2
  have old := (h.1.sub sub).restore (fun v => no v.1)
  refine ⟨⟨?_,old.2⟩,?_⟩
  · intro x hx
    have xi := (mem_erase.mp (mem_erase.mp hx).2).1
    have xj := (mem_erase.mp hx).1
    have use (y) (hy : y ∈ s) : C x y := by
      exact (h.1.2 x (sub hx) y hy).resolve_right (fun v => v.elim (fun f => xi f.1)
        (fun f => xj f.1))
    exact mem_link.mpr ⟨old.1 hx,use _ hi,use _ hj⟩
  rw [card_erase_of_mem (mem_erase_of_ne_of_mem ne.symm hj),card_erase_of_mem hi,h.2]
  omega

omit [DecidableEq E] in
theorem GraphLaw.avoids (g : GraphLaw C) (e : ¬C i j) (h : Clique (link A C i j) C s) :
    i ∉ s ∧ j ∉ s :=
  ⟨fun hi => e (mem_link.mp (h.1 hi)).2.2,fun hj => e (g.symm (mem_link.mp (h.1 hj)).2.1)⟩

theorem restored (g : GraphLaw C) (e : ¬ C i j) (hi : i ∈ A) (hj : j ∈ A)
    (h : Layer (Clique (link A C i j) C) n s) :
    Layer (Clique A (allow C i j)) (n+1+1) (insert i (insert j s)) := by
  obtain ⟨ni,nj⟩ := g.avoids e h.1
  have ne := g.distinct e
  have gl := g.allow i j
  have sub : s ⊆ A := fun _ hx => (mem_link.mp (h.1.1 hx)).1
  refine ⟨⟨insert_subset hi (insert_subset hj sub),?_⟩,?_⟩
  · intro x hx y hy
    simp only [mem_insert] at hx hy
    rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
    · exact gl.refl _
    · exact .inr (.inl ⟨rfl,rfl⟩)
    · exact .inl (g.symm (mem_link.mp (h.1.1 hy)).2.1)
    · exact .inr (.inr ⟨rfl,rfl⟩)
    · exact gl.refl _
    · exact .inl (g.symm (mem_link.mp (h.1.1 hy)).2.2)
    · exact .inl (mem_link.mp (h.1.1 hx)).2.1
    · exact .inl (mem_link.mp (h.1.1 hx)).2.2
    exact .inl (h.1.2 _ hx _ hy)
  rw [card_insert_of_notMem (by simp [ne,ni]),card_insert_of_notMem nj,h.2]

end Graph

end TruthMines.Results.Interference
