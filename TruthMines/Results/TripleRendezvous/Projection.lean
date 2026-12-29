module

public import TruthMines.Core.Combinatorics.FiniteRelationCounting
public import TruthMines.Results.TripleRendezvous.Agreement

/-!
# Projection onto two-element fibers

Project a graph of reachable pairs through a map whose fibers have size at most
two. We bound the collisions of this projection in two ways. If two edges have
a common endpoint, use a short image containing that endpoint. If both endpoints
are exchanged with their mates, use the minimum-degree core and the containers
that agree on it. All other edges inject into ordered pairs of double fibers.
-/

@[expose] public section

open Finset
open scoped Classical

open TruthMines.Core.Combinatorics.FiniteRelationCounting

namespace TruthMines.Results.TripleRendezvous

variable {Q I : Type*} [Fintype Q] [DecidableEq Q] {G E : Q → Q → Prop}
  {m f : Q → Q} {B C U : Finset Q} {e : ℕ}

/-- An edge that occurs with both choices at its second coordinate. -/
private def repeated (G : Q → Q → Prop) (m : Q → Q) (x y : Q) : Prop :=
  G x y ∧ G x (m y)

private lemma repeated_bound (hm : Function.Involutive m)
    (hs : ∀ x : Q, ∃ X, x ∈ X ∧ Sparse G m e X) :
    #(Rel.interedges (repeated G m) univ univ) ≤ Fintype.card Q * (3 * e) := by
  rw [← card_univ]
  apply count_le_of_degree
  intro x _
  obtain ⟨X, hx, hX⟩ := hs x
  let N := bipartiteAbove G X x
  have hsub : bipartiteAbove (repeated G m) univ x ⊆ missed m X ∪ N ∪ N.image m := by
    intro y hy
    obtain ⟨_, hxy, hxm⟩ := (mem_bipartiteAbove _).mp hy
    by_cases h : y ∈ X
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr ((mem_bipartiteAbove _).mpr ⟨h, hxy⟩))))
    by_cases h' : m y ∈ X
    · exact mem_union.mpr (.inr (mem_image.mpr ⟨m y, (mem_bipartiteAbove _).mpr ⟨h', hxm⟩, hm y⟩))
    exact mem_union.mpr (.inl (mem_union.mpr (.inl (mem_missed.mpr ⟨h,h'⟩))))
  have hN : N.card ≤ e := hX.deg x hx
  have hu := (card_le_card hsub).trans ((card_union_le _ _).trans
    (Nat.add_le_add (card_union_le _ _) card_image_le))
  have := hX.miss
  omega

private def single (G : Q → Q → Prop) (m : Q → Q) (x y : Q) : Prop :=
  G x y ∧ ¬ G x (m y) ∧ ¬ G (m x) y ∧ ¬ G (m x) (m y)

omit [DecidableEq Q] in
private lemma single_bound (hf : ∀ x y, f x = f y → y = x ∨ y = m x)
    (hb : ∀ x, m x ≠ x → f x ∈ B) :
    #(Rel.interedges (single G m) univ univ) ≤ B.card ^ 2 := by
  rw [pow_two, ← card_product]
  apply card_le_card_of_injOn (fun z => (f z.1, f z.2))
  · rintro ⟨x, y⟩ hxy
    obtain ⟨_, _, he, h₁, h₂, _⟩ := Rel.mk_mem_interedges_iff.mp hxy
    exact mem_product.mpr ⟨hb x (fun h => h₂ (by rwa [h])), hb y (fun h => h₁ (by rwa [h]))⟩
  · rintro ⟨x, y⟩ hxy ⟨u, v⟩ huv heq
    obtain ⟨_, _, _, h₁, h₂, h₃⟩ := Rel.mk_mem_interedges_iff.mp hxy
    have he := (Rel.mk_mem_interedges_iff.mp huv).2.2.1
    obtain ⟨hx, hy⟩ := Prod.mk.inj heq
    rcases hf x u hx with rfl | rfl <;> rcases hf y v hy with rfl | rfl
    · rfl
    · exact False.elim (h₁ he)
    · exact False.elim (h₂ he)
    · exact False.elim (h₃ he)

lemma projection_bound (hG : ∀ ⦃x y⦄, G x y → G y x)
    (hm : Function.Involutive m)
    (hf : ∀ x y, f x = f y → y = x ∨ y = m x)
    (hb : ∀ x, m x ≠ x → f x ∈ B)
    (hs : ∀ x : Q, ∃ X, x ∈ X ∧ Sparse G m e X) :
    #(Rel.interedges G univ univ) ≤ B.card ^ 2 + 6 * e * Fintype.card Q +
      #(Rel.interedges (complementary G m) univ univ) := by
  let R := repeated G m
  let T := fun x y => R y x
  let D := complementary G m
  have h₁ : #(Rel.interedges G univ univ) ≤ #(Rel.interedges (single G m) univ univ) +
      #(Rel.interedges (fun x y => R x y ∨ T x y ∨ D x y) univ univ) := by
    apply count_or_le
    intro x y he
    by_cases h : G x (m y)
    · exact .inr (.inl ⟨he,h⟩)
    by_cases h' : G (m x) y
    · exact .inr (.inr (.inl ⟨hG he, hG h'⟩))
    by_cases h'' : G (m x) (m y)
    · exact .inr (.inr (.inr ⟨he,h''⟩))
    exact .inl ⟨he,h,h',h''⟩
  have h₂ := count_or_le (X := univ) (Y := univ)
    (E := fun x y => R x y ∨ T x y ∨ D x y) R (fun x y => T x y ∨ D x y) (fun _ _ => id)
  have h₃ := count_or_le (X := univ) (Y := univ)
    (E := fun x y => T x y ∨ D x y) T D (fun _ _ => id)
  have h₄ : #(Rel.interedges T univ univ) = #(Rel.interedges R univ univ) := count_flip R _ _
  have h₅ := repeated_bound hm hs
  have h₆ := single_bound (G := G) hf hb
  dsimp [R, T, D] at *
  linarith

/-- Inside a container, the core agrees with any member image except for
vertices in missed fibers. -/
private lemma container_count (hG : ∀ x y, G x y → E x y)
    (hag : Agree m C U U)
    (hs : U.Nonempty → ∃ X ⊆ U, Sparse E m e X) :
    #(Rel.interedges (complementary G m) (C ∩ U) (C ∩ U)) ≤ 3 * e * Fintype.card Q := by
  rcases eq_empty_or_nonempty U with he | hu
  · simp [he, Rel.interedges]
  obtain ⟨X, hx, hX⟩ := hs hu
  have hsub : (C ∩ U) \ X ⊆ missed m X := by
    intro x h
    obtain ⟨h', hn⟩ := mem_sdiff.mp h
    obtain ⟨hxc, hxu⟩ := mem_inter.mp h'
    exact mem_missed.mpr ⟨hn, fun hm => hag x hxc hxu (hx hm)⟩
  have he := (card_le_card hsub).trans hX.miss
  let D := complementary G m
  have hle : #(Rel.interedges D X X) ≤ Fintype.card Q * e := by
    have h := interedges_mono_rel (E := D) (F := E) (fun x y hh => hG _ _ hh.1)
      (Subset.refl X) (Subset.refl X)
    exact (card_le_card h).trans ((count_le_of_degree hX.deg).trans
      (Nat.mul_le_mul_right _ (card_le_univ X)))
  have h₁ := (Rel.card_interedges_le_mul D ((C ∩ U) \ X) (C ∩ U)).trans (Nat.mul_le_mul he (card_le_univ _))
  have h₂ := (Rel.card_interedges_le_mul D (C ∩ U) ((C ∩ U) \ X)).trans (Nat.mul_le_mul (card_le_univ _) he)
  have := count_cut D (C ∩ U) (C ∩ U) X X
  change #(Rel.interedges D (C ∩ U) (C ∩ U)) ≤ _
  linarith

lemma complementary_core_bound (hG : ∀ x y, G x y → E x y)
    {J : Finset I} {U : I → Finset Q}
    (hcover : ∀ x y, G x y → ∃ j ∈ J, x ∈ U j ∧ y ∈ U j)
    (hU : ∀ j ∈ J, Agree m C (U j) (U j) ∧
      ((U j).Nonempty → ∃ X ⊆ U j, Sparse E m e X)) :
    #(Rel.interedges (complementary G m) C C) ≤ J.card * (3 * e * Fintype.card Q) := by
  let F (j : I) := Rel.interedges (complementary G m) (C ∩ U j) (C ∩ U j)
  have hsub : Rel.interedges (complementary G m) C C ⊆ J.biUnion F := by
    rintro ⟨x, y⟩ hxy
    obtain ⟨hx, hy, he⟩ := Rel.mk_mem_interedges_iff.mp hxy
    obtain ⟨j, hj, hxj, hyj⟩ := hcover _ _ he.1
    exact mem_biUnion.mpr ⟨j, hj, Rel.mk_mem_interedges_iff.mpr
      ⟨mem_inter.mpr ⟨hx,hxj⟩, mem_inter.mpr ⟨hy,hyj⟩, he⟩⟩
  refine ((card_le_card hsub).trans card_biUnion_le).trans ?_
  have hcnt : ∀ j ∈ J, (F j).card ≤ 3 * e * Fintype.card Q :=
    fun j hj => container_count hG (hU j hj).1 (hU j hj).2
  simpa using sum_le_sum hcnt

end TruthMines.Results.TripleRendezvous
