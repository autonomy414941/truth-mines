module

public import TruthMines.Results.DenseCompression.Sparsity
public import TruthMines.Results.TripleRendezvous.Packing

/-!
# Packing large images in a sparse graph

For two sets missing at most m vertices each, cross edges at a low-degree
vertex are either internal to one of the sets or incident to their small
symmetric difference. We can therefore pack their traces on a vertex set
of size proportional to m.
-/

@[expose] public section

open Finset TruthMines.Results.TripleRendezvous
open scoped Classical

namespace TruthMines.Results.DenseCompression

variable {Q I : Type*} [Fintype Q] [DecidableEq Q] {E : Q → Q → Prop}
    {X Y H : Finset Q} {m e D b h : ℕ}

private lemma outside (hhigh : ∀ x ∉ H, #(neighbors E univ x) ≤ m/D)
    (hy : Fintype.card Q ≤ Y.card + m) (hey : #(edges E Y Y) ≤ 2*m*e) :
    #(edges E (X \ (X ∩ H)) Y) ≤ 2*m*e + m*(m/D) := by
  let L := (X \ (X ∩ H)) \ Y
  have hc : #(edges E (X \ (X ∩ H)) Y) ≤ #(edges E Y Y) + #(edges E L Y) := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx, hy', he⟩ := mem_edges.mp hxy
    by_cases h : x ∈ Y
    · exact mem_union.mpr (.inl (mem_edges.mpr ⟨h, hy', he⟩))
    · exact mem_union.mpr (.inr (mem_edges.mpr ⟨mem_sdiff.mpr ⟨hx, h⟩, hy', he⟩))
  apply hc.trans
  refine Nat.add_le_add hey (le_trans (count_le_of_degree ?_)
    (Nat.mul_le_mul_right _ (small_diff (X \ (X ∩ H)) hy)))
  intro x hx
  obtain ⟨hx', hh⟩ := mem_sdiff.mp (mem_sdiff.mp hx).1
  refine le_trans (card_le_card ?_) (hhigh x (fun h => hh (mem_inter.mpr ⟨hx', h⟩)))
  exact fun _ h => mem_neighbors.mpr ⟨mem_univ _, (mem_neighbors.mp h).2⟩

private lemma trim_cross (hs : ∀ ⦃x y⦄, E x y → E y x)
    (hhigh : ∀ x ∉ H, #(neighbors E univ x) ≤ m/D)
    (hx : Fintype.card Q ≤ X.card + m) (hy : Fintype.card Q ≤ Y.card + m)
    (hex : #(edges E X X) ≤ 2*m*e) (hey : #(edges E Y Y) ≤ 2*m*e)
    (hsmall : 4*(2*m*e + m*(m/D)) ≤ h^2)
    (hc : h^2 ≤ #(edges E X Y)) :
    h^2 ≤ 2 * #(edges E (X ∩ H) (Y ∩ H)) := by
  have h₁ := count_cut E X Y (X ∩ H) (Y ∩ H)
  rw [count_symm hs X (Y \ (Y ∩ H))] at h₁
  have h₂ := outside (X := X) hhigh hy hey
  have h₃ := outside (X := Y) hhigh hx hex
  omega

/-- A packing bound with parameters depending only on the number of
missing states, even if the whole graph is arbitrarily large. -/
lemma dense_packing (hs : ∀ ⦃x y⦄, E x y → E y x)
    (hedge : #(edges E univ univ) ≤ 2*m*m)
    (hn : 2*D*m ≤ Fintype.card Q) (hm : 0 < m) (hD : 0 < D) (hb : 0 < b)
    (herr : 2*b^2*e ≤ 2*D*m) (hsep : 8*(2*D*m)^2 ≤ b*h^2)
    (hsmall : 4*(2*m*e + m*(m/D)) ≤ h^2)
    {F : I → Finset Q} (J : Finset I)
    (hlarge : ∀ i ∈ J, Fintype.card Q ≤ (F i).card + m)
    (hcost : ∀ i ∈ J, #(edges E (F i) (F i)) ≤ 2*m*e)
    (hd : ∀ i ∈ J, ∀ x ∈ F i, #(neighbors E (F i) x) ≤ e)
    (hcross : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → h^2 ≤ #(edges E (F i) (F j))) :
    J.card ≤ b ^ b := by
  obtain ⟨V, hv, hl⟩ := few_high hedge hD
  obtain ⟨H, hsub, hc⟩ := exists_superset_card_eq hv hn
  have hh (x : Q) (hx : x ∉ H) : #(neighbors E univ x) ≤ m/D :=
    hl x (fun h => hx (hsub h))
  have hcard : Fintype.card H = 2*D*m := (Fintype.card_coe H).trans hc
  let G := fun x y : H => E x.val y.val
  let Z := fun i => (univ : Finset H).filter fun x => x.val ∈ F i
  apply packing_bound (X := Z) (E := G) (by rw [hcard]; positivity) hb
    (by rw [hcard]; exact herr) J
  · intro i hi x hx
    refine le_trans (card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn)
      (hd i hi x.val (mem_filter.mp hx).2)
    intro y hy
    obtain ⟨hy, he⟩ := mem_neighbors.mp hy
    exact mem_neighbors.mpr ⟨(mem_filter.mp hy).2, he⟩
  · intro i hi j hj hij
    have h₁ := trim_cross hs hh (hlarge _ hi) (hlarge _ hj)
      (hcost _ hi) (hcost _ hj) hsmall (hcross _ hi _ hj hij)
    have h₂ : #(edges E (F i ∩ H) (F j ∩ H)) ≤ #(edges G (Z i) (Z j)) := by
      apply card_le_card_of_surjOn (fun p : H × H => (p.1.val, p.2.val))
      rintro ⟨x,y⟩ hxy
      obtain ⟨hx, hy, he⟩ := mem_edges.mp hxy
      obtain ⟨hxi, hxh⟩ := mem_inter.mp hx
      obtain ⟨hyj, hyh⟩ := mem_inter.mp hy
      exact ⟨(⟨x, hxh⟩, ⟨y, hyh⟩), mem_edges.mpr ⟨mem_filter.mpr ⟨mem_univ _, hxi⟩,
        mem_filter.mpr ⟨mem_univ _, hyj⟩, he⟩, rfl⟩
    rw [hcard]
    have := hsep.trans (Nat.mul_le_mul_left b (h₁.trans (Nat.mul_le_mul_left 2 h₂)))
    rw [mul_left_comm b 2] at this
    omega

end TruthMines.Results.DenseCompression
