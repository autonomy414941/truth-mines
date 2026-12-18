module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-!
# Cartesian factorization of facet-ridge graphs

The dual graph of a simplicial join is the Cartesian product of the dual graphs.
Here we prove the converse for closed pure simplicial pseudomanifolds, represented
by their lists of distinct, uniform finite facets with exactly two facets at
every ridge. The nontrivial step is to recover a join from a product of
*uncolored* dual graphs: distinct Cartesian factors specify directions, but not
the vertices of any facet. An induced Cartesian square transports a dropped
corner identically through the other direction. The two corner sets therefore
depend only on their own graph coordinate.

In `FacetModel.cartesian_factor_links` each factor has exactly the asserted
facet adjacency and is the simplicial link of every facet of the opposite
factor. `joinFacetMap` combines specified facet-preserving isomorphisms, and
`FacetMap.unique` proves their uniqueness in the closed model. Thus a
minimal-dimensional counterexample to the combinatorial-sphere version of
the Blind–Mani–Kalai conjecture has a Cartesian-prime dual graph. This
application uses the defining link-closure property of combinatorial spheres;
we do not claim results about links of arbitrary non-PL triangulations of
topological spheres.

Compare Ceballos and Doolittle, *Subword complexes and Kalai's conjecture on
reconstruction of spheres*, Conjecture 1.2 (arXiv:2206.15461), and Yang,
*Reconstructing a shellable sphere from its facet-ridge graph*
(arXiv:2401.04220). No shelling, polytopality or subword hypothesis is used.
The Cartesian-prime case is not resolved.
-/

set_option autoImplicit false
open Finset

@[expose] public section

namespace CartesianDual

variable {V : Type*} [DecidableEq V]

/-- Exchange one corner in each direction. -/
def Adj (A B : Finset V) : Prop := (A \ B).card = 1 ∧ (B \ A).card = 1

lemma unique_sdiff {A B : Finset V} (h : (A \ B).card = 1) {a : V}
    (ha : a ∈ A) (hb : a ∉ B) : A \ B = {a} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · simpa using Finset.mem_sdiff.mpr ⟨ha, hb⟩
  · simp [h]


lemma square_transport {A B C D : Finset V} {a b : V}
    (hAB : A \ B = {a}) (hBA : B \ A = {b})
    (hAC : Adj A C) (hBD : Adj B D) (hCD : Adj C D)
    (hAD : ¬ Adj A D) (hBC : ¬ Adj B C)
    (haC : a ∈ C) (hbD : b ∈ D) : A \ C = B \ D := by
  have hAa : a ∈ A ∧ a ∉ B := by
    have h : a ∈ A \ B := by rw [hAB]; simp
    exact Finset.mem_sdiff.mp h
  have hBb : b ∈ B ∧ b ∉ A := by
    have h : b ∈ B \ A := by rw [hBA]; simp
    exact Finset.mem_sdiff.mp h
  have hxAB (x : V) : (x ∈ A ∧ x ∉ B) ↔ x = a := by
    rw [← Finset.mem_sdiff, hAB, Finset.mem_singleton]
  have hxBA (x : V) : (x ∈ B ∧ x ∉ A) ↔ x = b := by
    rw [← Finset.mem_sdiff, hBA, Finset.mem_singleton]
  have haD : a ∉ D := by
    intro haD
    have hDB := unique_sdiff hBD.2 haD hAa.2
    have hxDB (x : V) : (x ∈ D ∧ x ∉ B) ↔ x = a := by
      rw [← Finset.mem_sdiff, hDB, Finset.mem_singleton]
    have hAD' : A \ D = B \ D := by
      ext x
      simp only [mem_sdiff]
      by_cases h : x ∈ D
      · simp [h]
      · have hxa : x ≠ a := by exact fun z => h (z ▸ haD)
        have hxb : x ≠ b := by exact fun z => h (z ▸ hbD)
        have ha := (hxAB x).not.mpr hxa
        have hb := (hxBA x).not.mpr hxb
        tauto
    have hDA' : D \ A = {b} := by
      ext x
      simp only [mem_sdiff, mem_singleton]
      constructor
      · rintro ⟨hxD, hxA⟩
        by_cases hxB : x ∈ B
        · exact (hxBA x).mp ⟨hxB, hxA⟩
        · exact False.elim (hxA ((hxDB x).mp ⟨hxD,hxB⟩ ▸ hAa.1))
      · rintro rfl
        exact ⟨hbD,hBb.2⟩
    exact hAD ⟨by rw [hAD']; exact hBD.1, by rw [hDA']; simp⟩
  have hbC : b ∉ C := by
    intro hbC
    have hCA := unique_sdiff hAC.2 hbC hBb.2
    have hxCA (x : V) : (x ∈ C ∧ x ∉ A) ↔ x = b := by
      rw [← Finset.mem_sdiff, hCA, Finset.mem_singleton]
    have hBC' : B \ C = A \ C := by
      ext x
      simp only [mem_sdiff]
      by_cases h : x ∈ C
      · simp [h]
      · have hxa : x ≠ a := by exact fun z => h (z ▸ haC)
        have hxb : x ≠ b := by exact fun z => h (z ▸ hbC)
        have ha := (hxAB x).not.mpr hxa
        have hb := (hxBA x).not.mpr hxb
        tauto
    have hCB' : C \ B = {a} := by
      ext x
      simp only [mem_sdiff, mem_singleton]
      constructor
      · rintro ⟨hxC, hxB⟩
        by_cases hxA : x ∈ A
        · exact (hxAB x).mp ⟨hxA, hxB⟩
        · exact False.elim (hxB ((hxCA x).mp ⟨hxC,hxA⟩ ▸ hBb.1))
      · rintro rfl
        exact ⟨haC,hAa.2⟩
    exact hBC ⟨by rw [hBC']; exact hAC.1, by rw [hCB']; simp⟩
  have hCD' := unique_sdiff hCD.1 haC haD
  have hDC' := unique_sdiff hCD.2 hbD hbC
  have hxCD (x : V) : (x ∈ C ∧ x ∉ D) ↔ x = a := by
    rw [← Finset.mem_sdiff, hCD', Finset.mem_singleton]
  have hxDC (x : V) : (x ∈ D ∧ x ∉ C) ↔ x = b := by
    rw [← Finset.mem_sdiff, hDC', Finset.mem_singleton]
  ext x
  simp only [mem_sdiff]
  by_cases ha : x = a
  · subst x
    simp [haC, hAa.2]
  by_cases hb : x = b
  · subst x
    simp [hbD, hBb.2]
  have h₁ := (hxAB x).not.mpr ha
  have h₂ := (hxBA x).not.mpr hb
  have h₃ := (hxCD x).not.mpr ha
  have h₄ := (hxDC x).not.mpr hb
  tauto


variable {I J : Type*}

structure Grid (R : I → I → Prop) (S : J → J → Prop) (F : I → J → Finset V) : Prop where
  adj : ∀ i k j l, Adj (F i j) (F k l) ↔ (i = k ∧ S j l) ∨ (j = l ∧ R i k)
  irreflL : ∀ i, ¬ R i i
  irreflR : ∀ j, ¬ S j j
  symmL : ∀ {i k}, R i k → R k i
  symmR : ∀ {j l}, S j l → S l j
  thin : ∀ i j k l k' l', Adj (F i j) (F k l) → Adj (F i j) (F k' l') →
      F i j \ F k l = F i j \ F k' l' → k = k' ∧ l = l'
  full : ∀ i j x, x ∈ F i j →
      (∃ k, R i k ∧ x ∉ F k j) ∨ (∃ l, S j l ∧ x ∉ F i l)

lemma Grid.transport {R : I → I → Prop} {S : J → J → Prop} {F : I → J → Finset V}
    (G : Grid R S F) {i k : I} {j l : J} (hR : R i k) (hS : S j l) :
    F i j \ F k j = F i l \ F k l := by
  have hneI : i ≠ k := fun h => G.irreflL i (h ▸ hR)
  have hneJ : j ≠ l := fun h => G.irreflR j (h ▸ hS)
  have hAB := (G.adj i i j l).mpr (Or.inl ⟨rfl,hS⟩)
  have hAC := (G.adj i k j j).mpr (Or.inr ⟨rfl,hR⟩)
  have hBD := (G.adj i k l l).mpr (Or.inr ⟨rfl,hR⟩)
  have hCD := (G.adj k k j l).mpr (Or.inl ⟨rfl,hS⟩)
  have hBA : Adj (F i l) (F i j) := ⟨hAB.2,hAB.1⟩
  have hAD : ¬ Adj (F i j) (F k l) := by
    intro h
    rcases (G.adj i k j l).mp h with h | h
    · exact hneI h.1
    · exact hneJ h.1
  have hBC : ¬ Adj (F i l) (F k j) := by
    intro h
    rcases (G.adj i k l j).mp h with h | h
    · exact hneI h.1
    · exact hneJ h.1.symm
  obtain ⟨a,ha⟩ := Finset.card_eq_one.mp hAB.1
  obtain ⟨b,hb⟩ := Finset.card_eq_one.mp hAB.2
  have hAa : a ∈ F i j ∧ a ∉ F i l := by
    have h : a ∈ F i j \ F i l := by rw [ha]; simp
    exact Finset.mem_sdiff.mp h
  have hBb : b ∈ F i l ∧ b ∉ F i j := by
    have h : b ∈ F i l \ F i j := by rw [hb]; simp
    exact Finset.mem_sdiff.mp h
  have haC : a ∈ F k j := by
    by_contra hh
    have hu := unique_sdiff hAC.1 hAa.1 hh
    exact hneI ((G.thin i j k j i l hAC hAB (hu.trans ha.symm)).1.symm)
  have hbD : b ∈ F k l := by
    by_contra hh
    have hu := unique_sdiff hBD.1 hBb.1 hh
    exact hneI ((G.thin i l k l i j hBD hBA (hu.trans hb.symm)).1.symm)
  exact square_transport ha hb hAC hBD hCD hAD hBC haC hbD


def Left (R : I → I → Prop) (F : I → J → Finset V) (i : I) (j : J) : Set V :=
  {x | ∃ k, R i k ∧ x ∈ F i j \ F k j}

def Right (S : J → J → Prop) (F : I → J → Finset V) (i : I) (j : J) : Set V :=
  {x | ∃ l, S j l ∧ x ∈ F i j \ F i l}

lemma Grid.leftAlong {R : I → I → Prop} {S : J → J → Prop} {F : I → J → Finset V}
    (G : Grid R S F) {j l : J} (h : Relation.ReflTransGen S j l) (i : I) :
    Left R F i j = Left R F i l := by
  induction h with
  | refl => rfl
  | tail _ H ih =>
    rw [ih]
    ext x
    simp only [Left, Set.mem_ofPred_eq]
    constructor <;> rintro ⟨k,hk,hx⟩
    · exact ⟨k,hk,G.transport hk H ▸ hx⟩
    · exact ⟨k,hk,(G.transport hk H).symm ▸ hx⟩

lemma Grid.flip {R : I → I → Prop} {S : J → J → Prop} {F : I → J → Finset V}
    (G : Grid R S F) : Grid S R (fun j i => F i j) := by
  constructor
  · intro j l i k
    rw [G.adj i k j l]
    tauto
  · exact G.irreflR
  · exact G.irreflL
  · exact G.symmR
  · exact G.symmL
  · intro j i l k l' k' h₁ h₂ he
    exact (G.thin i j k l k' l' h₁ h₂ he).symm
  · intro j i x hx
    exact (G.full i j x hx).symm

lemma Grid.partition {R : I → I → Prop} {S : J → J → Prop} {F : I → J → Finset V}
    (G : Grid R S F) (i : I) (j : J) :
    (↑(F i j) : Set V) = Left R F i j ∪ Right S F i j ∧
      Disjoint (Left R F i j) (Right S F i j) := by
  constructor
  · ext x
    simp only [Finset.mem_coe, Set.mem_union, Left, Right, Set.mem_ofPred_eq, mem_sdiff]
    constructor
    · intro h
      rcases G.full i j x h with ⟨k,h₁,h₂⟩ | ⟨l,h₁,h₂⟩
      · exact Or.inl ⟨k,h₁,h,h₂⟩
      · exact Or.inr ⟨l,h₁,h,h₂⟩
    · rintro (⟨_,_,h,_⟩ | ⟨_,_,h,_⟩) <;> exact h
  · rw [Set.disjoint_left]
    intro x hl hr
    rcases hl with ⟨k,hk,hx⟩
    rcases hr with ⟨l,hl,hy⟩
    have h₁ := (G.adj i k j j).mpr (Or.inr ⟨rfl,hk⟩)
    have h₂ := (G.adj i i j l).mpr (Or.inl ⟨rfl,hl⟩)
    have hsub := (unique_sdiff h₁.1 (mem_sdiff.mp hx).1 (mem_sdiff.mp hx).2).trans
      (unique_sdiff h₂.1 (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2).symm
    have h := (G.thin i j k j i l h₁ h₂ hsub).1
    exact G.irreflL i (h ▸ hk)

theorem Grid.factors {R : I → I → Prop} {S : J → J → Prop} {F : I → J → Finset V}
    (G : Grid R S F) (i₀ : I) (j₀ : J)
    (hI : ∀ i, Relation.ReflTransGen R i₀ i) (hJ : ∀ j, Relation.ReflTransGen S j₀ j) :
    ∃ P : I → Set V, ∃ Q : J → Set V,
      (∀ i j, (↑(F i j) : Set V) = P i ∪ Q j) ∧ (∀ i j, Disjoint (P i) (Q j)) := by
  refine ⟨fun i => Left R F i j₀, fun j => Right S F i₀ j, ?_, ?_⟩
  · intro i j
    change (↑(F i j) : Set V) = Left R F i j₀ ∪ Right S F i₀ j
    rw [G.leftAlong (hJ j) i]
    have h := G.flip.leftAlong (hI i) j
    change Right S F i₀ j = Right S F i j at h
    rw [h]
    exact (G.partition i j).1
  · intro i j
    change Disjoint (Left R F i j₀) (Right S F i₀ j)
    rw [G.leftAlong (hJ j) i]
    have h := G.flip.leftAlong (hI i) j
    change Right S F i₀ j = Right S F i j at h
    rw [h]
    exact (G.partition i j).2


lemma Adj.union_common {A B C : Finset V} (hac : Disjoint A C) (hbc : Disjoint B C) :
    Adj (A ∪ C) (B ∪ C) ↔ Adj A B := by
  have h₁ : (A ∪ C) \ (B ∪ C) = A \ B := by
    ext x
    have hh : x ∈ A → x ∉ C := fun h hc => Finset.disjoint_left.mp hac h hc
    simp only [mem_sdiff, mem_union]
    tauto
  have h₂ : (B ∪ C) \ (A ∪ C) = B \ A := by
    ext x
    have hh : x ∈ B → x ∉ C := fun h hc => Finset.disjoint_left.mp hbc h hc
    simp only [mem_sdiff, mem_union]
    tauto
  simp only [Adj, h₁, h₂]

/-- The vertex sets split into disjoint factors whose adjacency relations are the given factors. -/
theorem Grid.factors_finset {R : I → I → Prop} {S : J → J → Prop} {F : I → J → Finset V}
    (G : Grid R S F) (i₀ : I) (j₀ : J)
    (hI : ∀ i, Relation.ReflTransGen R i₀ i) (hJ : ∀ j, Relation.ReflTransGen S j₀ j)
    (hF : Function.Injective (fun p : I × J => F p.1 p.2)) :
    ∃ P : I → Finset V, ∃ Q : J → Finset V,
      (∀ i j, F i j = P i ∪ Q j) ∧ (∀ i j, Disjoint (P i) (Q j)) ∧
      (∀ i k, Adj (P i) (P k) ↔ R i k) ∧ (∀ j l, Adj (Q j) (Q l) ↔ S j l) ∧
      Function.Injective P ∧ Function.Injective Q := by
  classical
  obtain ⟨P,Q,hUn,hDis⟩ := G.factors i₀ j₀ hI hJ
  let P' : I → Finset V := fun i => (F i j₀).filter (fun x => x ∈ P i)
  let Q' : J → Finset V := fun j => (F i₀ j).filter (fun x => x ∈ Q j)
  have hp (i : I) : (↑(P' i) : Set V) = P i := by
    ext x
    have h := Set.ext_iff.mp (hUn i j₀) x
    simp only [Finset.mem_coe, P', Finset.mem_filter, Set.mem_union] at h ⊢
    tauto
  have hq (j : J) : (↑(Q' j) : Set V) = Q j := by
    ext x
    have h := Set.ext_iff.mp (hUn i₀ j) x
    simp only [Finset.mem_coe, Q', Finset.mem_filter, Set.mem_union] at h ⊢
    tauto
  have hun (i : I) (j : J) : F i j = P' i ∪ Q' j := by
    apply Finset.coe_injective
    simpa only [Finset.coe_union, hp, hq] using hUn i j
  have hd (i : I) (j : J) : Disjoint (P' i) (Q' j) := by
    rw [← Finset.disjoint_coe, hp, hq]
    exact hDis i j
  refine ⟨P', Q', hun, hd, ?_, ?_, ?_, ?_⟩
  · intro i k
    have h := G.adj i k j₀ j₀
    rw [hun i j₀, hun k j₀, Adj.union_common (hd i j₀) (hd k j₀)] at h
    simpa [G.irreflR j₀] using h
  · intro j l
    have h := G.adj i₀ i₀ j l
    rw [hun i₀ j, hun i₀ l, Finset.union_comm (P' i₀) (Q' j),
      Finset.union_comm (P' i₀) (Q' l),
      Adj.union_common (hd i₀ j).symm (hd i₀ l).symm] at h
    simpa [G.irreflL i₀] using h
  · intro i k h
    have h' : F i j₀ = F k j₀ := by rw [hun, hun, h]
    exact congrArg Prod.fst (hF (a₁ := (i,j₀)) (a₂ := (k,j₀)) h')
  · intro j l h
    have h' : F i₀ j = F i₀ l := by rw [hun, hun, h]
    exact congrArg Prod.snd (hF (a₁ := (i₀,j)) (a₂ := (i₀,l)) h')


/-- A closed pure simplicial pseudomanifold given by the list of its facets.
Each ridge of a facet belongs to exactly one distinct further facet. -/
structure FacetModel {X : Type*} (F : X → Finset V) : Prop where
  injective : Function.Injective F
  pure : ∀ p q, (F p).card = (F q).card
  closed : ∀ p x, x ∈ F p → ∃! q, q ≠ p ∧ F p \ {x} ⊆ F q

lemma FacetModel.other {X : Type*} {F : X → Finset V} (M : FacetModel F)
    {p q : X} {x : V} (hx : x ∈ F p) (hqp : q ≠ p) (hsub : F p \ {x} ⊆ F q) :
    Adj (F p) (F q) ∧ x ∉ F q := by
  have hxq : x ∉ F q := by
    intro hh
    have h₁ : F p ⊆ F q := by
      intro y hy
      by_cases h : y = x
      · simpa [h] using hh
      · exact hsub (by simp [mem_sdiff,hy,h])
    exact hqp (M.injective (Finset.eq_of_subset_of_card_le h₁ (M.pure p q).ge)).symm
  have hd : F p \ F q = {x} := by
    ext y
    simp only [mem_sdiff, mem_singleton]
    constructor
    · rintro ⟨hy,hyn⟩
      by_contra hn
      exact hyn (hsub (by simp [mem_sdiff,hy,hn]))
    · rintro rfl
      exact ⟨hx,hxq⟩
  have he := Finset.card_sdiff_add_card_inter (F p) (F q)
  have he' := Finset.card_sdiff_add_card_inter (F q) (F p)
  rw [Finset.inter_comm (F q) (F p), ← M.pure p q] at he'
  rw [hd, Finset.card_singleton] at he
  exact ⟨⟨by simp [hd], by omega⟩,hxq⟩

lemma FacetModel.thin {X : Type*} {F : X → Finset V} (M : FacetModel F)
    {p q r : X} (hq : Adj (F p) (F q)) (_hr : Adj (F p) (F r))
    (he : F p \ F q = F p \ F r) : q = r := by
  obtain ⟨x,hx⟩ := Finset.card_eq_one.mp hq.1
  have hy := he.symm.trans hx
  have hm : x ∈ F p := by
    have h : x ∈ F p \ F q := by rw [hx]; simp
    exact (Finset.mem_sdiff.mp h).1
  obtain ⟨t,_,hut⟩ := M.closed p x hm
  have aux {u : X} (hu : F p \ F u = {x}) : u ≠ p ∧ F p \ {x} ⊆ F u := by
    constructor
    · intro e
      subst u
      simp at hu
    · intro y hym
      rcases Finset.mem_sdiff.mp hym with ⟨hym, hyx⟩
      by_contra hyn
      have h : y ∈ F p \ F u := Finset.mem_sdiff.mpr ⟨hym,hyn⟩
      rw [hu] at h
      exact hyx h
  exact (hut q (aux hx)).trans (hut r (aux hy)).symm

theorem Grid.ofModel {R : I → I → Prop} {S : J → J → Prop} {F : I → J → Finset V}
    (M : FacetModel (fun p : I × J => F p.1 p.2))
    (hAdj : ∀ i k j l, Adj (F i j) (F k l) ↔ (i = k ∧ S j l) ∨ (j = l ∧ R i k))
    (ri : ∀ i, ¬ R i i) (si : ∀ j, ¬ S j j)
    (rs : ∀ {i k}, R i k → R k i) (ss : ∀ {j l}, S j l → S l j) : Grid R S F := by
  refine ⟨hAdj,ri,si,rs,ss,?_,?_⟩
  · intro i j k l k' l' hq hr he
    have h := M.thin (p := (i,j)) (q := (k,l)) (r := (k',l')) hq hr he
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  · intro i j x hx
    obtain ⟨⟨k,l⟩,⟨hn,hs⟩,_⟩ := M.closed (i,j) x hx
    obtain ⟨hadj,hnx⟩ := M.other (p := (i,j)) (q := (k,l)) hx hn hs
    rcases (hAdj i k j l).mp hadj with ⟨hi,hSrel⟩ | ⟨hj,hr⟩
    · subst k
      exact Or.inr ⟨l,hSrel,hnx⟩
    · subst l
      exact Or.inl ⟨k,hr,hnx⟩


/-- A Cartesian decomposition of the dual graph gives disjoint join factor facet families. -/
theorem FacetModel.cartesian_factors {R : I → I → Prop} {S : J → J → Prop}
    {F : I → J → Finset V} (M : FacetModel (fun p : I × J => F p.1 p.2))
    (hAdj : ∀ i k j l, Adj (F i j) (F k l) ↔ (i = k ∧ S j l) ∨ (j = l ∧ R i k))
    (ri : ∀ i, ¬ R i i) (si : ∀ j, ¬ S j j)
    (rs : ∀ {i k}, R i k → R k i) (ss : ∀ {j l}, S j l → S l j)
    (i₀ : I) (j₀ : J)
    (hI : ∀ i, Relation.ReflTransGen R i₀ i) (hJ : ∀ j, Relation.ReflTransGen S j₀ j) :
    ∃ P : I → Finset V, ∃ Q : J → Finset V,
      (∀ i j, F i j = P i ∪ Q j) ∧ (∀ i j, Disjoint (P i) (Q j)) ∧
      (∀ i k, Adj (P i) (P k) ↔ R i k) ∧ (∀ j l, Adj (Q j) (Q l) ↔ S j l) ∧
      Function.Injective P ∧ Function.Injective Q :=
  (Grid.ofModel M hAdj ri si rs ss).factors_finset i₀ j₀ hI hJ M.injective


/-- Faces of the simplicial complex generated by a family of facets. -/
def Face {X : Type*} (F : X → Finset V) (T : Finset V) : Prop := ∃ i, T ⊆ F i

/-- The ordinary simplicial link, as a predicate on finite vertex sets. -/
def Link {X : Type*} (F : X → Finset V) (U T : Finset V) : Prop :=
  Disjoint U T ∧ Face F (U ∪ T)

theorem link_left {P : I → Finset V} {Q : J → Finset V}
    (hD : ∀ i j, Disjoint (P i) (Q j))
    (hQ : Function.Injective Q) (hpureQ : ∀ j l, (Q j).card = (Q l).card)
    (j₀ : J) (T : Finset V) :
    Link (fun p : I × J => P p.1 ∪ Q p.2) (Q j₀) T ↔ Face P T := by
  constructor
  · rintro ⟨hdis,⟨⟨i,j⟩,h⟩⟩
    have hQsub : Q j₀ ⊆ Q j := by
      intro x hx
      have hm := Finset.mem_union.mp (h (Finset.mem_union_left _ hx))
      refine hm.resolve_left ?_
      intro ha
      exact Finset.disjoint_left.mp (hD i j₀) ha hx
    have hEq : j₀ = j := hQ (Finset.eq_of_subset_of_card_le hQsub (hpureQ j₀ j).ge)
    subst j
    refine ⟨i,?_⟩
    intro x hx
    have hm := Finset.mem_union.mp (h (Finset.mem_union_right _ hx))
    exact hm.resolve_right (fun hb => Finset.disjoint_left.mp hdis hb hx)
  · rintro ⟨i,hi⟩
    refine ⟨?_,⟨(i,j₀),?_⟩⟩
    · apply Finset.disjoint_left.mpr
      intro x hq ht
      exact Finset.disjoint_left.mp (hD i j₀) (hi ht) hq
    · intro x hx
      rcases Finset.mem_union.mp hx with hq | ht
      · exact Finset.mem_union_right _ hq
      · exact Finset.mem_union_left _ (hi ht)

lemma pure_left {P : I → Finset V} {Q : J → Finset V}
    (hD : ∀ i j, Disjoint (P i) (Q j))
    (hPure : ∀ (p q : I × J), (P p.1 ∪ Q p.2).card = (P q.1 ∪ Q q.2).card)
    (j₀ : J) (i k : I) : (P i).card = (P k).card := by
  have h := hPure (i,j₀) (k,j₀)
  change (P i ∪ Q j₀).card = (P k ∪ Q j₀).card at h
  rw [Finset.card_union_of_disjoint (hD i j₀), Finset.card_union_of_disjoint (hD k j₀)] at h
  omega

lemma pure_right {P : I → Finset V} {Q : J → Finset V}
    (hD : ∀ i j, Disjoint (P i) (Q j))
    (hPure : ∀ (p q : I × J), (P p.1 ∪ Q p.2).card = (P q.1 ∪ Q q.2).card)
    (i₀ : I) (j l : J) : (Q j).card = (Q l).card := by
  have h := hPure (i₀,j) (i₀,l)
  change (P i₀ ∪ Q j).card = (P i₀ ∪ Q l).card at h
  rw [Finset.card_union_of_disjoint (hD i₀ j), Finset.card_union_of_disjoint (hD i₀ l)] at h
  omega


theorem link_right {P : I → Finset V} {Q : J → Finset V}
    (hD : ∀ i j, Disjoint (P i) (Q j))
    (hP : Function.Injective P) (hpureP : ∀ i k, (P i).card = (P k).card)
    (i₀ : I) (T : Finset V) :
    Link (fun p : I × J => P p.1 ∪ Q p.2) (P i₀) T ↔ Face Q T := by
  have hswap (U : Finset V) : Face (fun p : I × J => P p.1 ∪ Q p.2) U ↔
      Face (fun p : J × I => Q p.1 ∪ P p.2) U := by
    constructor
    · rintro ⟨⟨i,j⟩,h⟩
      exact ⟨(j,i), by simpa [Finset.union_comm] using h⟩
    · rintro ⟨⟨j,i⟩,h⟩
      exact ⟨(i,j), by simpa [Finset.union_comm] using h⟩
  unfold Link
  rw [hswap]
  exact link_left (fun j i => (hD i j).symm) hP hpureP i₀ T

/-- Cartesian factors recover actual simplicial joins and the link of every opposite facet. -/
theorem FacetModel.cartesian_factor_links {R : I → I → Prop} {S : J → J → Prop}
    {F : I → J → Finset V} (M : FacetModel (fun p : I × J => F p.1 p.2))
    (hAdj : ∀ i k j l, Adj (F i j) (F k l) ↔ (i = k ∧ S j l) ∨ (j = l ∧ R i k))
    (ri : ∀ i, ¬ R i i) (si : ∀ j, ¬ S j j)
    (rs : ∀ {i k}, R i k → R k i) (ss : ∀ {j l}, S j l → S l j)
    (i₀ : I) (j₀ : J)
    (hI : ∀ i, Relation.ReflTransGen R i₀ i) (hJ : ∀ j, Relation.ReflTransGen S j₀ j) :
    ∃ P : I → Finset V, ∃ Q : J → Finset V,
      (∀ i j, F i j = P i ∪ Q j) ∧ (∀ i j, Disjoint (P i) (Q j)) ∧
      (∀ i k, Adj (P i) (P k) ↔ R i k) ∧ (∀ j l, Adj (Q j) (Q l) ↔ S j l) ∧
      Function.Injective P ∧ Function.Injective Q ∧
      (∀ j T, Link (fun p : I × J => F p.1 p.2) (Q j) T ↔ Face P T) ∧
      (∀ i T, Link (fun p : I × J => F p.1 p.2) (P i) T ↔ Face Q T) := by
  obtain ⟨P,Q,hu,hd,ha,hb,hi,hj⟩ := M.cartesian_factors hAdj ri si rs ss i₀ j₀ hI hJ
  have he : (fun p : I × J => F p.1 p.2) = (fun p : I × J => P p.1 ∪ Q p.2) :=
    funext (fun p => hu p.1 p.2)
  have hPure : ∀ (p q : I × J), (P p.1 ∪ Q p.2).card = (P q.1 ∪ Q q.2).card := by
    intro p q
    rw [← hu, ← hu]
    exact M.pure p q
  refine ⟨P,Q,hu,hd,ha,hb,hi,hj,?_,?_⟩
  · intro j T
    rw [he]
    exact link_left hd hj (pure_right hd hPure i₀) j T
  · intro i T
    rw [he]
    exact link_right hd hi (pure_left hd hPure j₀) i T



def Support {X : Type*} (F : X → Finset V) :=
  {x : V // ∃ i, x ∈ F i}

def FacetMap {W X : Type*} [DecidableEq W] (F : X → Finset V) (G : X → Finset W) :=
  {e : Support F ≃ Support G // ∀ x i, x.val ∈ F i ↔ (e x).val ∈ G i}

noncomputable def sumSupport {P : I → Finset V} {Q : J → Finset V}
    (hD : ∀ i j, Disjoint (P i) (Q j)) (i₀ : I) (j₀ : J) :
    Support P ⊕ Support Q ≃ Support (fun p : I × J => P p.1 ∪ Q p.2) := by
  let φ : Support P ⊕ Support Q → Support (fun p : I × J => P p.1 ∪ Q p.2) :=
    Sum.elim
      (fun x => ⟨x.val, by
        obtain ⟨i,hi⟩ := x.property
        exact ⟨(i,j₀),Finset.mem_union_left _ hi⟩⟩)
      (fun x => ⟨x.val, by
        obtain ⟨j,hj⟩ := x.property
        exact ⟨(i₀,j),Finset.mem_union_right _ hj⟩⟩)
  apply Equiv.ofBijective φ
  constructor
  · intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        have e : x.val = y.val := congrArg (fun z : Support (fun p : I × J => P p.1 ∪ Q p.2) => z.val) h
        exact congrArg Sum.inl (Subtype.ext e)
      | inr y =>
        obtain ⟨i,hi⟩ := x.property
        obtain ⟨j,hj⟩ := y.property
        have e : x.val = y.val := congrArg (fun z : Support (fun p : I × J => P p.1 ∪ Q p.2) => z.val) h
        exact False.elim (Finset.disjoint_left.mp (hD i j) hi (e.symm ▸ hj))
    | inr x =>
      cases y with
      | inr y =>
        have e : x.val = y.val := congrArg (fun z : Support (fun p : I × J => P p.1 ∪ Q p.2) => z.val) h
        exact congrArg Sum.inr (Subtype.ext e)
      | inl y =>
        obtain ⟨i,hi⟩ := y.property
        obtain ⟨j,hj⟩ := x.property
        have e : x.val = y.val := congrArg (fun z : Support (fun p : I × J => P p.1 ∪ Q p.2) => z.val) h
        exact False.elim (Finset.disjoint_left.mp (hD i j) hi (e ▸ hj))
  · intro x
    obtain ⟨⟨i,j⟩,hm⟩ := x.property
    rcases Finset.mem_union.mp hm with hi | hj
    · exact ⟨Sum.inl ⟨x.val,⟨i,hi⟩⟩,Subtype.ext rfl⟩
    · exact ⟨Sum.inr ⟨x.val,⟨j,hj⟩⟩,Subtype.ext rfl⟩

lemma sumSupport_inl {P : I → Finset V} {Q : J → Finset V}
    (hD : ∀ i j, Disjoint (P i) (Q j)) (i₀ : I) (j₀ : J)
    (x : Support P) (i : I) (j : J) :
    (sumSupport hD i₀ j₀ (Sum.inl x)).val ∈ P i ∪ Q j ↔ x.val ∈ P i := by
  change x.val ∈ P i ∪ Q j ↔ _
  obtain ⟨k,hk⟩ := x.property
  have hnot : x.val ∉ Q j := Finset.disjoint_left.mp (hD k j) hk
  simp [hnot]

lemma sumSupport_inr {P : I → Finset V} {Q : J → Finset V}
    (hD : ∀ i j, Disjoint (P i) (Q j)) (i₀ : I) (j₀ : J)
    (x : Support Q) (i : I) (j : J) :
    (sumSupport hD i₀ j₀ (Sum.inr x)).val ∈ P i ∪ Q j ↔ x.val ∈ Q j := by
  change x.val ∈ P i ∪ Q j ↔ _
  obtain ⟨k,hk⟩ := x.property
  have hnot : x.val ∉ P i := Finset.disjoint_left.mp (hD i k).symm hk
  simp [hnot]

/-- Reconstruction maps for the two factors combine into a reconstruction
map for their join, preserving the specified product indexing. -/
noncomputable def joinFacetMap {W : Type*} [DecidableEq W]
    {P : I → Finset V} {Q : J → Finset V} {P' : I → Finset W} {Q' : J → Finset W}
    (hD : ∀ i j, Disjoint (P i) (Q j)) (hD' : ∀ i j, Disjoint (P' i) (Q' j))
    (i₀ : I) (j₀ : J) (eP : FacetMap P P') (eQ : FacetMap Q Q') :
    FacetMap (fun p : I × J => P p.1 ∪ Q p.2) (fun p : I × J => P' p.1 ∪ Q' p.2) := by
  let e := sumSupport hD i₀ j₀
  let e' := sumSupport hD' i₀ j₀
  refine ⟨e.symm.trans ((Equiv.sumCongr eP.val eQ.val).trans e'),?_⟩
  rintro x ⟨i,j⟩
  obtain ⟨s,rfl⟩ := e.surjective x
  change (e s).val ∈ P i ∪ Q j ↔
    (e' ((Equiv.sumCongr eP.val eQ.val) (e.symm (e s)))).val ∈ P' i ∪ Q' j
  rw [e.symm_apply_apply]
  cases s with
  | inl z =>
    change (sumSupport hD i₀ j₀ (Sum.inl z)).val ∈ P i ∪ Q j ↔
      (sumSupport hD' i₀ j₀ (Sum.inl (eP.val z))).val ∈ P' i ∪ Q' j
    rw [sumSupport_inl, sumSupport_inl]
    exact eP.property z i
  | inr z =>
    change (sumSupport hD i₀ j₀ (Sum.inr z)).val ∈ P i ∪ Q j ↔
      (sumSupport hD' i₀ j₀ (Sum.inr (eQ.val z))).val ∈ P' i ∪ Q' j
    rw [sumSupport_inr, sumSupport_inr]
    exact eQ.property z j


omit [DecidableEq V] in
theorem FacetMap.unique {W X : Type*} [DecidableEq W] {F : X → Finset V}
    {H : X → Finset W} (M : FacetModel H) (e e' : FacetMap F H) : e = e' := by
  apply Subtype.ext
  ext x
  apply Subtype.ext
  obtain ⟨i,hi⟩ := x.property
  have h1 := (e.property x i).mp hi
  have h2 := (e'.property x i).mp hi
  by_contra hne
  obtain ⟨j,⟨hn,hsub⟩,_⟩ := M.closed i (e'.val x).val h2
  have hkeep : (e.val x).val ∈ H j := hsub (by simp [h1,hne])
  have hdrop := (M.other h2 hn hsub).2
  exact hdrop ((e'.property x j).mp ((e.property x j).mpr hkeep))

section SquareWitness

private def boxFacet (p : Bool × Bool) : Finset (Sum Bool Bool) :=
  {Sum.inl p.1, Sum.inr p.2}

private theorem box_model : FacetModel boxFacet := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ h
    cases a <;> cases b <;> cases c <;> cases d <;>
      first | rfl | exact False.elim ((by decide : boxFacet (_,_) ≠ boxFacet (_, _)) h)
  · rintro ⟨a,b⟩ ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;> decide
  · rintro ⟨a,b⟩ (x | x) h
    · have hh : x = a := by simpa [boxFacet] using h
      subst x
      refine ⟨(!a,b),?_,?_⟩
      · cases a <;> cases b <;> decide
      · rintro ⟨c,d⟩ h
        cases a <;> cases b <;> cases c <;> cases d <;> revert h <;> decide
    · have hh : x = b := by simpa [boxFacet] using h
      subst x
      refine ⟨(a,!b),?_,?_⟩
      · cases a <;> cases b <;> decide
      · rintro ⟨c,d⟩ h
        cases a <;> cases b <;> cases c <;> cases d <;> revert h <;> decide

private theorem box_adjacency (i k j l : Bool) :
    Adj (boxFacet (i,j)) (boxFacet (k,l)) ↔ (i = k ∧ j ≠ l) ∨ (j = l ∧ i ≠ k) := by
  unfold Adj
  cases i <;> cases k <;> cases j <;> cases l <;> decide

end SquareWitness


end CartesianDual
