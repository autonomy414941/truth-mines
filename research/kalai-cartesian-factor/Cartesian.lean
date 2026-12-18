import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic

set_option autoImplicit false
open Finset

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

#print axioms FacetModel.cartesian_factors

end CartesianDual
