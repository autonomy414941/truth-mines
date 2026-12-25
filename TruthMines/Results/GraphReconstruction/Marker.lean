module

public import TruthMines.Results.GraphReconstruction.Isolation

/-!
# Detecting twins by a unique induced pattern

An embedding of the induced pattern on A must fix A pointwise. Two
vertices outside A have identical open neighbourhoods and no other
outside vertex has their signature on A. The marker and the two
vertices are features of the graph. They are unmarked in its deck.
-/

@[expose] public section

open Finset SimpleGraph
open scoped Classical

namespace TruthMines.Results.GraphReconstruction

variable {V : Type*}

/-- The induced pattern on A admits only its given placement, with no
freedom to permute the vertices of A. -/
def IsMarker (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ f : Equiv.Perm V, Agree G (G.comap f) A → ∀ a ∈ A, f a = a

/-- The only two vertices with the prescribed signature are false twins. -/
def MarkedTwins (G : SimpleGraph V) (A : Finset V) (x y : V) : Prop :=
  x ≠ y ∧ x ∉ A ∧ y ∉ A ∧ (∀ z, G.Adj z x ↔ G.Adj z y) ∧
    ∀ z ∉ A, signature G A z = signature G A x → z = x ∨ z = y

variable [Fintype V] {G H : SimpleGraph V} {A : Finset V} {x y : V}

private theorem off_three (hs : A.card + 3 < Fintype.card V) (x y z : V) :
    ∃ v ∉ A, x ≠ v ∧ y ≠ v ∧ z ≠ v := by
  have hc : (insert x (insert y (insert z A))).card < (univ : Finset V).card := by
    have := card_insert_le z A
    have := card_insert_le y (insert z A)
    have := card_insert_le x (insert y (insert z A))
    rw [card_univ]
    omega
  obtain ⟨v, _, h⟩ := exists_mem_notMem_of_card_lt_card hc
  simp only [mem_insert, not_or] at h
  exact ⟨v, h.2.2.2, Ne.symm h.1, Ne.symm h.2.1, Ne.symm h.2.2.1⟩

/-- Two embeddings in a reconstruction can be compared on the same card. -/
private theorem consistent (hm : Matched G H) (ha : IsMarker G A)
    (hs : 2 * A.card < Fintype.card V)
    {e f : Equiv.Perm V} (he : Agree G (H.comap e) A) (hf : Agree G (H.comap f) A) :
    ∀ a ∈ A, e a = f a := by
  have hc : (A.image e ∪ A.image f).card < (univ : Finset V).card := by
    rw [card_univ]
    exact lt_of_le_of_lt ((card_union_le _ _).trans
      ((Nat.add_le_add card_image_le card_image_le).trans (two_mul _).symm.le)) hs
  obtain ⟨v, _, hv⟩ := exists_mem_notMem_of_card_lt_card hc
  obtain ⟨g, hg, h⟩ := hm v
  have hh (p : Equiv.Perm V) (hp : Agree G (H.comap p) A) (hn : v ∉ A.image p)
      (a : V) (ha' : a ∈ A) : p a = g a := by
    have hn' (b : V) (hb : b ∈ A) : g.symm (p b) ≠ v := by
      rw [Ne, Equiv.symm_apply_eq, hg]
      exact fun heq => hn (mem_image.mpr ⟨b, hb, heq⟩)
    have hag : Agree G (G.comap (p.trans g.symm)) A := by
      intro b hb c hc
      have hh' := h _ (hn' _ hb) _ (hn' _ hc)
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hh'
      exact (hp b hb c hc).trans hh'
    exact g.symm_apply_eq.mp (ha _ hag a ha')
  intro a ha'
  exact (hh _ he (fun h => hv (mem_union_left _ h)) a ha').trans
    (hh _ hf (fun h => hv (mem_union_right _ h)) a ha').symm

/-- A two-element class detected away from the deleted point is the same
two-element class in the other graph under the deck matching. -/
private theorem identify (f : V → Equiv.Perm V) (hf : ∀ v, f v v = v)
    (hx : x ∉ A) (hy : y ∉ A) (hne : x ≠ y) (hs : A.card + 3 < Fintype.card V)
    (P : V → Prop) (hp : ∀ v ∉ A, ∀ z ≠ v, P (f v z) ↔ z = x ∨ z = y) :
    ∀ z, P z ↔ z = x ∨ z = y := by
  have hsingle (v : V) (hv : v = x ∨ v = y) {a b : V} (ha : P a) (hb : P b)
      (hav : a ≠ v) (hbv : b ≠ v) : a = b := by
    obtain ⟨i, rfl⟩ := (f v).surjective a
    obtain ⟨j, rfl⟩ := (f v).surjective b
    have hnv : v ∉ A := by rcases hv with rfl | rfl <;> assumption
    have hi : i ≠ v := by rintro rfl; exact hav (hf _)
    have hj : j ≠ v := by rintro rfl; exact hbv (hf _)
    have h1 := (hp v hnv i hi).mp ha
    have h2 := (hp v hnv j hj).mp hb
    congr 1
    rcases hv with rfl | rfl <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> grind
  obtain ⟨v, hv, h1, h2, _⟩ := off_three hs x y x
  have hm (z : V) (hz : z = x ∨ z = y) : P z := by
    have ha := (hp v hv x h1).mpr (Or.inl rfl)
    have hb := (hp v hv y h2).mpr (Or.inr rfl)
    by_contra hn
    exact hne ((f v).injective (hsingle z hz ha hb (by rintro rfl; contradiction)
      (by rintro rfl; contradiction)))
  refine fun z => ⟨fun hz => ?_, hm z⟩
  by_cases h : z = x
  · exact Or.inl h
  · exact Or.inr (hsingle x (Or.inl rfl) hz (hm y (Or.inr rfl)) h hne.symm)

private theorem matched_twins (hm : Matched G H) (ha : IsMarker G A)
    (ht : MarkedTwins G A x y) (hs : 2 * A.card + 3 < Fintype.card V) :
    Nonempty (G ≃g H) := by
  obtain ⟨hne, hx, hy, he, hu⟩ := ht
  have htwo := hm
  choose f hf h using htwo
  have hag (v : V) (hv : v ∉ A) : Agree G (H.comap (f v)) A := by
    intro a ha b hb
    exact (h v a (by rintro rfl; contradiction) b (by rintro rfl; contradiction)).symm
  have hc (v : V) (hv : v ∉ A) : ∀ a ∈ A, f v a = f x a :=
    consistent hm ha (by omega) (hag v hv) (hag x hx)
  let P (t : V) := t ∉ A.image (f x) ∧ ∀ a ∈ A, G.Adj a x ↔ H.Adj (f x a) t
  have hp (v : V) (hv : v ∉ A) (z : V) (hz : z ≠ v) : P (f v z) ↔ z = x ∨ z = y := by
    have hg : f v z ∈ A.image (f x) ↔ z ∈ A := by
      rw [← image_congr (hc v hv)]
      simp only [mem_image, Equiv.apply_eq_iff_eq, exists_eq_right]
    have hk (a : V) (hmem : a ∈ A) : H.Adj (f x a) (f v z) ↔ G.Adj a z := by
      rw [← hc v hv a hmem]
      exact h v _ (by rintro rfl; contradiction) z hz
    constructor
    · rintro ⟨h1, h2⟩
      exact hu z (mt hg.mpr h1)
        (signature_eq_iff.mpr fun a ha' => ((h2 _ ha').trans (hk _ ha')).symm)
    · rintro (rfl | rfl)
      · exact ⟨mt hg.mp hx, fun a ha' => (hk _ ha').symm⟩
      · exact ⟨mt hg.mp hy, fun a ha' => (he a).trans (hk _ ha').symm⟩
  have hP := identify f hf hx hy hne (by omega) P hp
  have pair (v : V) (hv : v ∉ A) (z : V) (hz : z ≠ v) (hm : z = x ∨ z = y) :
      f v z = x ∨ f v z = y := (hP _).mp ((hp v hv z hz).mpr hm)
  have he' (t : V) : H.Adj t x ↔ H.Adj t y := by
    obtain ⟨v, hv, h1, h2, h3⟩ := off_three (show A.card + 3 < Fintype.card V by omega) x y t
    obtain ⟨z, rfl⟩ := (f v).surjective t
    have hz : z ≠ v := by rintro rfl; exact h3 (hf _)
    have hh := (h v z hz x h1).trans ((he z).trans (h v z hz y h2).symm)
    have hd := (f v).injective.ne hne
    rcases pair v hv x h1 (Or.inl rfl) with hfx | hfx <;>
      rcases pair v hv y h2 (Or.inr rfl) with hfy | hfy <;>
      rw [hfx, hfy] at hh hd
    · contradiction
    · exact hh
    · exact hh.symm
    · contradiction
  have hfy : f x y = y := (pair x hx y hne.symm (Or.inr rfl)).resolve_left
    (fun h => hne ((f x).injective ((hf _).trans h.symm)))
  have last (z : V) (hz : z ≠ x) : H.Adj (f x z) (f x x) ↔ G.Adj z x := by
    rw [hf, he', ← hfy, h x z hz y hne.symm, ← he]
  refine ⟨⟨f x, ?_⟩⟩
  intro z t
  by_cases hz : z = x
  · subst z
    by_cases ht : t = x
    · subst t; simp
    rw [H.adj_comm, G.adj_comm]
    exact last t ht
  by_cases ht : t = x
  · subst t; exact last z hz
  · exact h x z hz t ht

/-- Only one signature class needs to be identified. No restriction is
placed on the coincidences among the other signatures. -/
theorem reconstructible_of_markedTwins (ha : IsMarker G A) (ht : MarkedTwins G A x y)
    (hs : 2 * A.card + 3 < Fintype.card V) : Reconstructible G := by
  intro U _ J h
  obtain ⟨e, hm⟩ := h.matched
  obtain ⟨i⟩ := matched_twins hm ha ht hs
  exact ⟨i.trans (SimpleGraph.Iso.comap e J)⟩

end TruthMines.Results.GraphReconstruction
