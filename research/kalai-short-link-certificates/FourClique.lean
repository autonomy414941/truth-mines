import Mathlib

open Finset

namespace KalaiFourClique

variable {V : Type*} [DecidableEq V]

theorem third_tet_subset_union {A B C : Finset V}
    (hC : C.card = 4)
    (hAB : (A ∩ B).card = 3)
    (hAC : (C ∩ A).card = 3)
    (hBC : (C ∩ B).card = 3)
    (hthin : ¬ A ∩ B ⊆ C) :
    C ⊆ A ∪ B := by
  intro x hx
  by_contra h
  have ha : x ∉ A := fun hx' => h (mem_union_left B hx')
  have hb : x ∉ B := fun hx' => h (mem_union_right A hx')
  have hcard : (C.erase x).card = 3 := by
    have := Finset.card_erase_add_one hx
    omega
  have eqA : C ∩ A = C.erase x := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨hyC,hyA⟩ := mem_inter.mp hy
      have hne : y ≠ x := fun he => ha (he ▸ hyA)
      exact mem_erase.mpr ⟨hne,hyC⟩
    · omega
  have eqB : C ∩ B = C.erase x := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨hyC,hyB⟩ := mem_inter.mp hy
      have hne : y ≠ x := fun he => hb (he ▸ hyB)
      exact mem_erase.mpr ⟨hne,hyC⟩
    · omega
  have hD : C.erase x = A ∩ B := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      exact mem_inter.mpr ⟨(mem_inter.mp (eqA ▸ hy)).2,(mem_inter.mp (eqB ▸ hy)).2⟩
    · omega
  exact hthin (hD ▸ Finset.erase_subset x C)

theorem four_clique_classification (T : Fin 4 → Finset V)
    (hcard : ∀ i, (T i).card = 4)
    (hinj : Function.Injective T)
    (hpair : ∀ i j, i ≠ j → (T i ∩ T j).card = 3)
    (hthin : ∀ i, i ≠ 0 → i ≠ 1 → ¬ T 0 ∩ T 1 ⊆ T i) :
    ∃ U : Finset V, U.card = 5 ∧ ∃ omitAt : Fin 4 → V,
      Function.Injective omitAt ∧ (∀ i, omitAt i ∈ U ∧ T i = U.erase (omitAt i)) := by
  let U := T 0 ∪ T 1
  have h3 : (T 0 ∩ T 1).card = 3 := hpair 0 1 (by decide)
  have h5 : U.card = 5 := by
    have he := Finset.card_union_add_card_inter (T 0) (T 1)
    have h0 := hcard 0
    have h1 := hcard 1
    change (T 0 ∪ T 1).card = 5
    omega
  have hs : ∀ i, T i ⊆ U := by
    intro i
    by_cases h0 : i = 0
    · simpa [h0,U] using (Finset.subset_union_left : T 0 ⊆ T 0 ∪ T 1)
    by_cases h1 : i = 1
    · simpa [h1,U] using (Finset.subset_union_right : T 1 ⊆ T 0 ∪ T 1)
    exact third_tet_subset_union (hcard i) h3 (hpair i 0 h0) (hpair i 1 h1) (hthin i h0 h1)
  have hdel (i : Fin 4) : ∃ u ∈ U, T i = U.erase u := by
    have hd := Finset.card_sdiff_add_card_eq_card (hs i)
    have h4 := hcard i
    have he : (U \ T i).card = 1 := by omega
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp he
    have hm : u ∈ U \ T i := by rw [hu]; simp
    refine ⟨u,(mem_sdiff.mp hm).1,?_⟩
    ext v
    constructor
    · intro hv
      have hne : v ≠ u := fun h => (mem_sdiff.mp hm).2 (h ▸ hv)
      exact mem_erase.mpr ⟨hne,hs i hv⟩
    · intro hv
      obtain ⟨hne,hvU⟩ := mem_erase.mp hv
      by_contra h
      have hx : v ∈ U \ T i := mem_sdiff.mpr ⟨hvU,h⟩
      rw [hu] at hx
      exact hne (mem_singleton.mp hx)
  choose omitAt ho hm using hdel
  refine ⟨U,h5,omitAt,?_,fun i => ⟨ho i,hm i⟩⟩
  intro i j hij
  exact hinj ((hm i).trans (hij ▸ (hm j).symm))

#print axioms four_clique_classification
end KalaiFourClique
