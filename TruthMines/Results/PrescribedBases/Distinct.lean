module

public import TruthMines.Results.PrescribedBases.Shifts

/-! # Elimination of repeated summands -/

@[expose] public section

open Finset TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open scoped Classical

namespace TruthMines.Results.PrescribedBases

variable {h n : ℕ}

private def permitted (A B : Finset (ZMod n)) (x : ZMod n) (y : Fin h → ZMod n) : Prop :=
  (∀ i, y i ∈ B) ∧ ∑ i, y i = x ∧ ∀ i j, i ≠ j → y i = y j → y i ∈ A

private theorem improve {A B : Finset (ZMod n)} {x : ZMod n} (hr : Replacements h A B)
    {y : Fin h → ZMod n} (hy : permitted A B x y)
    {i j : Fin h} (hij : i ≠ j) (he : y i = y j) :
    ∃ z : Fin h → ZMod n, permitted A B x z ∧ (outputs y).card < (outputs z).card := by
  have hc : (outputs y).card ≤ h := (card_outputs_le _).trans_eq (Fintype.card_fin _)
  obtain ⟨u,hu,v,hv,ha,hb,hne,hs⟩ := hr _ (hy.2.2 i j hij he) _ hc
  let z (l : Fin h) := if l = i then u else if l = j then v else y l
  have hi : z i = u := by simp [z]
  have hj : z j = v := by simp [z, hij.symm]
  have hu' (l) : y l ≠ u := fun h => ha (mem_outputs.mpr ⟨l,h⟩)
  have hv' (l) : y l ≠ v := fun h => hb (mem_outputs.mpr ⟨l,h⟩)
  refine ⟨z, ⟨?_,?_,?_⟩,?_⟩
  · intro l
    unfold z
    split_ifs <;> first | exact hu | exact hv | exact hy.1 _
  · have h (l : Fin h) : z l = y l + (if l = i then u - y i else 0) +
        (if l = j then v - y j else 0) := by
      by_cases hl : l = i
      · subst l; simp [hi, hij]
      by_cases hl' : l = j
      · subst l; simp [hj, hij.symm]
      simp [z, hl, hl']
    simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true, hy.2.1]
    rw [← he]
    linear_combination hs
  · intro l m hlm hl
    have hu₁ := hu' l
    have hu₂ := hu' m
    have hv₁ := hv' l
    have hv₂ := hv' m
    have hh := hy.2.2 l m hlm
    unfold z at hl ⊢
    split_ifs at hl ⊢ <;> grind
  · have hm : y i ∈ outputs y := mem_outputs.mpr ⟨i,rfl⟩
    have hsub : insert u (insert v ((outputs y).erase (y i))) ⊆ outputs z := by
      intro a h
      rcases mem_insert.mp h with rfl | h
      · exact mem_outputs.mpr ⟨i,hi⟩
      rcases mem_insert.mp h with rfl | h
      · exact mem_outputs.mpr ⟨j,hj⟩
      obtain ⟨hn,h⟩ := mem_erase.mp h
      obtain ⟨l,rfl⟩ := mem_outputs.mp h
      have hl : l ≠ i := fun h => hn (congrArg y h)
      have hl' : l ≠ j := fun h => hn ((congrArg y h).trans he.symm)
      exact mem_outputs.mpr ⟨l,by simp [z,hl,hl']⟩
    apply lt_of_lt_of_le _ (card_le_card hsub)
    rw [card_insert_of_notMem (by simp [hne, ha]), card_insert_of_notMem (by simp [hb]),
      card_erase_add_one hm]
    omega

theorem make_distinct [NeZero n] {A B : Finset (ZMod n)} (hs : A ⊆ B)
    (hr : Replacements h A B) (ha : IsBasis h A) : Restricted h B := by
  intro x
  let U := univ.filter (permitted A B x (h := h))
  have hu : U.Nonempty := by
    obtain ⟨y,hy,he⟩ := ha x
    exact ⟨y, mem_filter.mpr ⟨mem_univ _, fun i => hs (hy i), he, fun i _ _ _ => hy i⟩⟩
  obtain ⟨y,hy,hmax⟩ := exists_max_image U (fun y => (outputs y).card) hu
  have hh := (mem_filter.mp hy).2
  have hi : Function.Injective y := by
    intro i j he
    by_contra hn
    obtain ⟨z,hz,hlt⟩ := improve hr hh hn he
    exact hlt.not_ge (hmax z (mem_filter.mpr ⟨mem_univ _,hz⟩))
  exact ⟨⟨y,hi⟩,hh.1,hh.2.1⟩

end TruthMines.Results.PrescribedBases
