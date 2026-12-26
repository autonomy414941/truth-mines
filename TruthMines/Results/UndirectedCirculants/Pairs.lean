module

public import TruthMines.Results.UndirectedCirculants.Statement
public import TruthMines.Results.CirculantBases.Circulants
public import TruthMines.Results.FixedOrderBases.Limit
public import TruthMines.Results.FixedOrderBases.Quiet


/-! # Pairing opposite jumps and accounting for fixed points of negation -/

@[expose] public section

open Finset TruthMines.Results.CirculantBases TruthMines.Results.FixedOrderBases TruthMines.Results.CyclicTripleBasis
open Filter
open scoped Classical

namespace TruthMines.Results.UndirectedCirculants

variable {n : ℕ} [NeZero n]

def firstHalf (S : Finset (ZMod n)) := S.filter fun x => x.val ≤ (-x).val

lemma antipode {x : ZMod n} (hx : -x = x) : x = 0 ∨ x = ((n/2 : ℕ) : ZMod n) := by
  rcases (ZMod.neg_eq_self_iff x).mp hx with rfl | h
  · exact .inl rfl
  · right
    rw [show n/2 = x.val by omega, ZMod.natCast_zmod_val]

omit [NeZero n] in
theorem half_union (S : Finset (ZMod n)) (hs : ∀ x ∈ S, -x ∈ S) :
    firstHalf S ∪ (firstHalf S).image Neg.neg = S := by
  ext x
  rw [mem_union, mem_image]
  constructor
  · rintro (h | ⟨y,hy,rfl⟩)
    · exact (mem_filter.mp h).1
    · exact hs _ (mem_filter.mp hy).1
  · intro hx
    rcases le_total x.val (-x).val with h | h
    · exact .inl (mem_filter.mpr ⟨hx, h⟩)
    · exact .inr ⟨-x, mem_filter.mpr ⟨hs _ hx, by simpa only [neg_neg] using h⟩, neg_neg _⟩

lemma fixed_inter (S : Finset (ZMod n)) {x : ZMod n}
    (hx : x ∈ firstHalf S ∩ (firstHalf S).image Neg.neg) : -x = x := by
  obtain ⟨hu,hv⟩ := mem_inter.mp hx
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv
  apply ZMod.val_injective
  rw [neg_neg]
  refine le_antisymm (mem_filter.mp hy).2 ?_
  simpa only [neg_neg] using (mem_filter.mp hu).2

lemma half_size (S : Finset (ZMod n)) (hs : ∀ x ∈ S, -x ∈ S) :
    2 * (firstHalf S).card ≤ S.card + 2 := by
  have he := card_union_add_card_inter (firstHalf S) ((firstHalf S).image Neg.neg)
  rw [half_union S hs, card_image_of_injective _ neg_injective] at he
  have h : firstHalf S ∩ (firstHalf S).image Neg.neg ⊆ {0, ((n/2 : ℕ) : ZMod n)} := by
    intro x hx
    simpa only [mem_insert, mem_singleton] using antipode (fixed_inter S hx)
  have := (card_le_card h).trans card_le_two
  omega

theorem representatives (S : Finset (ZMod n)) (hs : ∀ x ∈ S, -x ∈ S) :
    ∃ (t : ℕ) (a : Fin t → ZMod n), 2*t ≤ S.card + 2 ∧
      ∀ x ∈ S, ∃ (i : Fin t) (u : Fin 2), x = (sign u : ZMod n) * a i := by
  let e := (equivFin (firstHalf S)).symm
  refine ⟨_, fun i => (e i).val, half_size S hs, ?_⟩
  intro x hx
  rw [← half_union S hs] at hx
  rcases mem_union.mp hx with h | h
  · exact ⟨e.symm ⟨x,h⟩, 0, by simp [sign]⟩
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact ⟨e.symm ⟨y,hy⟩, 1, by simp [sign]⟩

end TruthMines.Results.UndirectedCirculants
