module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Union

/-! # Finite cells of a relation that is an equivalence on the carrier -/

@[expose] public section

namespace TruthMines.FewDistances.ThreeDistance64

/-- The carrier-restricted equivalence laws, so no relation outside the
finite configuration is needed. -/
structure EquivalenceOnFinset {α : Type*} (S : Finset α) (R : α → α → Prop) : Prop where
  refl_mem : ∀ x ∈ S, R x x
  symm_mem : ∀ x ∈ S, ∀ y ∈ S, R x y → R y x
  trans_mem : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, R x y → R y z → R x z

noncomputable def carrierCell {α : Type*} (S : Finset α) (R : α → α → Prop) (x : α) :
    Finset α := by
  classical
  exact S.filter (R x)

noncomputable def carrierCells {α : Type*} (S : Finset α) (R : α → α → Prop) :
    Finset (Finset α) := by
  classical
  exact S.image (carrierCell S R)

@[simp] theorem mem_carrierCell {α : Type*} {S : Finset α} {R : α → α → Prop} {x y : α} :
    y ∈ carrierCell S R x ↔ y ∈ S ∧ R x y := by
  classical
  exact Finset.mem_filter

theorem mem_carrierCells {α : Type*} {S : Finset α} {R : α → α → Prop} {H : Finset α} :
    H ∈ carrierCells S R ↔ ∃ x ∈ S, carrierCell S R x = H := by
  classical
  exact Finset.mem_image

theorem carrierCell_eq_of_related {α : Type*} {S : Finset α} {R : α → α → Prop}
    (h : EquivalenceOnFinset S R) {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hxy : R x y) :
    carrierCell S R x = carrierCell S R y := by
  ext z
  simp only [mem_carrierCell]
  exact ⟨fun ⟨hz, hxz⟩ => ⟨hz, h.trans_mem y hy x hx z hz (h.symm_mem x hx y hy hxy) hxz⟩,
    fun ⟨hz, hyz⟩ => ⟨hz, h.trans_mem x hx y hy z hz hxy hyz⟩⟩

theorem carrierCell_subset {α : Type*} {S : Finset α} {R : α → α → Prop}
    {H : Finset α} (hH : H ∈ carrierCells S R) : H ⊆ S := by
  obtain ⟨z, _, rfl⟩ := mem_carrierCells.mp hH
  exact fun _ hx => (mem_carrierCell.mp hx).1

theorem carrierCell_same_rel {α : Type*} {S : Finset α} {R : α → α → Prop}
    (h : EquivalenceOnFinset S R) {H : Finset α} (hH : H ∈ carrierCells S R)
    {x y : α} (hx : x ∈ H) (hy : y ∈ H) : R x y := by
  obtain ⟨z, hz, rfl⟩ := mem_carrierCells.mp hH
  obtain ⟨hx, hzx⟩ := mem_carrierCell.mp hx
  obtain ⟨hy, hzy⟩ := mem_carrierCell.mp hy
  exact h.trans_mem x hx z hz y hy (h.symm_mem z hz x hx hzx) hzy

theorem carrierCell_different_not_rel {α : Type*} {S : Finset α} {R : α → α → Prop}
    (h : EquivalenceOnFinset S R) {H K : Finset α} (hH : H ∈ carrierCells S R)
    (hK : K ∈ carrierCells S R) (hne : H ≠ K) {x y : α} (hx : x ∈ H) (hy : y ∈ K) :
    ¬ R x y := by
  obtain ⟨a, ha, rfl⟩ := mem_carrierCells.mp hH
  obtain ⟨b, hb, rfl⟩ := mem_carrierCells.mp hK
  obtain ⟨hx,hax⟩ := mem_carrierCell.mp hx
  obtain ⟨hy,hby⟩ := mem_carrierCell.mp hy
  intro hxy
  have hay : R a y := h.trans_mem a ha x hx y hy hax hxy
  have hab : R a b := h.trans_mem a ha y hy b hb hay (h.symm_mem b hb y hy hby)
  exact hne (carrierCell_eq_of_related h ha hb hab)

theorem carrierCells_pairwiseDisjoint {α : Type*} {S : Finset α} {R : α → α → Prop}
    (h : EquivalenceOnFinset S R) :
    (↑(carrierCells S R) : Set (Finset α)).PairwiseDisjoint id := by
  classical
  intro H hH K hK hne
  refine Finset.disjoint_left.mpr (fun _ hxH hxK => ?_)
  exact carrierCell_different_not_rel h hH hK hne hxH hxK
    (h.refl_mem _ (carrierCell_subset hH hxH))

theorem carrierCells_biUnion {α : Type*} [DecidableEq α] {S : Finset α} {R : α → α → Prop}
    (h : EquivalenceOnFinset S R) : (carrierCells S R).biUnion id = S := by
  ext x
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨H, hH, hx⟩
    exact carrierCell_subset hH hx
  · intro hx
    exact ⟨carrierCell S R x, mem_carrierCells.mpr ⟨x, hx, rfl⟩,
      mem_carrierCell.mpr ⟨hx, h.refl_mem x hx⟩⟩

theorem carrierCells_sum_card {α : Type*} {S : Finset α} {R : α → α → Prop}
    (h : EquivalenceOnFinset S R) : (∑ H ∈ carrierCells S R, H.card) = S.card := by
  classical
  have hc := Finset.card_biUnion (carrierCells_pairwiseDisjoint h)
  rw [carrierCells_biUnion h] at hc
  simpa only [id_eq] using hc.symm

end TruthMines.FewDistances.ThreeDistance64
