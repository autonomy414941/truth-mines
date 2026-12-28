module

public import TruthMines.Results.ZetaMultiplicity.SemisimpleCentralizers

/-!
# At most two conjugacy classes of semisimple centralizers

Each class accounts for at least one third of the whole subgroup.
A self-normalizing centralizer accounts for at least two thirds.
-/

@[expose] public noncomputable section

open scoped MatrixGroups Classical
open Finset Subgroup

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H C D : Subgroup SL(2,F)}

def regularSet (H : Subgroup SL(2,F)) : Finset H :=
  univ.filter fun y : H => tr y.val ≠ 0

omit [CharP F 2] in
theorem mem_regularSet {x : H} : x ∈ regularSet H ↔ tr x.val ≠ 0 := by
  simp [regularSet]

theorem regularSet_lt (H : Subgroup SL(2,F)) : #(regularSet H) < Nat.card H := by
  rw [Nat.card_eq_fintype_card, ← card_univ]
  exact card_lt_card ⟨subset_univ _, fun h =>
    ne_one_of_tr (mem_regularSet.mp (h (mem_univ (1 : H)))) rfl⟩

namespace SemisimpleCentralizer

theorem subset (h : SemisimpleCentralizer H C) : bundle H C ⊆ regularSet H := by
  intro y hy
  obtain ⟨hn,w,hh⟩ := mem_bundle.mp hy
  have ht := h.regular hh (fun e => hn ((MulAut.conj w.val).injective (e.trans (map_one _).symm)))
  rwa [mem_regularSet, ← tr_conj w.val]

theorem self {x : H} (hx : x ∈ regularSet H) :
    x ∈ bundle H (H ⊓ cent x.val) :=
  mem_bundle.mpr ⟨ne_one_of_tr (mem_regularSet.mp hx), 1, by
    simp [mem_cent, Commute.refl, x.prop]⟩

theorem at_element (h : SemisimpleCentralizer H C) {x : H} (hx : x ∈ bundle H C) :
    ∃ g : H, ∀ y, MulAut.conj g.val y ∈ C ↔ y ∈ H ⊓ cent x.val := by
  obtain ⟨hn,g,hg⟩ := mem_bundle.mp hx
  exact ⟨g,h.transport g.prop hn hg⟩

theorem card_at (h : SemisimpleCentralizer H C) {x : H} (hx : x ∈ bundle H C) :
    Nat.card C = Nat.card ↥(H ⊓ cent x.val) := by
  obtain ⟨g,hg⟩ := h.at_element hx
  have he : H ⊓ cent x.val = C.comap (MulAut.conj g.val).toMonoidHom :=
    Subgroup.ext fun y => (hg y).symm
  let f := (MulAut.conj g.val).toMonoidHom
  have hf : Function.Injective f := (MulAut.conj g.val).injective
  have hs : Function.Surjective f := (MulAut.conj g.val).surjective
  rw [he, ← card_map_of_injective (K := C.comap f) hf, map_comap_eq_self_of_surjective hs]

theorem bundle_at (h : SemisimpleCentralizer H C) {x : H} (hx : x ∈ bundle H C) :
    bundle H C = bundle H (H ⊓ cent x.val) := by
  obtain ⟨g,hg⟩ := h.at_element hx
  ext y
  rw [mem_bundle, mem_bundle]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨w,hw⟩
    refine ⟨g⁻¹*w, (hg _).mp ?_⟩
    simpa [MulAut.conj_apply, mul_assoc] using hw
  · rintro ⟨w,hw⟩
    exact ⟨g*w, by rw [Subgroup.coe_mul, map_mul, MulAut.mul_apply]; exact (hg _).mpr hw⟩

theorem separate (h : SemisimpleCentralizer H C) (k : SemisimpleCentralizer H D)
    (hne : bundle H C ≠ bundle H D) : Disjoint (bundle H C) (bundle H D) :=
  Finset.disjoint_left.mpr fun _ hx hy => hne ((h.bundle_at hx).trans (k.bundle_at hy).symm)

theorem count (h : SemisimpleCentralizer H C) :
    Nat.card (reducer H C) * #(bundle H C) + Nat.card H = Nat.card H * Nat.card C := by
  have he := bundle_sum (fun _ => 1) (fun _ _ _ => rfl) h.le h.disjoint
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, ← Nat.card_eq_fintype_card] at he
  rw [mul_sub, mul_one, eq_sub_iff_add_eq] at he
  exact_mod_cast he

theorem third (h : SemisimpleCentralizer H C) :
    Nat.card H ≤ 3 * #(bundle H C) := by
  have hh := h.count
  have hl := h.card_ge
  have he : Nat.card (reducer H C) * #(bundle H C) ≤
      2 * Nat.card C * #(bundle H C) :=
    Nat.mul_le_mul_right _ (by rcases h.reducer_card with e|e <;> omega)
  by_contra! hne
  have h1 := Nat.mul_lt_mul_of_pos_right hne (show 0 < Nat.card C by omega)
  have h2 := Nat.mul_le_mul_left (Nat.card H) hl
  nlinarith

theorem two_thirds (h : SemisimpleCentralizer H C)
    (he : Nat.card (reducer H C) = Nat.card C) :
    2 * Nat.card H ≤ 3 * #(bundle H C) := by
  have hh := h.count
  rw [he] at hh
  have hl := h.card_ge
  by_contra! hne
  have h1 := Nat.mul_lt_mul_of_pos_right hne (show 0 < Nat.card C by omega)
  have h2 := Nat.mul_le_mul_left (Nat.card H) hl
  nlinarith

theorem double_of_two (h : SemisimpleCentralizer H C) (k : SemisimpleCentralizer H D)
    (hs : Disjoint (bundle H C) (bundle H D)) :
    Nat.card (reducer H C) = 2 * Nat.card C := by
  refine h.reducer_card.resolve_left fun he => ?_
  have hb := lt_of_le_of_lt (card_le_card (union_subset h.subset k.subset)) (regularSet_lt H)
  rw [card_union_of_disjoint hs] at hb
  have := h.two_thirds he
  have := k.third
  omega

theorem cover_of_two (h : SemisimpleCentralizer H C) (k : SemisimpleCentralizer H D)
    (hs : Disjoint (bundle H C) (bundle H D)) :
    regularSet H = bundle H C ∪ bundle H D := by
  apply Subset.antisymm _ (union_subset h.subset k.subset)
  intro x hx
  by_contra hm
  let A := H ⊓ cent x.val
  have ha : SemisimpleCentralizer H A := ⟨x.val,x.prop,mem_regularSet.mp hx,rfl⟩
  have hxa : x ∈ bundle H A := self hx
  have hc := ha.separate h (fun e => hm (mem_union_left _ (e ▸ hxa)))
  have hd := ha.separate k (fun e => hm (mem_union_right _ (e ▸ hxa)))
  have hb := lt_of_le_of_lt (card_le_card (union_subset ha.subset
    (union_subset h.subset k.subset))) (regularSet_lt H)
  rw [card_union_of_disjoint (disjoint_union_right.mpr ⟨hc,hd⟩),
    card_union_of_disjoint hs] at hb
  have := ha.third
  have := h.third
  have := k.third
  omega

end SemisimpleCentralizer

end TruthMines.ZetaMultiplicity.Split
