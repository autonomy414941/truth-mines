module

public import TruthMines.Results.ZetaMultiplicity.InvolutionCount

/-!
# Centralizers in the point stabilizer

If a subgroup contains a nonsplit torus part, each point stabilizer is
proper. A nontranslation in a stabilizer has a split centralizer contained
there, which embeds into the quotient by the translations.
-/

@[expose] public noncomputable section

open scoped MatrixGroups Classical
open Subgroup Finset

namespace TruthMines.ZetaMultiplicity

variable {G : Type} [Group G] [Finite G] {A V L : Subgroup G}

theorem product_card_le (ha : A ≤ L) (hv : V ≤ L) (hd : ∀ x ∈ A, x ∈ V → x = 1) :
    Nat.card V * Nat.card A ≤ Nat.card L := by
  let i : V × A → L := fun p => ⟨p.1.val * p.2.val, L.mul_mem (hv p.1.prop) (ha p.2.prop)⟩
  have hi : Function.Injective i := by
    rintro ⟨v,a⟩ ⟨w,b⟩ e
    replace e : v.val * a.val = w.val * b.val := congrArg Subtype.val e
    have he : w.val⁻¹ * v.val = b.val * a.val⁻¹ := by
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, ← e, mul_inv_cancel_right]
    have hn := hd _ (he.symm ▸ A.mul_mem b.prop (A.inv_mem a.prop)) (V.mul_mem (V.inv_mem w.prop) v.prop)
    obtain rfl : w = v := Subtype.ext (inv_mul_eq_one.mp hn)
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel e))
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective i hi

namespace Split

open TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H C D : Subgroup SL(2,F)} {g x : SL(2,F)}

theorem nonsplit_outside (hc : SemisimpleCentralizer H C) (hn : ¬ IsSplit C) {y : H}
    (hy : y ∈ bundle H C) (g : SL(2,F)) : MulAut.conj g y.val ∉ borel F := by
  intro hh
  obtain ⟨he,w,hw⟩ := mem_bundle.mp hy
  exact hn (hc.split_of_borel hw (fun e => he ((MulAut.conj w.val).injective
    (e.trans (map_one _).symm))) ((isConj_iff.mpr ⟨w.val,rfl⟩).symm.trans
      (isConj_iff.mpr ⟨g,rfl⟩)) hh)

theorem nonsplit_proper (hc : SemisimpleCentralizer H C) (hn : ¬ IsSplit C) (g : SL(2,F)) :
    pointStabilizer H g < H := by
  have hn' : 0 < #(bundle H C) := by
    have := hc.third
    have := Nat.card_pos (α := H)
    omega
  obtain ⟨y,hy⟩ := card_pos.mp hn'
  refine lt_of_le_of_ne (show pointStabilizer H g ≤ H from fun _ hw => hw.1) fun e => ?_
  have he : y.val ∈ pointStabilizer H g := e.symm ▸ y.prop
  exact nonsplit_outside hc hn hy g he.2

omit [Fintype F] in
theorem point_regular (hx : x ∈ pointStabilizer H g) (ht : x ∉ pointTranslations H g) :
    tr x ≠ 0 := by
  rw [← tr_conj g]
  obtain ⟨a,b,he⟩ := (show MulAut.conj g x ∈ borel F from hx.2)
  rw [← he]
  exact upper_regular a (fun h => ht ⟨hx.1,b,by rw [← h]; exact he⟩) b

theorem TwoTori.point_lower (h : TwoTori H C D) (hc : SemisimpleCentralizer H C)
    (hn : ¬ IsSplit C) (hd : SemisimpleCentralizer H D)
    (hx : x ∈ pointStabilizer H g) (ht : x ∉ pointTranslations H g) :
    Nat.card (pointTranslations H g) * Nat.card D ≤ Nat.card (pointStabilizer H g) := by
  have hr := point_regular hx ht
  let y : H := ⟨x,hx.1⟩
  have hy : y ∈ regularSet H := mem_regularSet.mpr hr
  rw [h.cover,mem_union] at hy
  have hs := hd.card_at (hy.resolve_left (fun e => nonsplit_outside hc hn e g hx.2))
  rw [hs]
  refine product_card_le ?_ point_le ?_
  · intro a ha
    refine ⟨ha.1,?_⟩
    exact cent_borel (show MulAut.conj g x ∈ borel F from hx.2)
      (by rw [tr_conj]; exact hr) (mem_cent.mpr ((mem_cent.mp ha.2).map (MulAut.conj g)))
  · intro a ha hv
    by_contra he
    have hz := tr_ne_of_comm hr (mem_cent.mp ha.2) he
    apply hz
    rw [← tr_conj g, tr_zero]
    exact involutions.square _ hv.2

end Split
end TruthMines.ZetaMultiplicity
