module

public import TruthMines.Results.ZetaMultiplicity.Diagonal
public import TruthMines.Results.ZetaMultiplicity.AbelianRestriction

/-!
# The ambient torus of a nonsplit part

Use the full group in the two-torus formula. Counting involutions
determines the order of the torus complementary to the diagonal one.
-/

@[expose] public noncomputable section

open scoped MatrixGroups Classical
open Finset

namespace TruthMines.ZetaMultiplicity.Split

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H C N : Subgroup SL(2,F)}

theorem invCount_top (F : Type) [Field F] [Fintype F] [CharP F 2] :
    1 + invCount (⊤ : Subgroup SL(2,F)) = Fintype.card F * Fintype.card F := by
  let G := (⊤ : Subgroup SL(2,F))
  let s := univ.filter (fun y : G => y.val * y.val = 1)
  have he : s = insert 1 (invSet G) := by
    ext x
    have hh : x = 1 ↔ x.val = 1 := ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩
    simp only [s,mem_filter,mem_univ,true_and,mem_insert,mem_invSet,hh]
    by_cases h : x.val = 1 <;> simp [h]
  have h₁ : (1 : G) ∉ invSet G := fun h => (mem_invSet.mp h).1 rfl
  have ec : {y : G // y.val * y.val = 1} ≃ {y : SL(2,F) // y*y = 1} :=
    { toFun := fun y => ⟨y.val.val,y.prop⟩
      invFun := fun y => ⟨⟨y.val,Subgroup.mem_top _⟩,y.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← card_square_one, ← Fintype.card_congr ec, Fintype.card_subtype,
    show univ.filter (fun y : G => y.val * y.val = 1) = _ from he,
    card_insert_of_notMem h₁, add_comm]

omit [Fintype F] in
theorem SemisimpleCentralizer.abelian (h : SemisimpleCentralizer H C) : IsMulCommutative C := by
  obtain ⟨x, _, ht, rfl⟩ := h
  exact ⟨⟨fun a b => Subtype.ext (comm_trans ht (mem_cent.mp a.prop.2) (mem_cent.mp b.prop.2))⟩⟩

omit [CharP F 2] in
theorem card_top_real (F : Type) [Field F] [Fintype F] :
    (Nat.card ↥(⊤ : Subgroup SL(2,F)) : ℝ) =
      Fintype.card F * ((Fintype.card F : ℝ) - 1) * (Fintype.card F + 1 : ℝ) := by
  rw [Subgroup.card_top, card_SL₂]
  push_cast [Nat.cast_sub (show 1 ≤ Fintype.card F from Fintype.card_pos)]
  rfl

theorem invCount_top_real (F : Type) [Field F] [Fintype F] [CharP F 2] :
    (1 : ℝ) + invCount (⊤ : Subgroup SL(2,F)) = (Fintype.card F : ℝ) * Fintype.card F := by
  exact_mod_cast invCount_top F

theorem TwoTori.card_other (h : TwoTori ⊤ N (torus F)) :
    Nat.card N = Fintype.card F + 1 := by
  have hs := h.size
  rw [card_top_real, invCount_top_real, card_torus, Fintype.card_units,
    Nat.cast_sub (show 1 ≤ Fintype.card F from Fintype.card_pos), Nat.cast_one] at hs
  have hq : (1 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.one_lt_card
  have ht := sub_pos.mpr hq
  have hn : (0 : ℝ) < Nat.card N := by exact_mod_cast Nat.card_pos
  field_simp at hs
  have he : (Nat.card N : ℝ) = Fintype.card F + (1 : ℝ) := by
    apply mul_left_cancel₀ (ne_of_gt ht)
    linear_combination -hs
  exact_mod_cast he

theorem nonsplit_extension (hq : 2 < Fintype.card F) (h : TorusPart H C)
    (hn : ¬IsSplit C) :
    ∃ N, C ≤ N ∧ SemisimpleCentralizer ⊤ N ∧ TwoTori ⊤ N (torus F) := by
  obtain ⟨x,hx,ht,rfl⟩ := h.resolve_left (fun e => hn (e.symm ▸ split_bot))
  have hs : SemisimpleCentralizer ⊤ (cent x) :=
    ⟨x,Subgroup.mem_top _,ht,(top_inf_eq _).symm⟩
  have hu : ¬IsSplit (cent x) := by
    rintro ⟨g,hg⟩
    exact hn ⟨g,(Subgroup.map_mono inf_le_right).trans hg⟩
  have hd : IsSplit (torus F) := by
    refine ⟨1,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    simpa using hy
  exact ⟨_,inf_le_right,hs,twoTori_of_disjoint hs (diagonal_part hq)
    (hs.separate_split hu hd)⟩

end TruthMines.ZetaMultiplicity.Split
