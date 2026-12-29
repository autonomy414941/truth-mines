module

public import TruthMines.Results.ZetaMultiplicity.TwoTori
public import TruthMines.Results.ZetaMultiplicity.StronglyReal
import all TruthMines.Results.ZetaMultiplicity.StronglyReal

/-!
# Centralizer averages and the involution correction

For a real class function, the average over an arbitrary subgroup can be
read off from two torus averages, the value at one and the value on the
unique nontrivial involution class.
-/

@[expose] public noncomputable section

open scoped MatrixGroups Classical
open Finset

namespace TruthMines.ZetaMultiplicity.Split

open TruthMines.ZetaMultiplicity.Odd

variable {F : Type} [Field F] [Fintype F] [CharP F 2]
    {H C D : Subgroup SL(2,F)}

def invSet (H : Subgroup SL(2,F)) : Finset H :=
  univ.filter fun y : H => y.val ≠ 1 ∧ y.val * y.val = 1

abbrev invCount (H : Subgroup SL(2,F)) : ℕ := #(invSet H)

omit [CharP F 2] in
theorem mem_invSet {y : H} :
    y ∈ invSet H ↔ y.val ≠ 1 ∧ y.val * y.val = 1 := by
  simp [invSet]

theorem class_partition (H : Subgroup SL(2,F)) (f : SL(2,F) → ℝ)
    (hf : ∀ ⦃x y⦄, IsConj x y → f x = f y) :
    (Nat.card H : ℝ) * classMean f H = f 1 +
      (invCount H : ℝ) * f (upper 1 1) + ∑ y ∈ regularSet H, f y.val := by
  have he : univ.erase (1 : H) = invSet H ∪ regularSet H := by
    ext y
    rw [mem_erase, mem_union, mem_invSet, mem_regularSet]
    have hne : y = 1 ↔ y.val = 1 := ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
    simp only [mem_univ, and_true, ne_eq, hne, tr_zero]
    by_cases h : y.val = 1
    · simp [h]
    · simp [h, or_not]
  have hd : Disjoint (invSet H) (regularSet H) :=
    disjoint_left.mpr fun y hy hz => mem_regularSet.mp hz
      ((tr_zero _).mpr (mem_invSet.mp hy).2)
  have hc : ∑ y ∈ invSet H, f y.val = (invCount H : ℝ) * f (upper 1 1) := by
    rw [invCount, ← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro y hy
    exact (hf (single (mem_invSet.mp hy).1 (mem_invSet.mp hy).2)).symm
  rw [mul_classMean, ← add_sum_erase _ _ (mem_univ (1 : H)), he, sum_union hd, hc,
    Subgroup.coe_one, add_assoc]

theorem partition_size (H : Subgroup SL(2,F)) :
    Nat.card H = 1 + invCount H + #(regularSet H) := by
  have e := class_partition H (fun _ => 1) (fun _ _ _ => rfl)
  rw [mul_classMean] at e
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ, ← Nat.card_eq_fintype_card] at e
  exact_mod_cast e

theorem TwoTori.size (h : TwoTori H C D) :
    (Nat.card H : ℝ) * (1 / (Nat.card C : ℝ) + 1 / Nat.card D) =
      2 * (1 + (invCount H : ℝ)) := by
  have hc : 0 < (Nat.card C : ℝ) := by exact_mod_cast (Nat.card_pos (α := C))
  have hd : 0 < (Nat.card D : ℝ) := by exact_mod_cast (Nat.card_pos (α := D))
  have e := h.formula (fun _ => 1) (fun _ _ _ => rfl)
  simp only [offIdentity, classMean, sum_const, nsmul_eq_mul, mul_one, card_univ,
    ← Nat.card_eq_fintype_card, div_self (ne_of_gt hc), div_self (ne_of_gt hd)] at e
  have hs : (Nat.card H : ℝ) = 1 + (invCount H : ℝ) + #(regularSet H) :=
    by exact_mod_cast partition_size H
  linear_combination e + 2 * hs

theorem TwoTori.mean (h : TwoTori H C D) (f : SL(2,F) → ℝ)
    (hf : ∀ ⦃x y⦄, IsConj x y → f x = f y) :
    2 * (Nat.card H : ℝ) * classMean f H =
      (Nat.card H : ℝ) * (classMean f C + classMean f D) +
        2 * (invCount H : ℝ) * (f (upper 1 1) - f 1) := by
  have e := h.formula f hf
  unfold offIdentity at e
  linear_combination 2 * class_partition H f hf + e - f 1 * h.size

theorem translation_value (f : SL(2,F) → ℝ) (hf : ∀ ⦃x y⦄, IsConj x y → f x = f y) :
    (Fintype.card F : ℝ) * classMean f (translations F) =
      f 1 + (Nat.card (torus F) : ℝ) * f (upper 1 1) := by
  have he : regularSet (translations F) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro y hy
    exact mem_regularSet.mp hy ((tr_zero _).mpr (involutions.square y.val y.prop))
  have hc := partition_size (translations F)
  rw [he, card_empty, card_translations] at hc
  have ht : invCount (translations F) = Nat.card (torus F) := by rw [card_torus]; have := card_field F; omega
  have e := class_partition (translations F) f hf
  rwa [he, sum_empty, add_zero, card_translations, ht] at e

theorem TwoTori.weighted (h : TwoTori H C D) (f : SL(2,F) → ℝ)
    (hf : ∀ ⦃x y⦄, IsConj x y → f x = f y) (w : ℝ)
    (hw : (Nat.card (torus F) : ℝ) * w = f 1 - classMean f (translations F)) :
    2 * (Nat.card H : ℝ) * classMean f H =
      (Nat.card H : ℝ) * (classMean f C + classMean f D) -
        2 * (invCount H : ℝ) * (Fintype.card F : ℝ) * w := by
  have hq : (Fintype.card F : ℝ) = (Nat.card (torus F) : ℝ) + 1 := by
    rw [card_torus]
    exact_mod_cast card_field F
  have ht : (0 : ℝ) < Nat.card (torus F) := by exact_mod_cast (Nat.card_pos (α := torus F))
  have he : f (upper 1 1) - f 1 = -(Fintype.card F : ℝ) * w := by
    apply mul_left_cancel₀ (ne_of_gt ht)
    linear_combination -translation_value f hf + (Fintype.card F : ℝ) * hw + f 1 * hq
  rw [h.mean f hf, he]
  ring

end TruthMines.ZetaMultiplicity.Split
