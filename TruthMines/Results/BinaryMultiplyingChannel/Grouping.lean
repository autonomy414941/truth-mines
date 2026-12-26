module

public import TruthMines.Results.BinaryMultiplyingChannel.Rearrange

/-!
# Grouping symbols with one marked position

A template consists of `k` groups of size `d` with exactly one mark each,
followed by `l` unmarked symbols. Its source is a product of the group
sources and individual unmarked sources. The receivers need not know the
positions inside the groups.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {Ω X Y : Type} {n k d l : ℕ}

def oneMark (F : Ω → Prop) (d : ℕ) (w : Word Ω d) : Prop := weight (F ∘ w) = 1

def unmarked (F : Ω → Prop) (w : Ω) : Prop := ¬ F w

theorem weight_sum {I : Type} [Fintype I] (p : I → Prop) :
    weight p = ∑ i, if p i then 1 else (0 : ℕ) := by
  simp [weight, Fintype.card_subtype]

namespace Grouping

private abbrev Places (k d l : ℕ) := (Fin k × Fin d) ⊕ Fin l

private def layout (k d l : ℕ) (b : Places k d l → Prop) : Prop :=
  (∀ i, weight (fun j ↦ b (.inl (i, j))) = 1) ∧ (∀ t, ¬b (.inr t))

private theorem exists_layout (k l : ℕ) (hd : 0 < d) : ∃ b, layout k d l b := by
  refine ⟨Sum.elim (fun z ↦ z.2 = (⟨0, hd⟩ : Fin d)) (fun _ ↦ False), ?_, by simp⟩
  intro i
  rw [weight_sum, sum_eq_single (⟨0, hd⟩ : Fin d)]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

private theorem fixed_weight (b : Places k d l → Prop) (h : layout k d l b) :
    weight b = k := by
  rw [weight_sum, Fintype.sum_sum_type, Fintype.sum_prod_type]
  have hh (i : Fin k) : ∑ j, (if b (.inl (i, j)) then 1 else (0 : ℕ)) = 1 := by
    simpa only [weight_sum] using h.1 i
  simp [hh, h.2]

private def toProduct (F : Ω → Prop) (k d l : ℕ) :
    {w // template F (layout k d l) w} ≃
      Word (Subtype (oneMark F d)) k × Word (Subtype (unmarked F)) l where
  toFun w := (fun i ↦ ⟨fun j ↦ w.val (.inl (i, j)), w.property.1 i⟩,
    fun t ↦ ⟨w.val (.inr t), w.property.2 t⟩)
  invFun z := ⟨Sum.elim (fun a ↦ (z.1 a.1).val a.2) (fun t ↦ (z.2 t).val),
    fun i ↦ (z.1 i).property, fun t ↦ (z.2 t).property⟩
  left_inv w := by ext (⟨_, _⟩ | _) <;> rfl
  right_inv _ := rfl

private theorem same_product (F : Ω → Prop) (k d l : ℕ) (x : Ω → X) :
    Same (toProduct F k d l) (branch (template F (layout k d l)) (atIndices _ x))
      (Prod.map (block k (branch (oneMark F d) (block d x)))
        (block l (branch (unmarked F) x))) := by
  intro v w
  simp [branch, block, atIndices, Prod.map, funext_iff, Sum.forall, Prod.forall]
  rfl

variable [Fintype Ω] [Fintype X] [Fintype Y] {x : Ω → X} {y : Ω → Y} {F : Ω → Prop}

private theorem layout_bound [Nonempty (Subtype (oneMark F d))] [Nonempty (Subtype (unmarked F))]
    (h : Joint x y) (k l : ℕ) {r s : ℝ}
    (hr : r ≤ credit (branch (oneMark F d) (block d x)) (branch (oneMark F d) (block d y)))
    (hs : s ≤ credit (branch (unmarked F) x) (branch (unmarked F) y)) :
    k * r + l * s ≤ credit (branch (template F (layout k d l)) (atIndices _ x))
      (branch (template F (layout k d l)) (atIndices _ y)) := by
  have hg := (h.block_joint d).restrict (oneMark F d)
  have he := h.restrict (unmarked F)
  rw [← credit_congr (toProduct F k d l).symm (same_product F k d l x).symm
    (same_product F k d l y).symm]
  refine le_trans (add_le_add ?_ ?_) ((hg.block_joint k).product_credit (he.block_joint l))
  · exact (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg k)).trans (hg.repeat_credit k)
  · exact (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg l)).trans (he.repeat_credit l)

theorem at_level [Nonempty (Subtype (oneMark F d))] [Nonempty (Subtype (unmarked F))]
    (h : Joint x y) (hl : Local x F) (hd : 0 < d)
    (j : Fin (n + 1)) (hj : Nonempty {w : Word Ω n // level F w = j})
    (hfit : j.val * d ≤ n) {r s : ℝ}
    (hr : r ≤ credit (branch (oneMark F d) (block d x)) (branch (oneMark F d) (block d y)))
    (hs : s ≤ credit (branch (unmarked F) x) (branch (unmarked F) y)) :
    Earn (piece (level F) j (block n x)) (piece (level F) j (block n y))
      (j.val * r + ((n : ℝ) - j.val * d) * s) := by
  let l := n - j.val * d
  have hc : Fintype.card (Places j.val d l) = n := by simp [Places, l, Nat.add_sub_of_le hfit]
  have he : (l : ℝ) = n - (j.val : ℝ) * d := by simp [l, Nat.cast_sub hfit]
  rw [← he]
  exact h.arrange F hl j hj _ hc (exists_layout j.val l hd) fixed_weight
    (layout_bound h _ _ hr hs)

end Grouping

end TruthMines.BMC
