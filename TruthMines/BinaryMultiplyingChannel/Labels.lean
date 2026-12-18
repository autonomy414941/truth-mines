module

public import TruthMines.BinaryMultiplyingChannel.Product

/-!
# Auxiliary labels on the rows

A finite extra label at the left terminal is part of the input message.
It too must be recovered. The label is useful for realizing fractional
partitions by deterministic, equally weighted assignments. An `Earn`
statement only asserts the bound for *some* enlargement. The initial
rectangle inequality will hold for *every* such enlargement.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {Ω X Y K L M : Type} {x : Ω → X} {y : Ω → Y}

def mark (K : Type) (x : Ω → X) : Ω × K → X × K := Prod.map x id

def forget (K : Type) (y : Ω → Y) : Ω × K → Y := y ∘ Prod.fst

theorem Joint.marked (h : Joint x y) (K : Type) : Joint (mark K x) (forget K y) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ he
  simp only [both, mark, forget, Prod.map_apply, id_eq, Function.comp_apply,
    Prod.mk.injEq] at he
  exact Prod.ext (h (Prod.ext he.1.1 he.2)) he.1.2

structure Labels where
  type : Type
  finite : Fintype type
  inhabited : Nonempty type

attribute [instance] Labels.finite Labels.inhabited

variable [Fintype Ω]

def Earn (x : Ω → X) (y : Ω → Y) (r : ℝ) : Prop :=
  ∃ K : Labels, r ≤ credit (mark K.type x) (forget K.type y)

theorem Earn.of_le [Nonempty Ω] {r : ℝ} (h : r ≤ credit x y) : Earn x y r := by
  refine ⟨⟨Unit, inferInstance, inferInstance⟩, h.trans_eq ?_⟩
  apply credit_congr (Equiv.prodPUnit Ω).symm
  · intro i j
    simp [mark, Prod.map]
  · intro i j
    rfl

variable [Fintype X] [Fintype Y]

theorem Joint.more_labels [Nonempty Ω] [Fintype K] [Fintype L] [Fintype M]
    [Nonempty K] [Nonempty L] [Nonempty M] (h : Joint x y) (e : M ≃ K × L) :
    credit (mark K x) (forget K y) ≤ credit (mark M x) (forget M y) := by
  have hj : Joint (id : L → L) (fun _ ↦ ()) := fun _ _ he ↦ congrArg Prod.fst he
  have hh := (le_add_of_nonneg_right hj.credit_nonneg).trans
    ((h.marked K).product_credit hj)
  refine hh.trans_eq ?_
  apply credit_congr ((Equiv.prodAssoc Ω K L).trans ((Equiv.refl Ω).prodCongr e.symm))
  · rintro ⟨⟨w, k⟩, l⟩ ⟨⟨v, p⟩, q⟩
    simp [mark, Prod.map, and_assoc]
  · rintro ⟨⟨w, k⟩, l⟩ ⟨⟨v, p⟩, q⟩
    simp [forget, Prod.map]

omit [Fintype X] [Fintype Y] in
private theorem marked_block [Nonempty Ω] (K : Labels) (n : ℕ) :
    credit (mark (Word K.type n) (block n x)) (forget (Word K.type n) (block n y)) =
    credit (block n (mark K.type x)) (block n (forget K.type y)) := by
  apply credit_congr (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ ↦ Ω) (fun _ ↦ K.type)).symm
  · rintro ⟨w, k⟩ ⟨v, p⟩
    simp [mark, Prod.map, block, funext_iff, forall_and]
  · rintro ⟨w, k⟩ ⟨v, p⟩
    rfl

theorem Joint.unblock [Nonempty Ω] (h : Joint x y) {n : ℕ} (hn : 0 < n) {r : ℝ}
    (j : Earn (block n x) (block n y) r) :
    ∃ K : Labels, r ≤ n * credit (mark K.type x) (forget K.type y) := by
  obtain ⟨K, hK⟩ := j
  let e := Equiv.funSplitAt (⟨0, hn⟩ : Fin n) K.type
  have hm := (h.block_joint n).more_labels e
  rw [marked_block K n] at hm
  exact ⟨K, hK.trans (hm.trans ((h.marked K.type).power hn))⟩

end TruthMines.BMC
