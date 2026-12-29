module

public import TruthMines.Results.TransitiveReset.Statement

/-!
# Singular-letter costs for the bounded-defect reset bound

Keep the budget of non-permutation letters and its image-defect estimate
with the result that uses it. Permutation-letter dynamics are provided by
the shared Core definitions.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.PermutationWords

namespace TruthMines.Results.TransitiveReset

variable {Q α : Type*} (A : Automaton Q α)

open Classical in
noncomputable def fee (a : α) : ℕ :=
  if Function.Injective (fun x => A.step x a) then 0 else 1

noncomputable def price (w : List α) := (w.map (fee A)).sum

lemma price_append (v w : List α) :
    price A (v++w) = price A v + price A w := by simp [price]

lemma price_cons (a : α) (w : List α) : price A (a::w) ≤ price A w + 1 := by
  simp only [price,List.map_cons,List.sum_cons,fee]
  split <;> omega

lemma free (w : List (Letter A)) : price A (w.map Subtype.val) = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.map_cons]
    change fee A a.val + price A (w.map Subtype.val) = 0
    rw [ih]
    simp [fee,a.property]

lemma price_drop (w : List α) (i : ℕ) : price A (w.drop i) ≤ price A w := by
  conv => rhs; rw [← List.take_append_drop i w,price_append]
  exact Nat.le_add_left _ _

lemma price_cut (w : List α) {i j : ℕ} (h : i ≤ j) :
    price A (w.take i ++ w.drop j) ≤ price A w := by
  have hh := price_drop A (w.drop i) (j-i)
  rw [List.drop_drop,Nat.add_sub_of_le h] at hh
  rw [price_append]
  conv => rhs; rw [← List.take_append_drop i w,price_append]
  exact Nat.add_le_add_left hh _

variable [Fintype Q] {A}

variable [DecidableEq Q]

lemma Defect.omitted {d : ℕ} (hd : Defect A d) (w : List α) :
    Fintype.card Q ≤ #(A.image univ w) + d * price A w := by
  induction w with
  | nil => simp [price]
  | cons a w ih =>
    let S := A.image univ [a]
    have hu : Fintype.card Q ≤ #S + d * fee A a := by
      unfold fee
      split
      · next h =>
          have he : #S = Fintype.card Q :=
            (card_image_of_injective _ h).trans card_univ
          simp [he]
      simpa using hd a
    have hh : A.image univ w ⊆ A.image S w ∪ A.image (univ \ S) w := by
      rw [← show A.image (S ∪ (univ \ S)) w = A.image S w ∪ A.image (univ \ S) w from
        Finset.image_union ..]
      exact A.image_subset_image (by simp) w
    have hl := (card_le_card hh).trans (card_union_le ..)
    have hm := A.card_image_le (univ \ S) w
    rw [card_sdiff_of_subset (subset_univ _),card_univ] at hm
    have he : #S ≤ Fintype.card Q := card_le_univ _
    change _ ≤ #(A.image univ ([a]++w)) + d * (fee A a + price A w)
    rw [Automaton.image_append,mul_add]
    change _ ≤ #(A.image S w) + _
    omega

end TruthMines.Results.TransitiveReset
