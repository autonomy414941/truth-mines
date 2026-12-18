import TruthMines.TransitiveReset.Orbits

/-!
# Permutation letters and the number of singular steps

The group is used in two directions. When placing a fiber inside
the target we walk backwards, so we apply the placement theorem to
an automaton whose generators are the inverses of the permutation
letters. Reversing that word recovers positive input letters at
exactly the same length.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.TransitiveReset

variable {Q α : Type*} (A : Automaton Q α)

abbrev Letter := {a : α // Function.Injective (fun x => A.step x a)}

def forward : Automaton Q (Letter A) := ⟨fun x a => A.step x a.val⟩

def Transitive := (forward A).IsStronglyConnected

lemma forward_eval (w : List (Letter A)) (x : Q) :
    A.eval x (w.map Subtype.val) = (forward A).eval x w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih _

lemma forward_perm : Permutes (forward A) := by
  intro w
  induction w with
  | nil => exact Function.injective_id
  | cons a w ih => exact ih.comp a.property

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

variable [Fintype Q]

noncomputable def equiv (a : Letter A) : Equiv.Perm Q :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp a.property)

noncomputable def backward : Automaton Q (Letter A) :=
  ⟨fun x a => (equiv A a).symm x⟩

lemma backward_perm : Permutes (backward A) := by
  intro w
  induction w with
  | nil => exact Function.injective_id
  | cons a w ih => exact ih.comp (equiv A a).symm.injective

lemma undo (w : List (Letter A)) (x : Q) :
    A.eval ((backward A).eval x w) (w.reverse.map Subtype.val) = x := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    rw [List.reverse_cons,List.map_append,Automaton.eval_cons,Automaton.eval_append,ih]
    exact (equiv A a).apply_symm_apply x

variable {A}

lemma Transitive.backwards (h : Transitive A) : (backward A).IsStronglyConnected := by
  intro x y
  obtain ⟨w,hw⟩ := h y x
  refine ⟨w.reverse,forward_perm A w ?_⟩
  have hu := undo A w.reverse x
  rw [List.reverse_reverse,forward_eval] at hu
  exact hu.trans hw.symm

variable [DecidableEq Q]

def Defect (A : Automaton Q α) (d : ℕ) : Prop :=
  ∀ a : α, Fintype.card Q ≤ #(A.image univ [a]) + d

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

end TruthMines.TransitiveReset
