module

public import TruthMines.Results.BinaryMultiplyingChannel.Alphabet

/-!
# Three cyclic positions

A triple is specified by its distinguished position and the symbols there
and at the two following positions in cyclic order.
-/

@[expose] public section

noncomputable section

namespace TruthMines.BMC

open Finset
open scoped Classical
open TruthMines.Core.InformationTheory.BinaryMultiplyingChannel

variable {X Y : Type}

def weave (i : Fin 3) (a b c : X) : Word X 3 :=
  fun j ↦ if j = i then a else if j = i + 1 then b else c

theorem three_cases : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide

private theorem last_ne : ∀ i : Fin 3, i + 2 ≠ i ∧ i + 2 ≠ i + 1 := by decide

@[simp] theorem weave_here (i : Fin 3) (a b c : X) : weave i a b c i = a := by
  simp [weave]

@[simp] theorem weave_next (i : Fin 3) (a b c : X) : weave i a b c (i + 1) = b := by
  simp [weave]

@[simp] theorem weave_last (i : Fin 3) (a b c : X) : weave i a b c (i + 2) = c := by
  simp [weave, (last_ne i).1, (last_ne i).2]

theorem weave_eq (i : Fin 3) (a b c d e f : X) :
    weave i a b c = weave i d e f ↔ a = d ∧ b = e ∧ c = f := by
  constructor
  · intro h
    exact ⟨by simpa using congrFun h i, by simpa using congrFun h (i + 1),
      by simpa using congrFun h (i + 2)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem weave_ext (i : Fin 3) (a b c : X) (w : Word X 3) :
    weave i a b c = w ↔ a = w i ∧ b = w (i + 1) ∧ c = w (i + 2) := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨rfl, rfl, rfl⟩
    funext j
    rcases three_cases i j with rfl | rfl | rfl <;> simp

theorem weave_map (x : X → Y) (i : Fin 3) (a b c : X) :
    x ∘ weave i a b c = weave i (x a) (x b) (x c) := by
  funext j
  rcases three_cases i j with rfl | rfl | rfl <;> simp

theorem weave_weight (F : X → Prop) (i : Fin 3) (a b c : X) :
    weight (F ∘ weave i a b c) =
      (if F a then 1 else 0) + (if F b then 1 else 0) + (if F c then 1 else 0) := by
  rw [weight_sum, Fin.sum_univ_three]
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := three_cases 0 i
  rcases hi with rfl | rfl | rfl <;> norm_num [weave] <;> ring

theorem weave_left {i j : Fin 3} {a d : X} {b c e f : Y}
    (h : weave i (Sum.inl a) (Sum.inr b) (Sum.inr c) = weave j (Sum.inl d) (Sum.inr e) (Sum.inr f)) :
    i = j := by
  by_contra hn
  have he := congrFun h i
  rw [weave_here, weave, ite_eq_right hn] at he
  split at he <;> contradiction

theorem weave_letter_eq {D A : Type} (i j : Fin 3) (a d : D) (b c e f : A) :
    weave i (Sum.inl a) (Sum.inr b) (Sum.inr c) = weave j (Sum.inl d) (Sum.inr e) (Sum.inr f) ↔
      (i, a, b, c) = (j, d, e, f) := by
  by_cases h : i = j
  · subst j
    simp [weave_eq]
  · exact iff_of_false (fun he ↦ h (weave_left he)) (fun he ↦ h (congrArg Prod.fst he))

end TruthMines.BMC
