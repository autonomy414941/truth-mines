module

public import TruthMines.Core.Automata.PermutationWords.Basic
public import TruthMines.Core.Automata.PermutationWords.Orbits

/-!
# Forward and inverse permutation-letter words

Injective letters on a finite state set give permutations. Their inverse
automaton runs the inverse generators; reversing a word of inverse
generators and taking the original letters exactly recovers its starting
state. This gives the corresponding image/preimage transport identity.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Core.Automata.PermutationWords

variable {Q α : Type*} (A : Automaton Q α)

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

lemma pullback (A : Automaton Q α) (F : Finset Q) (v : List (Letter A)) (u : List α) :
    A.preimage F (v.reverse.map Subtype.val ++ u) =
      (backward A).image (A.preimage F u) v := by
  ext x
  rw [Automaton.mem_preimage,Automaton.eval_append,Automaton.mem_image]
  constructor
  · intro hx
    refine ⟨_,A.mem_preimage.mpr hx,forward_perm A v.reverse ?_⟩
    exact (by simpa only [forward_eval] using undo A v (A.eval x (v.reverse.map Subtype.val)))
  rintro ⟨y,hy,rfl⟩
  rw [undo]
  exact A.mem_preimage.mp hy

end TruthMines.Core.Automata.PermutationWords
