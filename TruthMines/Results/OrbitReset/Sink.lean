module

public import TruthMines.Results.OrbitReset.Transport

/-!
# Restricting the hypotheses to the sink

A permutation letter restricts to a permutation on the sink, but
there may be additional permutations there. Coarsen the inherited
coloring by taking one representative of each new orbit.
-/

@[expose] public section

open Finset TruthMines.Core.Automata TruthMines.Core.Automata.PermutationWords

namespace TruthMines.Results.OrbitReset

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] {A : Automaton Q α}
    {r d : ℕ}

private lemma reverse_path {P : Automaton Q α} (G : Permutes P) {x y : Q}
    (h : ∃ w, P.eval x w = y) : ∃ w, P.eval y w = x := by
  obtain ⟨w,rfl⟩ := h
  obtain ⟨u,hu⟩ := G.connect (advance (initial _ {x}) w) (initial _ _)
  exact ⟨u,by simpa [Automaton.image] using hu⟩

private lemma coarsen {P : Automaton Q α} (G : Permutes P) (o : Q → Fin r)
    (h : ∀ x y, o x = o y → ∃ w, P.eval x w = y) : ∃ f : Q → Fin r, Classifies P f := by
  let R (x y : Q) := ∃ w, P.eval x w = y
  have join (x y z) (hu : R x y) (hv : R y z) : R x z := by
    obtain ⟨u,rfl⟩ := hu
    obtain ⟨v,rfl⟩ := hv
    exact ⟨u++v,P.eval_append ..⟩
  let S (x) : {s : Set Q // s.Nonempty} := ⟨{y | R x y},x,[],rfl⟩
  let rep (s : {s : Set Q // s.Nonempty}) := Classical.choose s.property
  have hem (x) : R x (rep (S x)) := Classical.choose_spec (S x).property
  refine ⟨fun x => o (rep (S x)),fun x y => ⟨?_,?_⟩⟩
  · intro he
    exact join _ _ _ (hem x) (join _ _ _ (h _ _ he) (reverse_path G (hem y)))
  intro hp
  have he : S x = S y := by
    apply Subtype.ext
    ext z
    exact ⟨join _ _ _ (reverse_path G hp),join _ _ _ hp⟩
  exact congrArg (fun s => o (rep s)) he

omit [DecidableEq Q] in
private def restrictLetter (A : Automaton Q α) (a : Letter A) : Letter A.sinkAutomaton :=
  ⟨a.val,fun _ _ h => Subtype.ext (a.property (congrArg Subtype.val h))⟩

omit [DecidableEq Q] in
private lemma restrict_eval (A : Automaton Q α) (x : A.SinkState) (w : List (Letter A)) :
    ((forward A.sinkAutomaton).eval x (w.map (restrictLetter A))).val =
      (forward A).eval x.val w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih _

omit [DecidableEq Q] in
lemma FewOrbits.sink (ho : FewOrbits A r) : FewOrbits A.sinkAutomaton r := by
  obtain ⟨o,ho⟩ := ho
  classical
  apply coarsen (forward_perm _) (fun x => o x.val)
  intro x y he
  obtain ⟨w,hw⟩ := (ho _ _).mp he
  exact ⟨_,Subtype.ext ((restrict_eval A x w).trans hw)⟩

lemma BoundedFibers.sink (hd : BoundedFibers A d) : BoundedFibers A.sinkAutomaton d := by
  intro a y
  refine le_trans ?_ (hd a y.val)
  apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
  intro x hx
  have h := mem_singleton.mp (A.sinkAutomaton.mem_preimage.mp hx)
  exact A.mem_preimage.mpr (mem_singleton.mpr (congrArg Subtype.val h))

end TruthMines.Results.OrbitReset
