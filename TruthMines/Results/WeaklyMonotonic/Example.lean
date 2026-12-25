module

public import TruthMines.Core.Automata.Basic

/-!
# Attainment at every order

Use `k + 2` states from `0` to `k + 1`. The first map fixes `0` and `1` and
decrements all other states. The second sends `0` to `k + 1`, fixes `1` and
sends every larger state to `0`. Merging the extremes needs at least
`k` steps on either side of the change from a pair `{0, j}` to `{1, j}`.
-/

@[expose] public section

open TruthMines.Core.Automata

namespace TruthMines.Results.WeaklyMonotonic

variable {k : ℕ}

def down (x : Fin (k + 2)) : Fin (k + 2) :=
  ⟨if x.val ≤ 1 then x.val else x.val - 1, by split <;> omega⟩

def swapEnd (x : Fin (k + 2)) : Fin (k + 2) :=
  ⟨if x.val = 0 then k + 1 else if x.val = 1 then 1 else 0, by split_ifs <;> omega⟩

def sharp (k : ℕ) : Automaton (Fin (k + 2)) Bool :=
  ⟨fun x b => if b then swapEnd x else down x⟩

lemma sharp_order (k : ℕ) (b : Bool) :
    Monotone (fun x => (sharp k).step x b) ∨ Antitone (fun x => (sharp k).step x b) := by
  cases b
  · left
    intro x y h
    change (down x).val ≤ (down y).val
    unfold down
    dsimp
    split_ifs <;> omega
  right
  intro x y h
  change (swapEnd y).val ≤ (swapEnd x).val
  unfold swapEnd
  dsimp
  split_ifs <;> omega

private lemma run (x : Fin (k + 2)) (i : ℕ) :
    ((sharp k).eval x (List.replicate i false)).val =
      if x.val = 0 then 0 else max 1 (x.val - i) := by
  induction i generalizing x with
  | zero =>
    simp only [List.replicate_zero, Automaton.eval_nil]
    split <;> omega
  | succ i ih =>
    rw [List.replicate_succ, Automaton.eval_cons, ih]
    simp only [sharp, Bool.false_eq_true, ite_false, down]
    split_ifs <;> omega

lemma sharp_sync (k : ℕ) : (sharp k).IsSynchronizing := by
  let v := List.replicate k false
  refine ⟨v ++ true :: v, ⟨1, by omega⟩, fun x => ?_⟩
  rw [Automaton.eval_append, Automaton.eval_cons]
  let y := (sharp k).eval x v
  have hy : y.val ≤ 1 := by
    unfold y v
    rw [run]
    split <;> omega
  have hz : (swapEnd y).val ≠ 0 := by
    simp only [swapEnd]
    split_ifs <;> omega
  apply Fin.ext
  change ((sharp k).eval (swapEnd y) (List.replicate k false)).val = 1
  rw [run, ite_eq_right hz]
  omega

/-- On the two types of reachable pairs this potential can fall by
at most one per letter. It is zero at the diagonal. -/
private def cost (x y : Fin (k + 2)) := if x.val = 0 then k + y.val else y.val - 1

private lemma cost_le {x y : Fin (k + 2)} (hx : x.val ≤ 1) (hy : 1 ≤ y.val)
    {w : List Bool} (he : (sharp k).eval x w = (sharp k).eval y w) :
    cost x y ≤ w.length := by
  induction w generalizing x y with
  | nil =>
    simp only [Automaton.eval_nil] at he
    unfold cost
    split <;> omega
  | cons b w ih =>
    rw [List.length_cons]
    cases b
    · have h := ih (x := down x) (y := down y)
        (by simp only [down]; split <;> omega) (by simp only [down]; split <;> omega) he
      simp only [cost, down] at h ⊢
      split_ifs at h ⊢ <;> omega
    have h := ih (x := swapEnd y) (y := swapEnd x)
      (by simp only [swapEnd]; split_ifs <;> omega)
      (by simp only [swapEnd]; split_ifs <;> omega) he.symm
    simp only [cost, swapEnd] at h ⊢
    split_ifs at h ⊢ <;> omega

lemma sharp_lower {w : List Bool} (hw : (sharp k).IsResetWord w) : 2 * k + 1 ≤ w.length := by
  obtain ⟨z, hz⟩ := hw
  have h := cost_le (x := (⟨0, by omega⟩ : Fin (k + 2))) (y := ⟨k + 1, by omega⟩)
    (by simp) (by simp) ((hz _).trans (hz _).symm)
  simp only [cost, ite_true] at h
  omega

end TruthMines.Results.WeaklyMonotonic
