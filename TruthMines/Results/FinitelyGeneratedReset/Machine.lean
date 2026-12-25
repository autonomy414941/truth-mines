module

public import TruthMines.Results.FinitelyGeneratedReset.Statement

/-!
# Transition and strong-connectivity lemmas for `dfa d`
-/

@[expose] public section

open TruthMines.Core.Automata

namespace TruthMines.Results.FinitelyGeneratedReset

variable {d : ℕ}

@[simp] lemma runA_length (i : ℕ) : (runA i).length = i := List.length_replicate ..
@[simp] lemma gap_length (i : ℕ) : (gap i).length = i + 1 := by simp [gap]

lemma runA_add (i j : ℕ) : runA (i + j) = runA i ++ runA j := List.replicate_add ..

@[simp] lemma extra_run (d j : ℕ) : (dfa d).eval none (runA j) = none := by
  induction j with
  | zero => rfl
  | succ j ih => rw [runA_add, Automaton.eval_append, ih]; rfl

lemma chain_run (i : Fin (2 * d + 1)) (j : ℕ) :
    (dfa d).eval (some i) (runA j) = some ⟨i.val - j, by omega⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [runA_add, Automaton.eval_append, ih]
    simp [show runA 1 = [false] from rfl, dfa, Nat.sub_sub]

@[simp] lemma extra_gap (d j : ℕ) : (dfa d).eval none (gap j) = last d := by
  rw [gap, Automaton.eval_append, extra_run]
  rfl

lemma chain_gap (i : Fin (2 * d + 1)) (j : ℕ) :
    (dfa d).eval (some i) (gap j) = jump d (i.val - j) := by
  rw [gap, Automaton.eval_append, chain_run]
  rfl

lemma middle_gap (d j : ℕ) : (dfa d).eval (middle d) (gap j) =
    if j < d then last d else middle d := by
  unfold middle
  rw [chain_gap]
  simp only [jump]
  split_ifs <;> first | rfl | omega

lemma last_gap (d j : ℕ) : (dfa d).eval (last d) (gap j) =
    if j + 1 = d then none else if d ≤ j ∧ j < 2 * d then last d else middle d := by
  unfold last
  rw [chain_gap]
  simp only [jump, Fin.val_last]
  split_ifs <;> first | rfl | omega

lemma connected (hd : 0 < d) : (dfa d).IsStronglyConnected := by
  have enter (x : State d) : ∃ w, (dfa d).eval x w = last d := by
    cases x with
    | none => exact ⟨gap 0, extra_gap d 0⟩
    | some i =>
      refine ⟨gap (2 * d) ++ gap 0, ?_⟩
      have hh : jump d (i.val - 2 * d) = middle d := by simp [jump, show i.val - 2 * d = 0 by omega]
      rw [Automaton.eval_append, chain_gap, hh, middle_gap, ite_eq_left hd]
  have exit_to (x : State d) : ∃ w, (dfa d).eval (last d) w = x := by
    cases x with
    | none => exact ⟨gap (d - 1), by rw [last_gap, ite_eq_left (by omega)]⟩
    | some i =>
      refine ⟨runA (2 * d - i.val), ?_⟩
      rw [last, chain_run]
      exact congrArg some (Fin.ext (by simp; omega))
  intro x y
  obtain ⟨u, hu⟩ := enter x
  obtain ⟨v, hv⟩ := exit_to y
  exact ⟨u ++ v, by rw [Automaton.eval_append, hu, hv]⟩

end TruthMines.Results.FinitelyGeneratedReset
