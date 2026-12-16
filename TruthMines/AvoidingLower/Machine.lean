import Mathlib.Data.Fintype.Sum
import TruthMines.CernyCubicResetBound.AutomataAndCorank

/-!
# A binary automaton with an expensive exchange

There are `k+1` targets and a path with positions `0,…,m`. The two
distinguished path positions are the entry at 0 and the midpoint at
`L = m/2`. Letter `false` advances along the path and fixes the targets.
Letter `true` rotates the cycle consisting of the entry and all targets,
and fixes the midpoint. Starting on these distinguished states and
the targets, a run of `false` letters followed by `true` implements one
of three operations, depending on how many times the run crosses `L`.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.AvoidingLower

abbrev State (k m : ℕ) := Fin (k+1) ⊕ Fin (m+1)

variable {k m : ℕ}

def target (i : Fin (k+1)) : State k m := Sum.inl i

def path (j : ℕ) : State k m := Sum.inr ⟨min j m, by omega⟩

def entry : State k m := path 0

def middle : State k m := path (m/2)

def first : State k m := target (Fin.last k)

def targets (k m : ℕ) : Finset (State k m) := univ.image target

def cycle (k m : ℕ) : Finset (State k m) := insert entry (targets k m)

def next (i : Fin (k+1)) : State k m :=
  if hi : i.val = 0 then entry else target ⟨i.val-1, by omega⟩

def machine (k m : ℕ) : Automaton (State k m) Bool where
  step
    | .inl i, false => target i
    | .inr j, false => path (j.val+1)
    | .inl i, true => next i
    | .inr j, true =>
      if m/2 ≤ j.val ∧ j.val < 2*(m/2) then middle else first

def block (r : ℕ) : List Bool := List.replicate r false ++ [true]

@[simp] lemma mem_targets {x : State k m} :
    x ∈ targets k m ↔ ∃ i, target i = x := by simp [targets]

@[simp] lemma target_mem (i : Fin (k+1)) : target i ∈ targets k m := mem_targets.mpr ⟨i, rfl⟩

@[simp] lemma path_not_mem (j : ℕ) : path j ∉ targets k m := by
  simp [path, target]

lemma card_targets (k m : ℕ) : #(targets k m) = k+1 := by
  unfold targets target
  rw [card_image_of_injective _ (fun _ _ h => Sum.inl.inj h), card_univ, Fintype.card_fin]

lemma next_injective : Function.Injective (next (k := k) (m := m)) := by
  intro i j h
  unfold next at h
  split_ifs at h with hi hj hj
  · exact Fin.ext (by omega)
  · simp [entry, path, target] at h
  · simp [entry, path, target] at h
  · have := congrArg Fin.val (Sum.inl.inj h)
    exact Fin.ext (by dsimp at this; omega)

lemma next_mem (i : Fin (k+1)) : next i ∈ cycle k m := by
  unfold next cycle
  split
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem (target_mem _)

lemma next_ne_first (i : Fin (k+1)) : (next i : State k m) ≠ first := by
  unfold next first
  split
  · simp [entry, path, target]
  · intro h
    have := congrArg Fin.val (Sum.inl.inj h)
    simp only [Fin.val_last] at this
    omega

lemma advance_path (j r : ℕ) :
    (machine k m).eval (path j) (List.replicate r false) = path (j+r) := by
  induction r generalizing j with
  | zero => simp
  | succ r ih =>
    rw [List.replicate_succ, Automaton.eval_cons]
    change (machine k m).eval (path (min j m + 1)) (List.replicate r false) = _
    rw [ih]
    apply congrArg Sum.inr
    exact Fin.ext (by dsimp; omega)

lemma advance_target (i : Fin (k+1)) (r : ℕ) :
    (machine k m).eval (target i) (List.replicate r false) = target i := by
  induction r with
  | zero => rfl
  | succ r ih => rw [List.replicate_succ]; exact ih

lemma block_target (r : ℕ) (i : Fin (k+1)) :
    (machine k m).eval (target i) (block r) = next i := by
  rw [block, Automaton.eval_append, advance_target]
  rfl

lemma block_path (r j : ℕ) : (machine k m).eval (path j) (block r) =
    if m/2 ≤ j+r ∧ j+r < 2*(m/2) then middle else first := by
  rw [block, Automaton.eval_append, advance_path]
  change (if m/2 ≤ min (j+r) m ∧ min (j+r) m < 2*(m/2) then middle else first) = _
  split_ifs <;> first | rfl | omega

lemma block_entry (r : ℕ) : (machine k m).eval entry (block r) =
    if m/2 ≤ r ∧ r < 2*(m/2) then middle else first := by
  simpa only [entry, zero_add] using block_path (k := k) (m := m) r 0

lemma block_middle (r : ℕ) : (machine k m).eval middle (block r) =
    if r < m/2 then middle else first := by
  rw [middle, block_path]
  split_ifs <;> first | rfl | omega

end TruthMines.AvoidingLower
