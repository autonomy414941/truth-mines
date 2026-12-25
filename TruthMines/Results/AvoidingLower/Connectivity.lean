module

public import TruthMines.Results.AvoidingLower.Machine

/-!
# Strong connectivity and synchronization of the binary family

Advance by at least twice the half-length before rotating to map the
whole machine into the cycle. To merge two cycle points, take one to
the entry, move it to the midpoint, bring the other to the entry, and
then merge the two distinguished points.
-/

@[expose] public section

open Finset TruthMines.Core.Automata

namespace TruthMines.Results.AvoidingLower

variable {k m : ℕ}

private lemma target_to_entry (i : Fin (k + 1)) :
    ∃ r, (machine k m).eval (target i) (List.replicate r true) = entry := by
  by_cases hi : i.val = 0
  · exact ⟨1, show next i = (entry : State k m) by simp [next, hi]⟩
  let j : Fin (k + 1) := ⟨i.val - 1, by omega⟩
  obtain ⟨r, hr⟩ := target_to_entry j
  refine ⟨r + 1, ?_⟩
  rw [List.replicate_succ, Automaton.eval_cons]
  change (machine k m).eval (next i) _ = _
  rw [show (next i : State k m) = target j by simp [next, hi, j]]
  exact hr
termination_by i.val
decreasing_by omega

private lemma rotate_to_entry (x : State k m) (hx : x ∈ cycle k m) :
    ∃ r, (machine k m).eval x (List.replicate r true) = entry := by
  rcases mem_insert.mp hx with rfl | hx
  · exact ⟨0, rfl⟩
  obtain ⟨i, rfl⟩ := mem_targets.mp hx
  exact target_to_entry i

private lemma entry_to_target (hm : 2 ≤ m) (i : Fin (k + 1)) :
    ∃ w, (machine k m).eval entry w = target i := by
  by_cases hi : i.val = k
  · refine ⟨block 0, ?_⟩
    rw [block_entry, ite_eq_right (by omega)]
    exact congrArg target (Fin.ext hi.symm)
  let j : Fin (k + 1) := ⟨i.val + 1, by omega⟩
  obtain ⟨w, hw⟩ := entry_to_target hm j
  refine ⟨w ++ [true], ?_⟩
  rw [Automaton.eval_append, hw]
  change next j = (target i : State k m)
  simp [next, j]
termination_by k - i.val
decreasing_by omega

private lemma entry_to_all (hm : 2 ≤ m) (x : State k m) :
    ∃ w, (machine k m).eval entry w = x := by
  cases x with
  | inl i => exact entry_to_target hm i
  | inr j =>
    refine ⟨List.replicate j.val false, ?_⟩
    rw [entry, advance_path, zero_add]
    exact congrArg Sum.inr (Fin.ext (by dsimp; omega))

private lemma into_cycle (x : State k m) :
    (machine k m).eval x (block (2 * (m / 2))) ∈ cycle k m := by
  cases x with
  | inl i =>
    change (machine k m).eval (target i) _ ∈ _
    rw [block_target]
    exact next_mem i
  | inr j =>
    have he : (Sum.inr j : State k m) = path j.val :=
      congrArg Sum.inr (Fin.ext (by dsimp; omega))
    rw [he, block_path, ite_eq_right (by omega)]
    exact mem_insert_of_mem (target_mem _)

theorem strongly_connected (k m : ℕ) (hm : 2 ≤ m) : (machine k m).IsStronglyConnected := by
  intro x y
  obtain ⟨r, hr⟩ := rotate_to_entry _ (into_cycle x)
  obtain ⟨v, hv⟩ := entry_to_all hm y
  exact ⟨block (2 * (m / 2)) ++ List.replicate r true ++ v, by simp only [Automaton.eval_append, hr, hv]⟩

private lemma rotate_mem (x : State k m) (hx : x ∈ cycle k m) (r : ℕ) :
    (machine k m).eval x (List.replicate r true) ∈ cycle k m := by
  induction r generalizing x with
  | zero => exact hx
  | succ r ih =>
    rw [List.replicate_succ, Automaton.eval_cons]
    apply ih
    rcases mem_insert.mp hx with rfl | hx
    · change (machine k m).eval entry (block 0) ∈ _
      rw [block_entry, ite_eq_right (by omega)]
      exact mem_insert_of_mem (target_mem _)
    · obtain ⟨i, rfl⟩ := mem_targets.mp hx
      exact next_mem i

private lemma middle_fixed (k : ℕ) (hm : 2 ≤ m) (r : ℕ) :
    (machine k m).eval middle (List.replicate r true) = middle := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ, Automaton.eval_cons]
    have he : (machine k m).step middle true = middle := by
      change (machine k m).eval middle (block 0) = _
      rw [block_middle, ite_eq_left (by omega)]
    rwa [he]

private lemma merge_with_middle (hm : 2 ≤ m) (x : State k m) (hx : x ∈ cycle k m) :
    ∃ w, (machine k m).eval middle w = (machine k m).eval x w := by
  obtain ⟨r, hr⟩ := rotate_to_entry x hx
  refine ⟨List.replicate r true ++ block (2 * (m / 2)), ?_⟩
  rw [Automaton.eval_append, Automaton.eval_append, hr, middle_fixed _ hm,
    block_middle, block_entry, ite_eq_right (by omega), ite_eq_right (by omega)]

private lemma merge_cycle (hm : 2 ≤ m) (x y : State k m) (hx : x ∈ cycle k m)
    (hy : y ∈ cycle k m) :
    ∃ w, (machine k m).eval x w = (machine k m).eval y w := by
  obtain ⟨r, hr⟩ := rotate_to_entry x hx
  rcases mem_insert.mp (rotate_mem y hy r) with he | ht
  · exact ⟨_, hr.trans he.symm⟩
  obtain ⟨i, hi⟩ := mem_targets.mp ht
  obtain ⟨w, hw⟩ := merge_with_middle hm _ (next_mem i)
  refine ⟨List.replicate r true ++ block (m / 2) ++ w, ?_⟩
  simp only [Automaton.eval_append, hr, ← hi, block_target, block_entry]
  rw [ite_eq_left (by omega)]
  exact hw

private lemma merge_pair (hm : 2 ≤ m) (x y : State k m) :
    ∃ w, (machine k m).eval x w = (machine k m).eval y w := by
  obtain ⟨w, hw⟩ := merge_cycle hm _ _ (into_cycle x) (into_cycle y)
  exact ⟨block (2 * (m / 2)) ++ w, by simpa only [Automaton.eval_append]⟩

theorem synchronizing (k m : ℕ) (hm : 2 ≤ m) : (machine k m).IsSynchronizing := by
  let A := machine k m
  let ranks := Set.range (fun w : List Bool => #(A.image univ w))
  have hr : ranks.Nonempty := ⟨_, [], rfl⟩
  obtain ⟨w, hw⟩ := Nat.sInf_mem hr
  refine ⟨w, A.eval entry w, ?_⟩
  intro x
  obtain ⟨v, hv⟩ := merge_pair hm (A.eval x w) (A.eval entry w)
  have hlo : sInf ranks ≤ #(A.image univ (w ++ v)) := Nat.sInf_le ⟨_, rfl⟩
  rw [A.image_append] at hlo
  have he : #(A.image (A.image univ w) v) = #(A.image univ w) :=
    le_antisymm (A.card_image_le _ _) (hw.le.trans hlo)
  exact injOn_of_card_image_eq he (A.mem_image.mpr ⟨x, mem_univ _, rfl⟩)
    (A.mem_image.mpr ⟨entry, mem_univ _, rfl⟩) hv

end TruthMines.Results.AvoidingLower
