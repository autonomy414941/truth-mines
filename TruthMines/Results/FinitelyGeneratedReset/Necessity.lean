module

public import TruthMines.Results.FinitelyGeneratedReset.Generators

/-!
# Every reset word contains a listed factor

Cut just after a B. Record which of the middle/end and extra/end
pairs still need to be merged and which suffix of the past led to
that obligation. Split off the next gap and proceed by induction.
-/

@[expose] public section

open TruthMines.Core.Automata

namespace TruthMines.Results.FinitelyGeneratedReset

private lemma split_B (w : List Bool) :
    (∃ i, w = runA i) ∨ ∃ i v, w = gap i ++ v := by
  induction w with
  | nil => exact .inl ⟨0, rfl⟩
  | cons b w ih =>
    cases b
    · rcases ih with ⟨i, rfl⟩ | ⟨i, v, rfl⟩
      · exact .inl ⟨i + 1, rfl⟩
      exact .inr ⟨i + 1, v, rfl⟩
    exact .inr ⟨0, w, rfl⟩

private def M (d : ℕ) (w : List Bool) :=
  (dfa d).eval (middle d) w = (dfa d).eval (last d) w

private def H (d : ℕ) (w : List Bool) :=
  (dfa d).eval none w = (dfa d).eval (last d) w

private def ToM (d : ℕ) (u : List Bool) :=
  gap d <:+ u ∨ ∃ i, i + 1 < d ∧ two i <:+ u

private def Need (d : ℕ) (u w : List Bool) :=
  (M d w ∧ ToM d u) ∨ (H d w ∧ two (d - 1) <:+ u) ∨ (M d w ∧ H d w)

variable {d j : ℕ} {u w : List Bool}

private lemma to_middle (u : List Bool) (hj : d ≤ j) : ToM d (u ++ gap j) := by
  left
  refine ⟨u ++ runA (j - d), ?_⟩
  simp only [gap, ← List.append_assoc]
  rw [List.append_assoc u (runA (j - d)) (runA d), ← runA_add, Nat.sub_add_cancel hj]

private lemma ends_two (hu : [true] <:+ u) (j : ℕ) : two j <:+ u ++ gap j := by
  obtain ⟨t, rfl⟩ := hu
  exact ⟨t, by simp [two]⟩

private lemma middle_reset (ht : ToM d u) (v : List Bool) :
    Covered d (u ++ (runA (2 * d) ++ v)) := by
  rcases ht with ⟨t, rfl⟩ | ⟨i, hi, t, rfl⟩
  · exact ⟨_, mem_generators.mpr (.inl rfl), t, v, by simp⟩
  exact ⟨_, mem_generators.mpr (.inr (.inl ⟨i, hi, rfl⟩)), t, v, by simp⟩

private lemma final_run (_hd : 0 < d) (hj : Need d u (runA j)) : Covered d (u ++ runA j) := by
  have hn : ¬ H d (runA j) := by simp [H, last, chain_run]
  have hm : M d (runA j) ∧ ToM d u := by unfold Need at hj; tauto
  have he := hm.1
  simp [M, last, middle, chain_run, Fin.ext_iff] at he
  have h : 2 * d + (j - 2 * d) = j := by omega
  have hh := middle_reset hm.2 (runA (j - 2 * d))
  rwa [← runA_add, h] at hh

private lemma necessary (hd : 0 < d) (u w : List Bool) (hu : [true] <:+ u)
    (hw : Need d u w) : Covered d (u ++ w) := by
  rcases split_B w with ⟨j, rfl⟩ | ⟨j, v, rfl⟩
  · exact final_run hd hw
  have hend : [true] <:+ u ++ gap j := ⟨u ++ runA j, by simp [gap]⟩
  have step (h : Need d (u ++ gap j) v) : Covered d (u ++ (gap j ++ v)) := by
    rw [← List.append_assoc]
    exact necessary hd _ _ hend h
  by_cases hj : j + 1 < d
  · apply step
    refine .inl ⟨?_, .inr ⟨j, hj, ends_two hu j⟩⟩
    simp only [Need, M, H, Automaton.eval_append, middle_gap, last_gap, extra_gap,
      ite_eq_left (show j < d by omega), ite_eq_right (show j + 1 ≠ d by omega),
      ite_eq_right (show ¬(d ≤ j ∧ j < 2 * d) by omega)] at hw
    unfold M
    exact (show (dfa d).eval (last d) v = (dfa d).eval (middle d) v by tauto).symm
  by_cases he : j + 1 = d
  · apply step
    refine .inr (.inl ⟨?_, by rw [show d - 1 = j by omega]; exact ends_two hu j⟩)
    simp only [Need, M, H, Automaton.eval_append, middle_gap, last_gap, extra_gap,
      ite_eq_left (show j < d by omega), ite_eq_left he] at hw
    unfold H
    exact (show (dfa d).eval (last d) v = (dfa d).eval none v by tauto).symm
  have hge : d ≤ j := by omega
  by_cases ht : j < 2 * d
  · rcases hw with ⟨hm, _⟩ | ⟨_, hs⟩ | ⟨hm, _⟩
    · apply step
      refine .inl ⟨?_, to_middle u hge⟩
      simpa only [M, Automaton.eval_append, middle_gap, last_gap, ite_eq_right he,
        ite_eq_left (And.intro hge ht), ite_eq_right (not_lt.mpr hge)] using hm
    · obtain ⟨t, rfl⟩ := hs
      exact ⟨_, mem_generators.mpr (.inr (.inr ⟨j, ⟨hge, ht⟩, rfl⟩)), t, v, by simp⟩
    apply step
    refine .inl ⟨?_, to_middle u hge⟩
    simpa only [M, Automaton.eval_append, middle_gap, last_gap, ite_eq_right he,
      ite_eq_left (And.intro hge ht), ite_eq_right (not_lt.mpr hge)] using hm
  by_cases htm : ToM d u
  · have hh := middle_reset htm (gap (j - 2 * d) ++ v)
    have he' : runA (2 * d) ++ gap (j - 2 * d) = gap j := by
      simp only [gap, ← List.append_assoc, ← runA_add]
      rw [show 2 * d + (j - 2 * d) = j by omega]
    rwa [← List.append_assoc (runA (2 * d)), he'] at hh
  have h : H d (gap j ++ v) := by unfold Need at hw; tauto
  simp only [H, Automaton.eval_append, extra_gap, last_gap, ite_eq_right he,
    ite_eq_right (show ¬(d ≤ j ∧ j < 2 * d) by omega)] at h
  exact step (.inl ⟨h.symm, to_middle u hge⟩)
termination_by w.length
decreasing_by subst w; simp

lemma covered_of_reset (hd : 0 < d) (hw : (dfa d).IsResetWord w) : Covered d w := by
  obtain ⟨q, hq⟩ := hw
  rcases split_B w with ⟨j, rfl⟩ | ⟨j, v, rfl⟩
  · have he := (hq none).trans (hq (some 0)).symm
    simp [chain_run] at he
  have hm : M d v := by
    have hh := (hq (some 0)).trans (hq none).symm
    simpa [M, chain_gap, jump] using hh
  refine necessary hd _ _ (List.suffix_append _ _) ?_
  by_cases hj : d ≤ j
  · exact .inl ⟨hm, by simpa using to_middle [] hj⟩
  refine .inr (.inr ⟨hm, ?_⟩)
  let i : Fin (2 * d + 1) := ⟨d + 1 + j, by omega⟩
  have hh := (hq (some i)).trans (hq none).symm
  have hx : jump d (i.val - j) = none := by
    simp [jump, i, show d + 1 + j - j = d + 1 by omega]
  rw [Automaton.eval_append, chain_gap, hx, Automaton.eval_append, extra_gap] at hh
  exact hh

theorem finitely_generated_reset_aux (d : ℕ) (hd : 0 < d) :
    Fintype.card (State d) = 2 * d + 2 ∧
    (dfa d).IsStronglyConnected ∧
    (∀ w, (dfa d).IsResetWord w ↔ ∃ g ∈ generators d, g <:+: w) ∧
    (dfa d).IsSynchronizing ∧
    (dfa d).resetThreshold = Fintype.card (State d) := by
  have hc : Fintype.card (State d) = 2 * d + 2 := by simp [State]
  have hg : two (d - 1) ++ gap d ∈ generators d :=
    mem_generators.mpr (.inr (.inr ⟨d, by omega, rfl⟩))
  have hr := reset_generator hd hg
  have hs : (dfa d).IsSynchronizing := ⟨_, hr⟩
  refine ⟨hc, connected hd, fun w => ⟨covered_of_reset hd, reset_of_covered hd⟩, hs, ?_⟩
  rw [hc]
  apply le_antisymm
  · have := (dfa d).resetThreshold_le_of_isResetWord hr
    simp only [two, List.length_append, List.length_singleton, gap_length] at this
    omega
  obtain ⟨w, hw, hrw⟩ := (dfa d).exists_resetWord_of_isSynchronizing hs
  obtain ⟨v, hv, he⟩ := covered_of_reset hd hrw
  rw [← hw]
  exact (length_generator hd hv).1.trans he.length_le

end TruthMines.Results.FinitelyGeneratedReset
