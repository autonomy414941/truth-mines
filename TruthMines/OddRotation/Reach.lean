module

public import TruthMines.OddRotation.Axis
public import TruthMines.OddRotation.Domain

/-!
# The two-rotation path across the entire ternary period disc
-/

@[expose] public section

namespace TruthMines.OddRotation

noncomputable section

open Module

/-- Two simultaneous rotations are specified by three positive planes
and two positive triples. Only the middle plane has to avoid the walls. -/
def connectedByTwo {ι : Type*} (test : ι → V →ₗ[ℝ] ℝ)
    (start initial target : Submodule ℝ V) : Prop :=
  positiveSpace start 2 ∧ positiveSpace initial 3 ∧ positiveSpace target 2 ∧
  start ≤ initial ∧ ∃ Q T : Submodule ℝ V,
    positiveSpace Q 2 ∧ positiveSpace T 3 ∧ Q ≤ initial ∧ Q ≤ T ∧ target ≤ T ∧
    walls test Q = {i | test i = 0}

theorem two_rotations {ι : Type*} [Countable ι] (test : ι → V →ₗ[ℝ] ℝ)
    {s : ℝ} (hs : s ^ 2 < 1)
    (clean : walls test (triple 0 0 s) = {i | test i = 0})
    {P : Submodule ℝ V} (hp : positiveSpace P 2) (ht : P ≤ ternary)
    (hne : P ≠ period 0 0) :
    connectedByTwo test (period 0 0) (triple 0 0 s) P := by
  obtain ⟨a, b, hr, rfl⟩ := period_chart hp ht
  have hn : a ^ 2 + b ^ 2 ≠ 0 := by
    intro he
    have ha : a = 0 := by nlinarith [sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a]
    exact hne (by rw [ha, hb])
  obtain ⟨t, hpos, heq⟩ := walls_middle test s hr hn
  exact ⟨period_pos (by norm_num), axis_positive hs, hp, period_le 0 0 s,
    middle a b s t, triple a b t, middle_pos hs hn t, triple_pos hpos,
    inf_le_left, inf_le_right, period_le a b t, heq.trans clean⟩

/-- Choose the first triple just once in a prescribed open interval.
Every ternary period other than the starting one can be reached. -/
theorem global_reach {ι : Type*} [Countable ι] (test : ι → V →ₗ[ℝ] ℝ)
    {p q : ℝ} (h : p < q) (hl : -1 ≤ p) (hr : q ≤ 1) :
    ∃ s ∈ Set.Ioo p q, ∀ P : Submodule ℝ V, positiveSpace P 2 → P ≤ ternary →
      P ≠ period 0 0 → connectedByTwo test (period 0 0) (triple 0 0 s) P := by
  obtain ⟨s, hs, he⟩ := generic_axis test h
  have hpos := mul_pos (sub_pos.mpr (hl.trans_lt hs.1)) (sub_pos.mpr (hs.2.trans_le hr))
  exact ⟨s, hs, fun _ hp ht hn => two_rotations test (by nlinarith) he hp ht hn⟩

end

end TruthMines.OddRotation
