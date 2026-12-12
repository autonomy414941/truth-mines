import TruthMines.SimplexLatticeCoverings.Bounds

/-!
# Two corrections in dimensions eight and twelve

A zero-sum direction tuple whose pair sums (allowing a zero summand)
exhaust the group gives an index multiplier of 40 or 72. In these two
dimensions that gain offsets the larger radius.
-/

namespace TruthMines.SimplexLatticeCoverings

variable {d n : ℕ} [NeZero n]

private def label (g : Fin d → ZMod n) (i : Option (Option (Fin d))) : ZMod n :=
  (i.toList.map (directions g)).sum

private theorem two_cover (hd : 0 < d) (g : Fin d → ZMod n)
    (h : ∀ a, ∃ i j, label g i + label g j = a) :
    ∃ L : AddSubgroup (Grid d), L.index = n * (d + 1) ^ (d - 1) ∧
      GridCover L (gridRadius d 2) ∧ SimplexCover L (gridRadius d 2 + d) := by
  rw [← ZMod.card n]
  apply lift_cover hd 2 g
  intro a
  obtain ⟨i, j, he⟩ := h a
  refine ⟨i.toList ++ j.toList, ?_, ?_⟩
  · cases i <;> cases j <;> simp
  · rw [List.map_append, List.sum_append]
    exact he

private def eightLabels : Fin 8 → ZMod 40 := ![21, 37, 31, 36, 34, 14, 28, 7]

private def twelveLabels : Fin 12 → ZMod 72 := ![27, 24, 49, 9, 15, 20, 4, 67, 68, 69, 37, 60]

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
private theorem eight_reach : ∀ a, ∃ i j, label eightLabels i + label eightLabels j = a := by
  decide +kernel

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
private theorem twelve_reach : ∀ a, ∃ i j, label twelveLabels i + label twelveLabels j = a := by
  decide +kernel

theorem eight_bound :
    ∃ L : AddSubgroup (Grid 8), L.index = 191318760 ∧ GridCover L 46 ∧ SimplexCover L 54 ∧
      density L 54 = 6561 / 700 ∧ density L 54 < 78125 / 8064 := by
  obtain ⟨L, hi, hg, hr⟩ := two_cover (by decide) eightLabels eight_reach
  change L.index = 191318760 at hi
  exact ⟨L, hi, hg, hr, by norm_num [density, hi, Nat.factorial]⟩

theorem twelve_bound :
    ∃ L : AddSubgroup (Grid 12), L.index = 129035548370664 ∧
      GridCover L 92 ∧ SimplexCover L 104 ∧
      density L 104 = 109051904 / 4209975 ∧ density L 104 < 1977326743 / 68428800 := by
  obtain ⟨L, hi, hg, hr⟩ := two_cover (by decide) twelveLabels twelve_reach
  change L.index = 129035548370664 at hi
  exact ⟨L, hi, hg, hr, by norm_num [density, hi, Nat.factorial]⟩

end TruthMines.SimplexLatticeCoverings
