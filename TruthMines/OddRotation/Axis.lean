module

public import TruthMines.OddRotation.Walls

/-!
# Simultaneous avoidance on the initial positive ray
-/

@[expose] public section

namespace TruthMines.OddRotation

noncomputable section

def normal : V := ![0, 0, 0, 1]

theorem axis_mem (s : ℝ) : xAxis ∈ triple 0 0 s ∧ yAxis ∈ triple 0 0 s ∧
    extra s ∈ triple 0 0 s := by
  simp [xAxis, yAxis, extra]

theorem extra_eq (s : ℝ) : extra s = extra 0 + s • normal := by
  ext i
  fin_cases i <;> simp [extra, normal]

theorem all_axes (l : V →ₗ[ℝ] ℝ)
    (hx : l xAxis = 0) (hy : l yAxis = 0)
    (hk : l (extra 0) = 0) (hn : l normal = 0) : l = 0 := by
  apply LinearMap.ext
  intro v
  have hv : v = v 0 • xAxis + v 1 • yAxis + v 2 • extra 0 + v 3 • normal := by
    ext i
    fin_cases i <;> simp [xAxis, yAxis, extra, normal]
  rw [hv]
  simp only [map_add, map_smul, LinearMap.zero_apply, hx, hy, hk, hn, smul_zero, add_zero]

theorem generic_axis {ι : Type*} [Countable ι] (test : ι → V →ₗ[ℝ] ℝ)
    {p q : ℝ} (h : p < q) :
    ∃ s ∈ Set.Ioo p q, walls test (triple 0 0 s) = {i | test i = 0} := by
  obtain ⟨s, hs, he⟩ := avoid (fun i => test i (extra 0)) (fun i => test i normal) h
  refine ⟨s, hs, Set.ext fun i => ?_⟩
  change triple 0 0 s ≤ LinearMap.ker (test i) ↔ test i = 0
  constructor
  · intro hi
    obtain ⟨hx, hy, hw⟩ := axis_mem s
    have hh := LinearMap.mem_ker.mp (hi hw)
    rw [extra_eq s, map_add, map_smul, smul_eq_mul] at hh
    obtain ⟨hk, hn⟩ := he i hh
    exact all_axes _ (LinearMap.mem_ker.mp (hi hx)) (LinearMap.mem_ker.mp (hi hy)) hk hn
  · intro hi
    simp [hi]

end

end TruthMines.OddRotation
