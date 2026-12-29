module

public import TruthMines.Results.ZetaMultiplicity.Frequencies
import Mathlib.Tactic.Linarith

/-! # A sampling grid at the scale of the mean spacing -/

@[expose] public noncomputable section

open Finset Real Filter

namespace TruthMines.ZetaMultiplicity

/-- The mesh is between `1 / log T` and `2 / log T`. -/
structure Resolution (N : ℕ) (T : ℝ) : Prop where
  pos : 0 < N
  three : 3 ≤ T
  lo : mesh N ≤ log T
  hi : log T ≤ 2 * mesh N

theorem resolutions (n : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∃ N : ℕ, n ≤ N ∧ Resolution N T := by
  filter_upwards [eventually_ge_atTop 3,
    tendsto_log_atTop.eventually (eventually_ge_atTop (64 * (n + 1 : ℝ)))] with T hT hn
  let N := ⌊log T / 64⌋₊
  have hp : (0 : ℝ) ≤ log T / 64 := by linarith
  have h : n+1 ≤ N := (Nat.le_floor_iff hp).mpr (by push_cast; linarith)
  have hl : (N : ℝ) ≤ log T / 64 := Nat.floor_le hp
  have hu : log T / 64 < N + 1 := Nat.lt_floor_add_one _
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  exact ⟨N, by omega, by omega, hT, by unfold mesh; linarith, by unfold mesh; linarith⟩

/-- Number of samples, counting the left endpoint. -/
def span (N : ℕ) (T : ℝ) : ℕ := ⌊2 * T * mesh N⌋₊ + 1

/-- Left endpoint index of the cell containing the ordinate `t`. -/
def cell (N : ℕ) (T t : ℝ) : ℕ := ⌊(t + T) * mesh N⌋₊

variable {N : ℕ} {T t u : ℝ}

theorem Resolution.mesh_one (h : Resolution N T) : 1 ≤ mesh N :=
  le_trans (by norm_num) (mesh_le h.pos)

theorem Resolution.span_le (h : Resolution N T) :
    (span N T : ℝ) ≤ 3 * T * mesh N := by
  have hp := mesh_pos h.pos
  have ht := h.three
  unfold span
  push_cast
  linarith [Nat.floor_le (show 0 ≤ 2*T*mesh N by positivity),
    mul_le_mul_of_nonneg_left h.mesh_one (show 0 ≤ T by linarith)]

theorem Resolution.cell_mem (h : Resolution N T) (ht : |t| ≤ T) :
    cell N T t ∈ range (span N T) := by
  rw [mem_range, span, cell, Nat.lt_succ_iff]
  exact Nat.floor_mono (mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp ht).2])
    (mesh_pos h.pos).le)

theorem Resolution.grid_le (h : Resolution N T) {k : ℕ} (hk : k ∈ range (span N T)) :
    |grid N T k| ≤ T := by
  rw [mem_range, span, Nat.lt_succ_iff] at hk
  have hp := mesh_pos h.pos
  have ht := h.three
  have hu := (Nat.le_floor_iff (by positivity : 0 ≤ 2*T*mesh N)).mp hk
  rw [grid, abs_le]
  constructor
  · exact le_add_of_nonneg_right (by positivity)
  linarith [(div_le_iff₀ hp).mpr hu]

theorem Resolution.cell_bounds (h : Resolution N T) (ht : |t| ≤ T) :
    (cell N T t : ℝ) ≤ (t+T) * mesh N ∧ (t+T) * mesh N < cell N T t + 1 :=
  ⟨Nat.floor_le (mul_nonneg (by linarith [(abs_le.mp ht).1]) (mesh_pos h.pos).le),
    Nat.lt_floor_add_one _⟩

theorem Resolution.near (h : Resolution N T) (ht : |t| ≤ T) :
    N * |grid N T (cell N T t) - t| ≤ 1 / 2 ∧ |grid N T (cell N T t) - t| ≤ 1 := by
  obtain ⟨ha, hb⟩ := h.cell_bounds ht
  have hp := mesh_pos h.pos
  have he : |grid N T (cell N T t) - t| * mesh N ≤ 1 := by
    rw [← abs_of_pos hp, ← abs_mul, abs_le, grid]
    constructor <;> field_simp <;> linarith
  have h1 := mul_le_mul_of_nonneg_left h.mesh_one (abs_nonneg (grid N T (cell N T t) - t))
  constructor
  · unfold mesh at he
    linarith
  · linarith

theorem Resolution.away (h : Resolution N T) (ht : |t| ≤ T) (hl : 3 < |t|) :
    2 ≤ |grid N T (cell N T t)| := by
  linarith [(h.near ht).2, abs_abs_sub_abs_le_abs_sub (grid N T (cell N T t)) t,
    neg_le_abs (|grid N T (cell N T t)| - |t|)]

private lemma Resolution.gap (h : Resolution N T) (ht : |t| ≤ T) (hu : |u| ≤ T)
    (hc : cell N T t + 2 ≤ cell N T u) : 1 ≤ log T * |t-u| := by
  have h' : (cell N T t:ℝ) + 2 ≤ cell N T u := by exact_mod_cast hc
  have he : 1 ≤ mesh N * (u-t) := by
    linarith [(h.cell_bounds ht).2, (h.cell_bounds hu).1]
  rw [abs_sub_comm]
  exact he.trans ((mul_le_mul_of_nonneg_left (le_abs_self _) (mesh_pos h.pos).le).trans
    (mul_le_mul_of_nonneg_right h.lo (abs_nonneg _)))

theorem Resolution.separated (h : Resolution N T) (ht : |t| ≤ T) (hu : |u| ≤ T)
    (hne : cell N T t ≠ cell N T u) (hp : cell N T t % 2 = cell N T u % 2) :
    1 ≤ log T * |t-u| := by
  rcases lt_or_gt_of_ne hne with hh | hh
  · exact h.gap ht hu (by omega)
  rw [abs_sub_comm]
  exact h.gap hu ht (by omega)

end TruthMines.ZetaMultiplicity
