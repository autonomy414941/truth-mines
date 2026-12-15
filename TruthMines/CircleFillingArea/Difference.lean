module

public import TruthMines.CircleFillingArea.Grid
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# Scaled differences in moving grid cells

A fixed point need not be the center of the grid cells that contain it.
Differentiability at that point still controls the quotient between two
corners. The estimate uses the distance of each corner from the fixed point.
-/

@[expose] public noncomputable section

open Set Filter Topology
open scoped NNReal

namespace TruthMines.CircleFillingArea.Grid

def vertex (n : ℕ) (x r : Plane) : Plane :=
  (coord n (index n x).1, coord n (index n x).2) + (n : ℝ)⁻¹ • r

lemma scaled_vertex_sub {n : ℕ} (hn : 0 < n) (x r s : Plane) :
    (n : ℝ) • (vertex n x r - vertex n x s) = r - s := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [vertex, vertex, add_sub_add_left_eq_sub, ← smul_sub, smul_inv_smul₀ hn']

private lemma coord_close {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 ≤ t) :
    ‖coord n ⌊t * n⌋₊ - t‖ ≤ (n : ℝ)⁻¹ := by
  have hn' : 0 < (n : ℝ) := by positivity
  have hl := Nat.floor_le (mul_nonneg ht hn'.le)
  have hu := Nat.lt_floor_add_one (t * n)
  rw [Real.norm_eq_abs, abs_le, coord, ← one_div]
  constructor
  · rw [← neg_div, le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le, ← sub_div, le_div_iff₀ hn']
    linarith
  · exact (sub_nonpos.mpr ((div_le_iff₀ hn').2 hl)).trans (by positivity)

lemma vertex_close {n : ℕ} (hn : 0 < n) {x : Plane} (hx : x ∈ square) (r : Plane) :
    ‖vertex n x r - x‖ ≤ (n : ℝ)⁻¹ * (1 + ‖r‖) := by
  rw [vertex, add_sub_right_comm, mul_add, mul_one]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Prod.norm_def]
    exact max_le (coord_close hn hx.1.1) (coord_close hn hx.2.1)
  · rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]

lemma tendsto_vertex {x : Plane} (hx : x ∈ square) (r : Plane) :
    Tendsto (fun n : ℕ ↦ vertex n x r) atTop (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * (1 + ‖r‖)) atTop (𝓝 0) := by
    simpa using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).mul_const (1 + ‖r‖)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop 0).mono fun _ hn ↦ vertex_close hn hx r)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Difference quotient between points in a common cell, in units of the mesh. -/
def slope (f : Plane → E) (x r s : Plane) (n : ℕ) : E :=
  (n : ℝ) • (f (vertex n x r) - f (vertex n x s))

private lemma tendsto_scaled_error {x : Plane} (hx : x ∈ square) (r : Plane)
    {f : Plane → E} {L : Plane →L[ℝ] E} (hf : HasFDerivAt f L x) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) •
      (f (vertex n x r) - f x - L (vertex n x r - x))) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let c := ε / (2 * (1 + ‖r‖))
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [eventually_gt_atTop 0, (tendsto_vertex hx r).eventually (hf.isLittleO.def hc)]
    with n hn herr
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg n)]
  have hn' : 0 < (n : ℝ) := by positivity
  calc
    _ ≤ (n : ℝ) * (c * ((n : ℝ)⁻¹ * (1 + ‖r‖))) :=
      mul_le_mul_of_nonneg_left
        (herr.trans (mul_le_mul_of_nonneg_left (vertex_close hn hx r) hc.le)) hn'.le
    _ = ε / 2 := by
      unfold c
      have hp : 0 < 1 + ‖r‖ := by positivity
      field_simp
    _ < ε := by linarith

/-- At every differentiability point the two-corner quotient recovers the
linear map on the difference of the fixed offsets. -/
theorem tendsto_slope {x : Plane} (hx : x ∈ square) (r s : Plane)
    {f : Plane → E} {L : Plane →L[ℝ] E} (hf : HasFDerivAt f L x) :
    Tendsto (slope f x r s) atTop (𝓝 (L (r - s))) := by
  have h := ((tendsto_scaled_error hx r hf).sub (tendsto_scaled_error hx s hf)).add
    (tendsto_const_nhds (x := L (r - s)))
  rw [sub_zero, zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  dsimp only [slope]
  rw [← scaled_vertex_sub hn x r s, map_smul, map_sub, map_sub, map_sub]
  module

theorem norm_slope_le {f : Plane → E} {K : ℝ≥0} (hf : LipschitzWith K f)
    {n : ℕ} (hn : 0 < n) (x r s : Plane) :
    ‖slope f x r s n‖ ≤ K * ‖r - s‖ := by
  rw [slope, norm_smul]
  refine (mul_le_mul_of_nonneg_left (hf.norm_sub_le _ _) (norm_nonneg (n : ℝ))).trans ?_
  rw [mul_left_comm, ← norm_smul, scaled_vertex_sub hn]

end TruthMines.CircleFillingArea.Grid
