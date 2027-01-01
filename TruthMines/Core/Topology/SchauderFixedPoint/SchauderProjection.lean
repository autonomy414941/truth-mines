/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.TotallyBounded
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Schauder ε-Net Projection Lemma and Mazur's Compactness Theorem

This module provides the two key infinite-dimensional compactness ingredients for Schauder's
fixed-point theorem:

1. **Schauder's ε-net projection (`schauderProj`)**: Given a finite `ε`-net `F : Finset E`
   covering a subset `S` of a real normed space `E`, the continuous partition-of-unity map
   `schauderProj F ε x = (∑ a ∈ F, max 0 (ε - ‖x - a‖))⁻¹ • ∑ a ∈ F, max 0 (ε - ‖x - a‖) • a`
   is continuous on `S`, takes values in `convexHull ℝ (F : Set E)`, and satisfies
   `‖schauderProj F ε x - x‖ < ε` for all `x ∈ S`.
2. **Mazur's Compactness Theorem**: In a real Banach space `E`, the closed convex hull
   `closure (convexHull ℝ S)` of any totally bounded (in particular, compact) set `S` is compact,
   derived directly from Mathlib's `TotallyBounded.convexHull`.

## References

* J. Schauder, *Der Fixpunktsatz in Funktionalräumen*, Studia Math. 2 (1930), 171–180.
* S. Mazur, *Über die kleinste konvexe Menge, die eine gegebene kompakte Menge enthält*,
  Studia Math. 2 (1930), 7–9.
* E. Zeidler, *Nonlinear Functional Analysis and its Applications I: Fixed-Point Theorems*,
  Springer (1986), Chapter 2, Lemma 2.5.
* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Springer (2001), Chapter 11.
-/

@[expose] public section

set_option autoImplicit false

open Set

namespace TruthMines.Core.Topology.SchauderFixedPoint

section SchauderProjection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Schauder ε-net projection associated with a finite set `F : Finset E` and radius `ε : ℝ`:
a continuous convex combination of the points of `F` weighted by `max 0 (ε - ‖x - a‖)`. -/
noncomputable def schauderProj (F : Finset E) (ε : ℝ) (x : E) : E :=
  (∑ a ∈ F, max 0 (ε - ‖x - a‖))⁻¹ • ∑ a ∈ F, max 0 (ε - ‖x - a‖) • a

omit [NormedSpace ℝ E] in
private lemma schauderWeight_nonneg (a : E) (ε : ℝ) (x : E) :
    0 ≤ max (0 : ℝ) (ε - ‖x - a‖) :=
  le_max_left 0 _

omit [NormedSpace ℝ E] in
private lemma schauderTotalWeight_pos {F : Finset E} {ε : ℝ} {x : E}
    (hx : x ∈ ⋃ a ∈ F, Metric.ball a ε) :
    0 < ∑ a ∈ F, max (0 : ℝ) (ε - ‖x - a‖) := by
  simp only [mem_iUnion, Metric.mem_ball, dist_eq_norm] at hx
  rcases hx with ⟨a₀, ha₀F, ha₀⟩
  refine Finset.sum_pos' (fun a _ => schauderWeight_nonneg a ε x) ⟨a₀, ha₀F, ?_⟩
  exact lt_of_lt_of_le (sub_pos.mpr ha₀) (le_max_right 0 _)

/-- The Schauder projection `schauderProj F ε` is continuous on any set `S` covered by the
`ε`-balls centered at `F`. -/
theorem schauderProj_continuousOn {F : Finset E} {ε : ℝ} {S : Set E}
    (hcover : S ⊆ ⋃ a ∈ F, Metric.ball a ε) :
    ContinuousOn (schauderProj F ε) S := by
  have hweight_cont : ∀ a : E, Continuous (fun x : E => max (0 : ℝ) (ε - ‖x - a‖)) := fun a =>
    continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).norm)
  have hdenom_cont : Continuous (fun x : E => ∑ a ∈ F, max (0 : ℝ) (ε - ‖x - a‖)) :=
    continuous_finsetSum F fun a _ => hweight_cont a
  have hnum_cont : Continuous (fun x : E => ∑ a ∈ F, max (0 : ℝ) (ε - ‖x - a‖) • a) :=
    continuous_finsetSum F fun a _ => (hweight_cont a).smul continuous_const
  have hinv_contOn : ContinuousOn (fun x : E => (∑ a ∈ F, max (0 : ℝ) (ε - ‖x - a‖))⁻¹) S :=
    hdenom_cont.continuousOn.inv₀ fun x hx => (schauderTotalWeight_pos (hcover hx)).ne'
  exact hinv_contOn.smul hnum_cont.continuousOn

/-- Every point `x` in the `ε`-neighborhood of `F` is mapped by `schauderProj F ε` into the
convex hull of `F`. -/
theorem schauderProj_mem_convexHull {F : Finset E} {ε : ℝ} {x : E}
    (hx : x ∈ ⋃ a ∈ F, Metric.ball a ε) :
    schauderProj F ε x ∈ convexHull ℝ (F : Set E) := by
  set W : ℝ := ∑ a ∈ F, max (0 : ℝ) (ε - ‖x - a‖)
  have hW : 0 < W := schauderTotalWeight_pos hx
  let w : E → ℝ := fun a => W⁻¹ * max (0 : ℝ) (ε - ‖x - a‖)
  have hw_nonneg : ∀ a ∈ F, 0 ≤ w a := fun a _ =>
    mul_nonneg (inv_nonneg.mpr hW.le) (schauderWeight_nonneg a ε x)
  have hw_sum : ∑ a ∈ F, w a = 1 := by
    simp only [w, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hW.ne'
  have hproj_eq : schauderProj F ε x = ∑ a ∈ F, w a • a := by
    simp only [schauderProj, W, w, Finset.smul_sum, smul_smul]
  rw [hproj_eq]
  exact (convex_convexHull ℝ (F : Set E)).sum_mem hw_nonneg hw_sum
    fun a ha => subset_convexHull ℝ (F : Set E) (Finset.mem_coe.mpr ha)

/-- Approximation bound for the Schauder projection: `‖schauderProj F ε x - x‖ < ε` whenever
`x` lies within distance `ε` of some point of `F`. -/
theorem norm_schauderProj_sub_lt {F : Finset E} {ε : ℝ} {x : E}
    (hx : x ∈ ⋃ a ∈ F, Metric.ball a ε) :
    ‖schauderProj F ε x - x‖ < ε := by
  set W : ℝ := ∑ a ∈ F, max (0 : ℝ) (ε - ‖x - a‖)
  have hW : 0 < W := schauderTotalWeight_pos hx
  let w : E → ℝ := fun a => W⁻¹ * max (0 : ℝ) (ε - ‖x - a‖)
  have hw_nonneg : ∀ a ∈ F, 0 ≤ w a := fun a _ =>
    mul_nonneg (inv_nonneg.mpr hW.le) (schauderWeight_nonneg a ε x)
  have hw_sum : ∑ a ∈ F, w a = 1 := by
    simp only [w, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hW.ne'
  have hdiff : schauderProj F ε x - x = ∑ a ∈ F, w a • (a - x) := by
    have h1 : schauderProj F ε x = ∑ a ∈ F, w a • a := by
      simp only [schauderProj, W, w, Finset.smul_sum, smul_smul]
    have h2 : x = ∑ a ∈ F, w a • x := by
      rw [← Finset.sum_smul, hw_sum, one_smul]
    rw [h1]
    conv_lhs => rw [h2]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_sub]
  have hnorm_le : ‖schauderProj F ε x - x‖ ≤ ∑ a ∈ F, w a * ‖x - a‖ := by
    rw [hdiff]
    calc
      ‖∑ a ∈ F, w a • (a - x)‖ ≤ ∑ a ∈ F, ‖w a • (a - x)‖ := norm_sum_le F _
      _ = ∑ a ∈ F, w a * ‖x - a‖ := by
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [norm_smul, Real.norm_of_nonneg (hw_nonneg a ha), norm_sub_rev]
  have hterm_le : ∀ a ∈ F, w a * ‖x - a‖ ≤ w a * ε := by
    intro a ha
    by_cases hlt : ‖x - a‖ < ε
    · exact mul_le_mul_of_nonneg_left hlt.le (hw_nonneg a ha)
    · have h0 : max (0 : ℝ) (ε - ‖x - a‖) = 0 := max_eq_left (by linarith)
      simp [w, h0]
  simp only [mem_iUnion, Metric.mem_ball, dist_eq_norm] at hx
  rcases hx with ⟨a₀, ha₀F, ha₀⟩
  have hwa₀_pos : 0 < w a₀ :=
    mul_pos (inv_pos.mpr hW) (lt_of_lt_of_le (sub_pos.mpr ha₀) (le_max_right 0 _))
  have hterm_lt : w a₀ * ‖x - a₀‖ < w a₀ * ε :=
    mul_lt_mul_of_pos_left ha₀ hwa₀_pos
  have hsum_lt : ∑ a ∈ F, w a * ‖x - a‖ < ∑ a ∈ F, w a * ε :=
    Finset.sum_lt_sum hterm_le ⟨a₀, ha₀F, hterm_lt⟩
  have hrhs : ∑ a ∈ F, w a * ε = ε := by
    rw [← Finset.sum_mul, hw_sum, one_mul]
  exact lt_of_le_of_lt hnorm_le (hrhs ▸ hsum_lt)

/-- **Schauder ε-Net Projection Lemma** for a compact set: for any compact subset `S` of a real
normed space `E` and any `ε > 0`, there exists a finite subset `F ⊆ S` whose Schauder projection
`schauderProj F ε` is continuous on `S`, maps `S` into `convexHull ℝ (F : Set E)`, and moves
every point of `S` by strictly less than `ε`. -/
theorem exists_schauderProj_of_isCompact {S : Set E} (hS : IsCompact S) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset E,
      (F : Set E) ⊆ S ∧
      S ⊆ ⋃ a ∈ F, Metric.ball a ε ∧
      ContinuousOn (schauderProj F ε) S ∧
      (∀ x ∈ S, schauderProj F ε x ∈ convexHull ℝ (F : Set E)) ∧
      (∀ x ∈ S, ‖schauderProj F ε x - x‖ < ε) := by
  classical
  have hopen : ∀ a : S, IsOpen (Metric.ball (a : E) ε) := fun _ => Metric.isOpen_ball
  have hcov : S ⊆ ⋃ a : S, Metric.ball (a : E) ε := fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hε⟩
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover (fun a : S => Metric.ball (a : E) ε) hopen hcov
  let F : Finset E := t.image Subtype.val
  have hF_sub : (F : Set E) ⊆ S := by
    intro a ha
    rcases Finset.mem_image.mp (Finset.mem_coe.mp ha) with ⟨b, _, rfl⟩
    exact b.2
  have hcover : S ⊆ ⋃ a ∈ F, Metric.ball a ε := by
    intro x hx
    have hx' := ht hx
    simp only [mem_iUnion] at hx' ⊢
    rcases hx' with ⟨b, hbt, hxb⟩
    exact ⟨b.1, Finset.mem_image_of_mem Subtype.val hbt, hxb⟩
  exact ⟨F, hF_sub, hcover, schauderProj_continuousOn hcover,
    fun x hx => schauderProj_mem_convexHull (hcover hx),
    fun x hx => norm_schauderProj_sub_lt (hcover hx)⟩

end SchauderProjection

section MazurCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Mazur's Compactness Theorem (totally bounded form):** In a real Banach space, the closed
convex hull of a totally bounded set is compact. Built directly on Mathlib's
`TotallyBounded.convexHull`. -/
theorem isCompact_closure_convexHull_of_totallyBounded {S : Set E} (hS : TotallyBounded S) :
    IsCompact (closure (convexHull ℝ S)) :=
  isCompact_iff_totallyBounded_isComplete.mpr ⟨hS.convexHull.closure, isClosed_closure.isComplete⟩

/-- **Mazur's Compactness Theorem (compact form):** In a real Banach space, the closed convex
hull of a compact set is compact. -/
theorem isCompact_closure_convexHull_of_isCompact {S : Set E} (hS : IsCompact S) :
    IsCompact (closure (convexHull ℝ S)) :=
  isCompact_closure_convexHull_of_totallyBounded hS.totallyBounded

end MazurCompactness

end TruthMines.Core.Topology.SchauderFixedPoint
