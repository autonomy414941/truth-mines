/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Tactic.Linarith
import TruthMines.Core.Topology.BrouwerFixedPoint

/-!
# Metric Projection onto Closed Convex Sets and Compact-Convex Brouwer Fixed-Point Theorem

This module constructs the nearest-point (metric) projection onto a nonempty complete convex
subset of a real inner product space directly from Mathlib's Hilbert projection theorem
(`exists_norm_eq_iInf_of_complete_convex` and `norm_eq_iInf_iff_real_inner_le_zero`), proves its
variational characterization, retraction property, and non-expansiveness, and combines it with
`TruthMines.Core.Topology.BrouwerFixedPoint.brouwer_fixed_point_box` to establish the general
finite-dimensional compact-convex Brouwer fixed-point theorem.

## Main definitions and theorems

* `nearestPointProj`: The unique closest point in a nonempty complete convex subset `K` of a real
  inner product space `H`.
* `nearestPointProj_inner_le_zero`: Variational inequality `⟪x - P x, y - P x⟫_ℝ ≤ 0` for `y ∈ K`.
* `nearestPointProj_nonexpansive`, `nearestPointProj_lipschitzWith`,
  `nearestPointProj_continuous`: Metric projection onto a convex set is `1`-Lipschitz.
* `brouwer_fixed_point_of_compact_convex`: Every continuous self-map of a nonempty compact convex
  subset of a finite-dimensional Hausdorff real topological vector space (in particular, any
  finite-dimensional real normed space) has a fixed point.
* `brouwer_fixed_point_closedBall`: Brouwer fixed-point theorem for closed balls in any
  finite-dimensional real normed space.

## References

* E. Zeidler, *Nonlinear Functional Analysis and its Applications I: Fixed-Point Theorems*,
  Springer (1986), Chapter 2, Theorem 2.A.
* A. Granas and J. Dugundji, *Fixed Point Theory*, Springer (2003), Chapter II, §6.
-/

@[expose] public section

set_option autoImplicit false

open scoped InnerProductSpace
open Set

namespace TruthMines.Core.Topology.SchauderFixedPoint

section NearestPointProjection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The nearest-point (metric) projection onto a nonempty complete convex subset `K` of a real
inner product space `H`, built directly on Mathlib's `exists_norm_eq_iInf_of_complete_convex`. -/
noncomputable def nearestPointProj {K : Set H}
    (hK_ne : K.Nonempty) (hK_comp : IsComplete K) (hK_conv : Convex ℝ K) (x : H) : H :=
  (exists_norm_eq_iInf_of_complete_convex hK_ne hK_comp hK_conv x).choose

lemma nearestPointProj_mem {K : Set H}
    (hK_ne : K.Nonempty) (hK_comp : IsComplete K) (hK_conv : Convex ℝ K) (x : H) :
    nearestPointProj hK_ne hK_comp hK_conv x ∈ K :=
  (exists_norm_eq_iInf_of_complete_convex hK_ne hK_comp hK_conv x).choose_spec.1

lemma nearestPointProj_norm_eq_iInf {K : Set H}
    (hK_ne : K.Nonempty) (hK_comp : IsComplete K) (hK_conv : Convex ℝ K) (x : H) :
    ‖x - nearestPointProj hK_ne hK_comp hK_conv x‖ = ⨅ w : K, ‖x - (w : H)‖ :=
  (exists_norm_eq_iInf_of_complete_convex hK_ne hK_comp hK_conv x).choose_spec.2

lemma nearestPointProj_norm_le {K : Set H}
    (hK_ne : K.Nonempty) (hK_comp : IsComplete K) (hK_conv : Convex ℝ K)
    (x : H) {y : H} (hy : y ∈ K) :
    ‖x - nearestPointProj hK_ne hK_comp hK_conv x‖ ≤ ‖x - y‖ := by
  rw [nearestPointProj_norm_eq_iInf]
  exact ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => norm_nonneg _⟩ (⟨y, hy⟩ : K)

/-- Variational inequality characterizing the metric projection onto a convex set:
`⟪x - P x, y - P x⟫_ℝ ≤ 0` for all `y ∈ K`. -/
theorem nearestPointProj_inner_le_zero {K : Set H}
    (hK_ne : K.Nonempty) (hK_comp : IsComplete K) (hK_conv : Convex ℝ K)
    (x : H) {y : H} (hy : y ∈ K) :
    ⟪x - nearestPointProj hK_ne hK_comp hK_conv x,
      y - nearestPointProj hK_ne hK_comp hK_conv x⟫_ℝ ≤ 0 := by
  have hmem := nearestPointProj_mem hK_ne hK_comp hK_conv x
  have hmin := nearestPointProj_norm_eq_iInf hK_ne hK_comp hK_conv x
  exact (norm_eq_iInf_iff_real_inner_le_zero hK_conv hmem).mp hmin y hy

/-- Uniqueness characterization of the metric projection via the variational inequality. -/
theorem nearestPointProj_eq_iff {K : Set H}
    (hK_ne : K.Nonempty) (hK_comp : IsComplete K) (hK_conv : Convex ℝ K)
    (x : H) {y : H} (hy : y ∈ K) :
    nearestPointProj hK_ne hK_comp hK_conv x = y ↔ ∀ w ∈ K, ⟪x - y, w - y⟫_ℝ ≤ 0 := by
  constructor
  · rintro rfl w hw
    exact nearestPointProj_inner_le_zero hK_ne hK_comp hK_conv x hw
  · intro hvar
    set p := nearestPointProj hK_ne hK_comp hK_conv x
    have hp : p ∈ K := nearestPointProj_mem hK_ne hK_comp hK_conv x
    have h1 : ⟪x - p, y - p⟫_ℝ ≤ 0 := nearestPointProj_inner_le_zero hK_ne hK_comp hK_conv x hy
    have h2 : ⟪x - y, p - y⟫_ℝ ≤ 0 := hvar p hp
    have h3 : ⟪y - p, y - p⟫_ℝ ≤ 0 := by
      have h2' : 0 ≤ ⟪x - y, y - p⟫_ℝ := by
        have : p - y = -(y - p) := by abel
        rw [this, inner_neg_right] at h2
        linarith
      calc
        ⟪y - p, y - p⟫_ℝ = ⟪(x - p) - (x - y), y - p⟫_ℝ := by congr 1; abel
        _ = ⟪x - p, y - p⟫_ℝ - ⟪x - y, y - p⟫_ℝ := inner_sub_left _ _ _
        _ ≤ 0 := by linarith
    have hnorm : ‖y - p‖ ^ 2 ≤ 0 := by
      rwa [real_inner_self_eq_norm_sq] at h3
    have hzero : ‖y - p‖ = 0 := by nlinarith [norm_nonneg (y - p)]
    exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

/-- Retraction property: the metric projection fixes every point of `K`. -/
theorem nearestPointProj_eq_self {K : Set H}
    (hK_ne : K.Nonempty) (hK_comp : IsComplete K) (hK_conv : Convex ℝ K)
    {x : H} (hx : x ∈ K) :
    nearestPointProj hK_ne hK_comp hK_conv x = x := by
  have hle := nearestPointProj_norm_le hK_ne hK_comp hK_conv x hx
  rw [sub_self, norm_zero] at hle
  have hzero : ‖x - nearestPointProj hK_ne hK_comp hK_conv x‖ = 0 :=
    le_antisymm hle (norm_nonneg _)
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

theorem nearestPointProj_idempotent {K : Set H}
    (hK_ne : K.Nonempty) (hK_comp : IsComplete K) (hK_conv : Convex ℝ K) (x : H) :
    nearestPointProj hK_ne hK_comp hK_conv (nearestPointProj hK_ne hK_comp hK_conv x) =
      nearestPointProj hK_ne hK_comp hK_conv x :=
  nearestPointProj_eq_self hK_ne hK_comp hK_conv (nearestPointProj_mem hK_ne hK_comp hK_conv x)

/-- Non-expansiveness of the metric projection onto a complete convex set. -/
theorem nearestPointProj_nonexpansive {K : Set H}
    (hK_ne : K.Nonempty) (hK_comp : IsComplete K) (hK_conv : Convex ℝ K) (x y : H) :
    ‖nearestPointProj hK_ne hK_comp hK_conv x - nearestPointProj hK_ne hK_comp hK_conv y‖ ≤
      ‖x - y‖ := by
  set px := nearestPointProj hK_ne hK_comp hK_conv x
  set py := nearestPointProj hK_ne hK_comp hK_conv y
  have hpx : px ∈ K := nearestPointProj_mem hK_ne hK_comp hK_conv x
  have hpy : py ∈ K := nearestPointProj_mem hK_ne hK_comp hK_conv y
  have h1 : ⟪x - px, py - px⟫_ℝ ≤ 0 := nearestPointProj_inner_le_zero hK_ne hK_comp hK_conv x hpy
  have h2 : ⟪y - py, px - py⟫_ℝ ≤ 0 := nearestPointProj_inner_le_zero hK_ne hK_comp hK_conv y hpx
  have h1' : ⟪px - x, px - py⟫_ℝ ≤ 0 := by
    have ha : px - x = -(x - px) := by abel
    have hb : px - py = -(py - px) := by abel
    rw [ha, hb, inner_neg_left, inner_neg_right, neg_neg]
    exact h1
  have hinner : ‖px - py‖ ^ 2 ≤ ⟪x - y, px - py⟫_ℝ := by
    calc
      ‖px - py‖ ^ 2 = ⟪px - py, px - py⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
      _ = ⟪(px - x) + (x - y) + (y - py), px - py⟫_ℝ := by congr 1; abel
      _ = ⟪px - x, px - py⟫_ℝ + ⟪x - y, px - py⟫_ℝ + ⟪y - py, px - py⟫_ℝ := by
        rw [inner_add_left, inner_add_left]
      _ ≤ ⟪x - y, px - py⟫_ℝ := by linarith
  have hcs : ⟪x - y, px - py⟫_ℝ ≤ ‖x - y‖ * ‖px - py‖ := real_inner_le_norm (x - y) (px - py)
  have hsq : ‖px - py‖ ^ 2 ≤ ‖x - y‖ * ‖px - py‖ := le_trans hinner hcs
  by_cases h0 : ‖px - py‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖px - py‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- The metric projection onto a complete convex set is `1`-Lipschitz. -/
theorem nearestPointProj_lipschitzWith {K : Set H}
    (hK_ne : K.Nonempty) (hK_comp : IsComplete K) (hK_conv : Convex ℝ K) :
    LipschitzWith 1 (nearestPointProj hK_ne hK_comp hK_conv) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  simpa [dist_eq_norm, one_mul] using nearestPointProj_nonexpansive hK_ne hK_comp hK_conv x y

/-- The metric projection onto a complete convex set is continuous. -/
theorem nearestPointProj_continuous {K : Set H}
    (hK_ne : K.Nonempty) (hK_comp : IsComplete K) (hK_conv : Convex ℝ K) :
    Continuous (nearestPointProj hK_ne hK_comp hK_conv) :=
  (nearestPointProj_lipschitzWith hK_ne hK_comp hK_conv).continuous

end NearestPointProjection

section CompactConvexBrouwer

/-- **General Finite-Dimensional Compact-Convex Brouwer Fixed-Point Theorem.**
Every continuous self-map `f` of a nonempty compact convex subset `K` of a finite-dimensional
Hausdorff real topological vector space `E` (in particular, any finite-dimensional real normed
space) has a fixed point in `K`. -/
theorem brouwer_fixed_point_of_compact_convex
    {E : Type*} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E]
    [Module ℝ E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK_ne : K.Nonempty) (hK_compact : IsCompact K) (hK_conv : Convex ℝ K)
    {f : E → E} (hf_cont : ContinuousOn f K) (hf_maps : MapsTo f K K) :
    ∃ x ∈ K, f x = x := by
  let d := Module.finrank ℝ E
  let e₁ : E ≃L[ℝ] EuclideanSpace ℝ (Fin d) := toEuclidean
  let K₁ : Set (EuclideanSpace ℝ (Fin d)) := e₁ '' K
  have hK₁_ne : K₁.Nonempty := hK_ne.image e₁
  have hK₁_compact : IsCompact K₁ := hK_compact.image e₁.continuous
  have hK₁_comp : IsComplete K₁ := hK₁_compact.isComplete
  have hK₁_conv : Convex ℝ K₁ := hK_conv.linear_image e₁.toLinearMap
  let P : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    nearestPointProj hK₁_ne hK₁_comp hK₁_conv
  have hP_mem : ∀ y, P y ∈ K₁ := nearestPointProj_mem hK₁_ne hK₁_comp hK₁_conv
  have hP_cont : Continuous P := nearestPointProj_continuous hK₁_ne hK₁_comp hK₁_conv
  have hsymm_mem : ∀ y, e₁.symm (P y) ∈ K := by
    intro y
    rcases hP_mem y with ⟨x, hx, hxy⟩
    simpa [← hxy] using hx
  let g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun y => e₁ (f (e₁.symm (P y)))
  have hg_cont : Continuous g :=
    e₁.continuous.comp
      (hf_cont.comp_continuous (e₁.symm.continuous.comp hP_cont) hsymm_mem)
  have hg_mem : ∀ y, g y ∈ K₁ := fun y => ⟨f (e₁.symm (P y)), hf_maps (hsymm_mem y), rfl⟩
  let e₂ : EuclideanSpace ℝ (Fin d) ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  let h : (Fin d → ℝ) → (Fin d → ℝ) := fun u => e₂ (g (e₂.symm u))
  have hh_cont : Continuous h := e₂.continuous.comp (hg_cont.comp e₂.symm.continuous)
  have hK₂_bdd : Bornology.IsBounded (e₂ '' K₁) := (hK₁_compact.image e₂.continuous).isBounded
  obtain ⟨C, hC⟩ := hK₂_bdd.subset_closedBall (0 : Fin d → ℝ)
  let R : ℝ := max C 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hh_maps : ∀ u, (∀ i, |u i| ≤ R) → ∀ i, |h u i| ≤ R := by
    intro u _ i
    have hmem : h u ∈ e₂ '' K₁ := ⟨g (e₂.symm u), hg_mem (e₂.symm u), rfl⟩
    have hnorm : ‖h u‖ ≤ C := by
      have hball := hC hmem
      simpa [Metric.mem_closedBall, dist_zero_right] using hball
    have hi : |h u i| ≤ ‖h u‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (h u) i
    exact le_trans hi (le_trans hnorm (le_max_left C 1))
  obtain ⟨u, _, hhu⟩ :=
    TruthMines.Core.Topology.BrouwerFixedPoint.brouwer_fixed_point_box hR hh_cont hh_maps
  let y : EuclideanSpace ℝ (Fin d) := e₂.symm u
  have hgy : g y = y := by
    have : e₂ (g y) = e₂ y := by
      simpa [h, y] using hhu
    exact e₂.injective this
  have hy_mem : y ∈ K₁ := hgy ▸ hg_mem y
  have hPy : P y = y := nearestPointProj_eq_self hK₁_ne hK₁_comp hK₁_conv hy_mem
  refine ⟨e₁.symm y, ?_, ?_⟩
  · rcases hy_mem with ⟨x, hx, hxy⟩
    simpa [← hxy] using hx
  · apply e₁.injective
    have : e₁ (f (e₁.symm (P y))) = y := hgy
    rw [hPy] at this
    simpa using this

/-- **Closed-Ball Brouwer Fixed-Point Theorem** in any finite-dimensional real normed space. -/
theorem brouwer_fixed_point_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {c : E} {r : ℝ} (hr : 0 ≤ r)
    {f : E → E} (hf_cont : ContinuousOn f (Metric.closedBall c r))
    (hf_maps : MapsTo f (Metric.closedBall c r) (Metric.closedBall c r)) :
    ∃ x ∈ Metric.closedBall c r, f x = x :=
  brouwer_fixed_point_of_compact_convex
    (Metric.nonempty_closedBall.mpr hr)
    (isCompact_closedBall c r)
    (convex_closedBall c r)
    hf_cont hf_maps

end CompactConvexBrouwer

end TruthMines.Core.Topology.SchauderFixedPoint
