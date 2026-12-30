module

public import TruthMines.Core.Geometry.Jung
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# A lens containing an isometric image of a diameter-one set

Take a farthest point from a Jung centre in the closure of the set. Reflect its
direction into the last coordinate and move that point to height two thirds.
-/

@[expose] public section

namespace TruthMines.Results.BorsukEightDimensionalCover

private abbrev E := EuclideanSpace ℝ (Fin 8)

/-- A bounded set of positive diameter at most one fits into the intersection
of the ball of radius two thirds and the unit ball about its north pole. -/
theorem exists_lens_isometry {A : Set (EuclideanSpace ℝ (Fin 8))}
    (hb : Bornology.IsBounded A) (hpos : 0 < Metric.diam A) (hd : Metric.diam A ≤ 1) :
    ∃ f : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8),
      Isometry f ∧ ∀ x ∈ A, ‖f x‖ ≤ 2 / 3 ∧
        ‖f x - (2 / 3 : ℝ) • EuclideanSpace.single (Fin.last 7) (1 : ℝ)‖ ≤ 1 := by
  classical
  have hn : A.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty.mp h, Metric.diam_empty] at hpos
    exact (lt_irrefl (0 : ℝ)) hpos
  let e : E := EuclideanSpace.single (Fin.last 7) (1 : ℝ)
  have he : ‖e‖ = 1 := by simp [e]
  obtain ⟨c, hc⟩ := Core.Geometry.Jung.jungs_theorem 8 (closure A) hn.closure hb.closure
  have hJ : Core.Geometry.Jung.jungsConstant 8 = 2 / 3 := by
    rw [Core.Geometry.Jung.jungsConstant, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  obtain ⟨q, hq, hmax⟩ := hb.isCompact_closure.exists_isMaxOn hn.closure
    (f := fun x => ‖x - c‖) (by fun_prop)
  let r := ‖q - c‖
  have hr : r ≤ 2 / 3 := by
    have h := hc hq
    rw [Metric.mem_closedBall, dist_eq_norm, hJ, Metric.diam_closure] at h
    linarith
  have hreflect : ‖q - c‖ = ‖r • e‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg (q - c)), he, mul_one]
  let U := (ℝ ∙ ((q - c) - r • e))ᗮ.reflection
  have hU : U (q - c) = r • e := Submodule.reflection_sub hreflect
  let f (x : E) := U (x - c) + (2 / 3 - r) • e
  have hf : Isometry f := by
    apply Isometry.of_dist_eq
    intro x y
    simp only [f, dist_add_right, U.dist_map, dist_sub_right]
  have hfq : f q = (2 / 3 : ℝ) • e := by
    simp only [f, hU, ← add_smul]
    congr 1
    ring
  refine ⟨f, hf, fun x hx => ⟨?_, ?_⟩⟩
  · calc
      ‖f x‖ ≤ ‖U (x - c)‖ + ‖(2 / 3 - r) • e‖ := norm_add_le _ _
      _ = ‖x - c‖ + (2 / 3 - r) := by
        rw [U.norm_map, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hr), he, mul_one]
      _ ≤ 2 / 3 := by
        have h : ‖x - c‖ ≤ r := hmax (subset_closure hx)
        linarith
  · change ‖f x - (2 / 3 : ℝ) • e‖ ≤ 1
    rw [← hfq, ← dist_eq_norm, hf.dist_eq]
    exact (Metric.dist_le_diam_of_mem hb.closure (subset_closure hx) hq).trans
      ((Metric.diam_closure A).le.trans hd)

end TruthMines.Results.BorsukEightDimensionalCover
