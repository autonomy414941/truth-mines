module

public import TruthMines.BorsukEightDimensionalCover.Cover
public import TruthMines.BorsukEightDimensionalCover.Lens
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # The 86-part Borsuk partition of an arbitrary bounded set in eight dimensions -/

public section

namespace TruthMines.BorsukEightDimensionalCover

open scoped Pointwise

/-- The fibers of the normalized lens coloring partition the original set. Empty fibers
allow fewer than 86 parts. The bound is on the diameter itself, including for nonclosed sets. -/
theorem borsuk_partition
    (A : Set (EuclideanSpace ℝ (Fin 8))) (hb : Bornology.IsBounded A)
    (hpos : 0 < Metric.diam A) :
    ∃ P : Fin 86 → Set (EuclideanSpace ℝ (Fin 8)), (⋃ i, P i) = A ∧
      Pairwise (fun i j => Disjoint (P i) (P j)) ∧
      ∀ i, Metric.diam (P i) ^ 2 ≤ (599677 / 600000 : ℝ) * Metric.diam A ^ 2 := by
  let D := Metric.diam A
  have hD : 0 < D := hpos
  let B := D⁻¹ • A
  have hB : Bornology.IsBounded B := (lipschitzWith_smul D⁻¹).isBounded_image hb
  have hunit : Metric.diam B = 1 := by
    rw [show B = D⁻¹ • A from rfl, diam_smul₀, Real.norm_of_nonneg (inv_nonneg.mpr hD.le)]
    exact inv_mul_cancel₀ hD.ne'
  obtain ⟨f, hf, hball⟩ := exists_lens_isometry hB (by rw [hunit]; norm_num) hunit.le
  obtain ⟨color, hcolor⟩ := lens_coloring
  let g (x : EuclideanSpace ℝ (Fin 8)) := color (f (D⁻¹ • x))
  let P (i : Fin 86) := {x ∈ A | g x = i}
  refine ⟨P, ?_, ?_, ?_⟩
  · ext x
    exact ⟨fun hx => (Set.mem_iUnion.mp hx).elim fun _ h => h.1,
      fun hx => Set.mem_iUnion.mpr ⟨g x, hx, rfl⟩⟩
  · intro i j hij
    exact Set.disjoint_left.mpr fun _ hi hj => hij (hi.2.symm.trans hj.2)
  · let c : ℝ := 599677 / 600000
    have hc : 0 ≤ c := by norm_num [c]
    intro i
    have hdiam : Metric.diam (P i) ≤ Real.sqrt c * D := by
      apply Metric.diam_le_of_forall_dist_le (mul_nonneg (Real.sqrt_nonneg _) hD.le)
      intro x hx y hy
      have hxB : D⁻¹ • x ∈ B := ⟨x, hx.1, rfl⟩
      have hyB : D⁻¹ • y ∈ B := ⟨y, hy.1, rfl⟩
      obtain ⟨rx, sx⟩ := hball _ hxB
      obtain ⟨ry, sy⟩ := hball _ hyB
      have hs := hcolor _ _ rx sx ry sy (hx.2.trans hy.2.symm)
      rw [hf.dist_eq, dist_eq_norm, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hD.le)] at hs
      have h : D⁻¹ * ‖x - y‖ ≤ Real.sqrt c := Real.le_sqrt_of_sq_le hs
      rw [mul_comm D⁻¹, ← div_eq_mul_inv, div_le_iff₀ hD] at h
      simpa only [dist_eq_norm] using h
    calc
      _ ≤ (Real.sqrt c * D)^2 := pow_le_pow_left₀ Metric.diam_nonneg hdiam 2
      _ = _ := by rw [mul_pow, Real.sq_sqrt hc]

end TruthMines.BorsukEightDimensionalCover
