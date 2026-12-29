module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SphereCharts
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# Quantitative late-collar correction

The two output channels may have different regularities. Put their norms on a
product and measure the nonlinear error after application of the block inverse.
The radius and inverse norm are allowed to depend on the target spin.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped NNReal

namespace TruthMines.SubextremalKerrHorizonGluing

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The iteration subtracts the correction computed by the stationary linearization. -/
def collarStep (L : E ≃L[ℝ] F) (R : E → F) (x : E) : E :=
  x - L.symm (R x)

/-- A small constant error and a Lipschitz remainder give a unique correction
in the prescribed ball, with a convergent iteration starting from zero. -/
theorem collarCorrection (L : E ≃L[ℝ] F) (R : E → F) {r : ℝ} (hr : 0 ≤ r)
    (hsmall : ‖L.symm (R 0)‖ ≤ r / 2)
    (herr : ∀ x ∈ closedBall (0 : E) r, ∀ y ∈ closedBall (0 : E) r,
      ‖L.symm (R x - R y - L (x - y))‖ ≤ ‖x - y‖ / 2) :
    ∃ x ∈ closedBall (0 : E) r, R x = 0 ∧ ‖x‖ ≤ 2 * ‖L.symm (R 0)‖ ∧
      Tendsto (fun n : ℕ => (collarStep L R)^[n] 0) atTop (𝓝 x) ∧
      ∀ y ∈ closedBall (0 : E) r, R y = 0 → y = x := by
  let f := collarStep L R
  let S := closedBall (0 : E) r
  have h0 : (0 : E) ∈ S := mem_closedBall_self hr
  have hnorm : ‖f 0‖ = ‖L.symm (R 0)‖ := by simp [f, collarStep]
  have hdist : ∀ x ∈ S, ∀ y ∈ S, ‖f x - f y‖ ≤ ‖x - y‖ / 2 := by
    intro x hx y hy
    have he : f x - f y = -L.symm (R x - R y - L (x - y)) := by
      simp only [f, collarStep, map_sub, L.symm_apply_apply]
      abel
    rw [he, norm_neg]
    exact herr x hx y hy
  have hbound : ∀ x ∈ S, ‖f x‖ ≤ ‖x‖ / 2 + ‖L.symm (R 0)‖ := by
    intro x hx
    have h := hdist x hx 0 h0
    rw [sub_zero] at h
    exact (norm_le_norm_sub_add (f x) (f 0)).trans (add_le_add h hnorm.le)
  have hmaps : MapsTo f S S := by
    intro x hx
    have hx' : ‖x‖ ≤ r := by simpa [S, mem_closedBall] using hx
    show dist (f x) 0 ≤ r
    rw [dist_zero_right]
    linarith [hbound x hx]
  have hc : ContractingWith (1 / 2 : ℝ≥0) (hmaps.restrict f S S) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro x y
    change dist (f x) (f y) ≤ ((↑(1 / 2 : ℝ≥0) : ℝ)) * dist (x : E) (y : E)
    rw [dist_eq_norm, dist_eq_norm]
    simpa [div_eq_mul_inv, mul_comm] using hdist x x.property y y.property
  obtain ⟨x, hx, hfix, hlim, _⟩ := ContractingWith.exists_fixedPoint'
    isClosed_closedBall.isComplete hmaps hc h0 (edist_ne_top _ _)
  change f x = x at hfix
  have hz : R x = 0 := by
    have h : L.symm (R x) = 0 := sub_eq_self.mp hfix
    exact L.symm.injective (by rw [h, map_zero])
  refine ⟨x, hx, hz, ?_, hlim, ?_⟩
  · have h := hbound x hx
    rw [hfix] at h
    linarith
  · intro y hy hy0
    have h := hdist y hy x hx
    rw [hfix, show f y = y by simp [f, collarStep, hy0]] at h
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith))

end TruthMines.SubextremalKerrHorizonGluing
