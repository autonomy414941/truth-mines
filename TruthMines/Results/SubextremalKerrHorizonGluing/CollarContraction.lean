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

/-- A family with a vanishing residual and a quadratic two-point error is
solvable for every sufficiently long neck. No uniformity in the spin is used.
The constant `B` controls the error before applying the inverse. -/
theorem collarCorrection_eventually (L : E ≃L[ℝ] F) (R : ℝ → E → F)
    {B ρ : ℝ} (hB : 0 ≤ B) (hρ : 0 < ρ)
    (δ : ℝ → ℝ) (hδ : Tendsto δ atTop (𝓝 0))
    (hres : Tendsto (fun t => R t 0) atTop (𝓝 0))
    (herr : ∀ᶠ t in atTop, ∀ x ∈ closedBall (0 : E) ρ, ∀ y ∈ closedBall (0 : E) ρ,
      ‖R t x - R t y - L (x - y)‖ ≤ B * (δ t + ‖x‖ + ‖y‖) * ‖x - y‖) :
    ∃ r : ℝ, 0 < r ∧ r ≤ ρ ∧ ∀ᶠ t in atTop,
      ∃ x ∈ closedBall (0 : E) r, R t x = 0 ∧ ‖x‖ ≤ 2 * ‖L.symm (R t 0)‖ ∧
        Tendsto (fun n : ℕ => (collarStep L (R t))^[n] 0) atTop (𝓝 x) ∧
        ∀ y ∈ closedBall (0 : E) r, R t y = 0 → y = x := by
  let C := ‖L.symm.toContinuousLinearMap‖ * B
  have hC : 0 ≤ C := mul_nonneg (norm_nonneg _) hB
  let r := min ρ (1 / (6 * (C + 1)))
  have hr : 0 < r := lt_min hρ (by positivity)
  have hrρ : r ≤ ρ := min_le_left _ _
  have hrC : r * (6 * (C + 1)) ≤ 1 :=
    (le_div_iff₀ (by positivity : 0 < 6 * (C + 1))).mp (min_le_right _ _)
  have hs : Tendsto (fun t => ‖L.symm (R t 0)‖) atTop (𝓝 0) := by
    simpa using ((L.symm.continuous.tendsto 0).comp hres).norm
  refine ⟨r, hr, hrρ, ?_⟩
  filter_upwards [herr, hδ.eventually (gt_mem_nhds hr),
    hs.eventually (gt_mem_nhds (half_pos hr))] with t he hd ht
  refine collarCorrection L (R t) hr.le ht.le ?_
  intro x hx y hy
  have hsub : closedBall (0 : E) r ⊆ closedBall 0 ρ := closedBall_subset_closedBall hrρ
  have hx' : ‖x‖ ≤ r := by simpa [mem_closedBall] using hx
  have hy' : ‖y‖ ≤ r := by simpa [mem_closedBall] using hy
  have hc : C * (δ t + ‖x‖ + ‖y‖) ≤ 1 / 2 := by
    calc
      _ ≤ C * (r + r + r) := mul_le_mul_of_nonneg_left (by linarith) hC
      _ ≤ _ := by nlinarith
  calc
    _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖R t x - R t y - L (x - y)‖ :=
      L.symm.toContinuousLinearMap.le_opNorm _
    _ ≤ ‖L.symm.toContinuousLinearMap‖ * (B * (δ t + ‖x‖ + ‖y‖) * ‖x - y‖) :=
      mul_le_mul_of_nonneg_left (he x (hsub hx) y (hsub hy)) (norm_nonneg _)
    _ = C * (δ t + ‖x‖ + ‖y‖) * ‖x - y‖ := by dsimp [C]; ring
    _ ≤ _ := by simpa [div_eq_mul_inv, mul_comm] using
      mul_le_mul_of_nonneg_right hc (norm_nonneg (x - y))

end TruthMines.SubextremalKerrHorizonGluing
