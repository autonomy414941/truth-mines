module

public import TruthMines.Results.ZetaMultiplicity.FiniteProduct
public import TruthMines.Results.ZetaMultiplicity.Harmonic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# A three-point Hadamard formula

We evaluate at `x - 1`, `-1` and `-2`. This loses the affine part of
the logarithm of the zero-free factor. A product normalized at `-1`
over zeros at distance at most `2R` has norm at least one on the circle
of radius `4R`. This makes a one-sided growth hypothesis sufficient.
-/

@[expose] public noncomputable section

open Set Metric Filter InnerProductSpace
open scoped Classical Topology

namespace TruthMines.ZetaMultiplicity

/-- A logarithmic difference of three values. -/
def test (f : ℂ → ℂ) (x : ℝ) : ℝ := contrast (fun z => Real.log ‖f (z - 1)‖) x

/-- The contribution per unit of multiplicity of a zero at `w`. -/
def weight (x : ℝ) (w : ℂ) : ℝ := test (fun z => z - w) x

/-- The maximum modulus grows subquadratically on the logarithmic scale. -/
def SmallGrowth (f : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, ∀ z ∈ sphere (-1 : ℂ) (4 * R),
    ‖f z‖ ≤ Real.exp (ε * R ^ 2) * ‖f (-1)‖

namespace Regular

variable {f g : ℂ → ℂ} {S : Finset ℂ} {M R : ℝ}

private theorem log_remove (h : ∀ z, z ∉ S ∨ f z ≠ 0 →
    f z = g z * ∏ w ∈ S, (z - w) ^ vanish f w) {z : ℂ} (hz : f z ≠ 0) :
    Real.log ‖f z‖ = Real.log ‖g z‖ + ∑ w ∈ S, (vanish f w : ℝ) * Real.log ‖z - w‖ := by
  have he := h z (.inr hz)
  have hn := mul_ne_zero_iff.mp (he ▸ hz : g z * ∏ w ∈ S, (z - w) ^ vanish f w ≠ 0)
  rw [he, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hn.1) (norm_ne_zero_iff.mpr hn.2),
    norm_prod, Real.log_prod (fun w hw => norm_ne_zero_iff.mpr (Finset.prod_ne_zero_iff.mp hn.2 w hw))]
  simp only [norm_zpow, Real.log_zpow]

private theorem test_remove (h : ∀ z, z ∉ S ∨ f z ≠ 0 →
    f z = g z * ∏ w ∈ S, (z - w) ^ vanish f w) {x : ℝ}
    (h₁ : f (-1) ≠ 0) (h₂ : f (-2) ≠ 0) (h₃ : f (x - 1) ≠ 0) :
    test f x - ∑ w ∈ S, (vanish f w : ℝ) * weight x w = test g x := by
  simp only [weight, test, contrast, zero_sub, show (-1 : ℂ) - 1 = -2 by norm_num]
  rw [log_remove h h₁, log_remove h h₂, log_remove h h₃]
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.mul_sum]
  simp_rw [mul_left_comm (vanish f _ : ℝ) x]
  ring

private theorem outer_bound (hf : Regular f) (hR : 0 < R)
    (hS : ∀ w ∈ S, w ∈ closedBall (-1 : ℂ) (2 * R))
    (hfM : ∀ z ∈ sphere (-1 : ℂ) (4 * R), ‖f z‖ ≤ Real.exp M * ‖f (-1)‖)
    (h : ∀ z, z ∉ S ∨ f z ≠ 0 → f z = g z * ∏ w ∈ S, (z - w) ^ vanish f w)
    (z : ℂ) (hz : z ∈ sphere (-1 : ℂ) (4 * R)) :
    ‖g z‖ ≤ Real.exp M * ‖g (-1)‖ := by
  have ho : z ∉ S := by
    intro he
    linarith [mem_sphere.mp hz, mem_closedBall.mp (hS z he)]
  let P (v : ℂ) := ∏ w ∈ S, (v - w) ^ vanish f w
  have he : f (-1) = g (-1) * P (-1) := h _ (.inr hf.base)
  have pn : 0 < ‖P (-1)‖ := norm_pos_iff.mpr (right_ne_zero_of_mul (he ▸ hf.base))
  have hp : ‖P (-1)‖ ≤ ‖P z‖ := by
    unfold P
    rw [norm_prod, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
    intro w hw
    rw [norm_zpow, norm_zpow]
    apply zpow_le_zpow_left₀ (vanish_nonneg (hf.analytic w)) (norm_nonneg _)
    rw [← dist_eq_norm_sub, ← dist_eq_norm_sub, dist_comm (-1)]
    linarith [dist_triangle z w (-1), mem_sphere.mp hz, mem_closedBall.mp (hS w hw)]
  apply le_of_mul_le_mul_right _ pn
  calc
    ‖g z‖ * ‖P (-1)‖ ≤ ‖g z‖ * ‖P z‖ := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ = ‖f z‖ := by rw [← norm_mul, h z (.inl ho)]
    _ ≤ Real.exp M * ‖f (-1)‖ := hfM z hz
    _ = _ := by rw [he, norm_mul, mul_assoc]

/-- Factor out the zeros in the inner disk. The log modulus of the residual
function inherits the one-sided bound on the larger circle. -/
theorem remove_bound (hf : Regular f) (r : 0 < R)
    (hfM : ∀ z ∈ sphere (-1 : ℂ) (4 * R), ‖f z‖ ≤ Real.exp M * ‖f (-1)‖)
    (hS : ∀ w ∈ S, w ∈ closedBall (-1 : ℂ) (2 * R))
    (hzS : ∀ w ∈ closedBall (-1 : ℂ) (2 * R), vanish f w ≠ 0 → w ∈ S) :
    ∃ g : ℂ → ℂ, (∀ z, AnalyticAt ℂ g z) ∧
      (∀ z ∈ ball (0 : ℂ) (2 * R), g (z - 1) ≠ 0) ∧
      (∀ z ∈ ball (0 : ℂ) (2 * R), Real.log ‖g (z - 1)‖ - Real.log ‖g (0 - 1)‖ ≤ M) ∧
      ∀ z, z ∉ S ∨ f z ≠ 0 → f z = g z * ∏ w ∈ S, (z - w) ^ vanish f w := by
  obtain ⟨g, hg, hn, he⟩ := hf.remove S
  have hgn (z : ℂ) (hz : z ∈ ball (0 : ℂ) (2 * R)) : g (z - 1) ≠ 0 := by
    have hc : z - 1 ∈ closedBall (-1 : ℂ) (2 * R) := by
      simpa only [zero_sub, dist_zero_right, mem_closedBall, dist_sub_right] using
        (show dist (z - 1) (0 - 1) ≤ 2 * R from (dist_sub_right ..).trans_le (mem_ball.mp hz).le)
    by_cases hw : z - 1 ∈ S
    · exact hn _ hw
    have hfz := (hf.vanish_iff _).mp (by by_contra ht; exact hw (hzS _ hc ht))
    exact left_ne_zero_of_mul ((he _ (.inl hw)) ▸ hfz)
  refine ⟨g, hg, hgn, ?_, he⟩
  · intro z hz
    have b : ‖g (z - 1)‖ ≤ Real.exp M * ‖g (-1)‖ := by
      apply Complex.norm_le_of_forall_mem_frontier_norm_le
        (isBounded_ball (x := (-1 : ℂ)) (r := 4 * R))
        (show Differentiable ℂ g from fun w => (hg w).differentiableAt).diffContOnCl
      · rw [frontier_ball _ (by positivity : 4 * R ≠ 0)]
        exact outer_bound hf r hS hfM he
      · apply subset_closure
        rw [mem_ball, ← zero_sub (1 : ℂ), dist_sub_right]
        exact (mem_ball.mp hz).trans (by linarith)
    have h0 := hgn 0 (mem_ball_self (by positivity))
    rw [zero_sub] at h0 ⊢
    have l := Real.log_le_log (norm_pos_iff.mpr (hgn z hz)) b
    rwa [Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr h0), Real.log_exp,
      ← sub_le_iff_le_add] at l

theorem finite_estimate (hf : Regular f) {x : ℝ} (hx : 1 ≤ x) (hR : x < R)
    (h₂ : f (-2) ≠ 0) (h₃ : f (x - 1) ≠ 0)
    (hM : 0 < M) (hfM : ∀ z ∈ sphere (-1 : ℂ) (4 * R), ‖f z‖ ≤ Real.exp M * ‖f (-1)‖)
    (hS : ∀ w ∈ S, w ∈ closedBall (-1 : ℂ) (2 * R))
    (hzS : ∀ w ∈ closedBall (-1 : ℂ) (2 * R), vanish f w ≠ 0 → w ∈ S) :
    |test f x - ∑ w ∈ S, (vanish f w : ℝ) * weight x w| ≤
      4 * x * (x + 1) * (M / R ^ 2) := by
  obtain ⟨g, hg, hgn, hb, he⟩ := hf.remove_bound (by linarith) hfM hS hzS
  rw [test_remove he hf.base h₂ h₃]
  refine contrast_bound hM hx hR ?_ hb
  intro z hz
  have h : AnalyticAt ℂ (fun w : ℂ => g (w - 1)) z :=
    (hg _).comp (analyticAt_id.sub analyticAt_const)
  exact h.harmonicAt_log_norm (hgn z hz)

theorem product_estimate (hf : Regular f) (hg : SmallGrowth f) {x : ℝ} (hx : 1 ≤ x)
    (h₂ : f (-2) ≠ 0) (h₃ : f (x - 1) ≠ 0) :
    ∀ᶠ R : ℝ in atTop, ∀ S : Finset ℂ,
      (∀ w ∈ S, w ∈ closedBall (-1 : ℂ) (2 * R)) →
      (∀ w ∈ closedBall (-1 : ℂ) (2 * R), vanish f w ≠ 0 → w ∈ S) →
      |test f x - ∑ w ∈ S, (vanish f w : ℝ) * weight x w| ≤ 1 := by
  have hx' : 0 < x := by linarith
  filter_upwards [eventually_gt_atTop x, hg (4 * x * (x + 1))⁻¹ (by positivity)]
    with R hR hb S hs hz
  have hr := hx'.trans hR
  apply (hf.finite_estimate hx hR h₂ h₃ (by positivity) hb hs hz).trans_eq
  field_simp

end Regular
end TruthMines.ZetaMultiplicity
