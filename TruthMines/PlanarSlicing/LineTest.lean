module

public import TruthMines.PlanarSlicing.Ridge

/-!
# Continuous dual tests on the projected lines

The energy penalty is evaluated at just one of the endpoints. This is
important because that endpoint has a prescribed marginal on every
line, even when the optimal line couplings are unrelated to each other.
-/

@[expose] public section

open Set Metric MeasureTheory Real
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.PlanarSlicing

variable {h : ℝ} {g : ℂ → ℝ} {z : ℂ}

def profile (h : ℝ) (g : ℂ → ℝ) (z : ℂ) (t : ℝ) :=
  ∫ y, g y * ridge h (t-⟪y,z⟫) ∂patch

lemma slope_continuous (hh : 0 < h) : Continuous (slope h) := by
  unfold slope
  fun_prop (disch := intros; positivity)

lemma profile_continuous (hh : 0 < h) (hg : Bounded g) :
    Continuous (Function.uncurry (profile h g)) := by
  have hc := ridge_continuous hh
  have hm := hg.continuous
  unfold Function.uncurry profile patch
  apply continuous_parametric_integral_of_continuous _ (isCompact_closedBall _ _)
  unfold Function.uncurry
  fun_prop

lemma field_continuous (hh : 0 < h) (hg : Bounded g) :
    Continuous (Function.uncurry (field h g)) := by
  have hc := slope_continuous hh
  have hm := hg.continuous
  unfold Function.uncurry field patch
  apply continuous_parametric_integral_of_continuous _ (isCompact_closedBall _ _)
  unfold Function.uncurry
  fun_prop

lemma patch_int {f : ℂ → ℝ} (hf : Continuous f) : Integrable f patch :=
  hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)

def lineCost := 1 + 4*(π*10)

lemma lineCost_pos : 0 < lineCost := by unfold lineCost; positivity

lemma line_remainder (hh : 0 < h) (hg : Bounded g) (hz : ‖z‖ = 1) (u v : ℝ) :
    h * (profile h g z u - profile h g z v - (u-v) * field h g z v) ≤
      4 * (π * 10) * (u-v)^2 := by
  have hc := ridge_continuous hh
  have hs := slope_continuous hh
  have hm := hg.continuous
  let R (t : ℝ) (y : ℂ) := g y * ridge h (t-⟪y,z⟫)
  let W (y : ℂ) := g y * slope h (v-⟪y,z⟫)
  let P (t : ℝ) (y : ℂ) := poisson h (t-⟪y,z⟫)
  have hr (t : ℝ) : Integrable (R t) patch := patch_int (by unfold R; fun_prop)
  have hw : Integrable W patch := patch_int (by unfold W; fun_prop)
  have hp (t : ℝ) : Integrable (P t) patch := patch_int (by
    unfold P poisson
    fun_prop (disch := intros; positivity))
  have h1 : h * (profile h g z u - profile h g z v - (u-v) * field h g z v) ≤
      2 * (u-v)^2 * ((∫ y, P u y ∂patch) + ∫ y, P v y ∂patch) := by
    change h * ((∫ y, R u y ∂patch) - (∫ y, R v y ∂patch) -
      (u-v)*(∫ y, W y ∂patch)) ≤ _
    rw [← integral_sub (hr u) (hr v), ← integral_const_mul, ← integral_sub
      (f := fun y => R u y - R v y) ((hr u).sub (hr v)) (hw.const_mul _),
      ← integral_add (hp u) (hp v), ← integral_const_mul, ← integral_const_mul]
    refine integral_mono ((((hr u).sub (hr v)).sub (hw.const_mul (u-v))).const_mul h)
      (((hp u).add (hp v)).const_mul _) ?_
    intro y
    have H := ridge_remainder hh (u-⟪y,z⟫) (v-⟪y,z⟫)
    rw [sub_sub_sub_cancel_right] at H
    change h * (R u y - R v y - (u-v)*W y) ≤ 2 * (u-v)^2 * (P u y + P v y)
    dsimp only [R, W, P]
    rw [show h * (g y * ridge h (u-⟪y,z⟫) - g y * ridge h (v-⟪y,z⟫) -
          (u-v) * (g y * slope h (v-⟪y,z⟫))) =
      g y * (h * (ridge h (u-⟪y,z⟫) - ridge h (v-⟪y,z⟫) - (u-v)*slope h (v-⟪y,z⟫))) by ring,
      mul_assoc 2]
    exact (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul (hg.bound _) H (abs_nonneg _) (by norm_num))
  have h2 := mul_le_mul_of_nonneg_left
    (add_le_add (poisson_line hh hz u) (poisson_line hh hz v))
    (show 0 ≤ 2*(u-v)^2 by positivity)
  have h3 := h1.trans h2
  linarith only [h3]

theorem line_test (hh : 0 < h) (hg : Bounded g) (hz : ‖z‖ = 1) (u v : ℝ) :
    h * (profile h g z u - profile h g z v) ≤
      lineCost * (u-v)^2 + h^2 * (field h g z v)^2 := by
  have h3 := line_remainder hh hg hz u v
  unfold lineCost
  nlinarith only [h3, sq_nonneg ((u-v)-h*field h g z v),
    sq_nonneg (u-v), sq_nonneg (h*field h g z v)]

end TruthMines.PlanarSlicing
