module

public import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Removing the affine ambiguity in a zero product

For a harmonic function on a disk with only a one-sided bound, control
a second divided difference at the points `-1, 0, x`. Borel–Carathéodory
gives a two-sided bound on the half disk. Schwarz's lemma, applied first
to a holomorphic lift and then to its divided difference, saves two
powers of the radius.
-/

@[expose] public noncomputable section

open Complex Metric InnerProductSpace Set

namespace TruthMines.ZetaMultiplicity

/-- A three-point functional, zero on real affine functions. -/
def contrast (u : ℂ → ℝ) (x : ℝ) : ℝ :=
  u x - u 0 + x * (u (-1) - u 0)

private lemma dslope_diff {g : ℂ → ℂ} {M R : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hg : DifferentiableOn ℂ g (ball 0 (2 * R)))
    (hb : MapsTo g (ball 0 (2 * R)) {z | z.re ≤ M}) (h0 : g 0 = 0)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    dist (dslope g 0 z) (dslope g 0 0) ≤ 4 * (M / R ^ 2) * ‖z‖ := by
  have sub : ball (0 : ℂ) R ⊆ ball 0 (2 * R) := ball_subset_ball (by linarith)
  have bd : MapsTo g (ball 0 R) (closedBall (g 0) (2 * M)) := by
    intro w hw
    have hm := borelCaratheodory_zero hM hg hb (by positivity) (sub hw) h0
    rw [mem_closedBall, h0, dist_zero_right]
    apply hm.trans
    have hn := mem_ball_zero_iff.mp hw
    rw [div_le_iff₀ (by linarith : 0 < 2 * R - ‖w‖)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hd := hg.mono sub
  have bound : ∀ w ∈ ball (0 : ℂ) R, ‖dslope g 0 w‖ ≤ 2 * M / R :=
    fun _ hw => norm_dslope_le_div_of_mapsTo_ball hd bd hw
  have b : MapsTo (dslope g 0) (ball 0 R) (closedBall (dslope g 0 0) (2 * M / R + 2 * M / R)) :=
    fun w hw => mem_closedBall.mpr <| (dist_le_norm_add_norm _ _).trans
      (add_le_add (bound w hw) (bound 0 (mem_ball_self hR)))
  have d := (Complex.differentiableOn_dslope (ball_mem_nhds _ hR)).mpr hd
  refine (dist_le_div_mul_dist_of_mapsTo_ball d b hz).trans_eq ?_
  rw [dist_zero_right]
  ring

theorem contrast_bound {u : ℂ → ℝ} {M R x : ℝ} (hM : 0 < M) (hx : 1 ≤ x) (hR : x < R)
    (hu : HarmonicOnNhd u (ball 0 (2 * R))) (hb : ∀ z ∈ ball (0 : ℂ) (2 * R), u z - u 0 ≤ M) :
    |contrast u x| ≤ 4 * x * (x + 1) * (M / R ^ 2) := by
  have x0 : 0 < x := by linarith
  have r0 := x0.trans hR
  obtain ⟨f, hf, he⟩ := hu.exists_analyticOnNhd_ball_re_eq
  let g : ℂ → ℂ := fun z => f z - f 0
  have hg : DifferentiableOn ℂ g (ball 0 (2 * R)) := hf.differentiableOn.sub_const _
  have g0 : g 0 = 0 := sub_self _
  have hre : ∀ z ∈ ball (0 : ℂ) (2 * R), (g z).re = u z - u 0 :=
    fun _ hz => (sub_re _ _).trans (congrArg₂ (· - ·) (he hz) (he (mem_ball_self (by positivity))))
  have bg : MapsTo g (ball 0 (2 * R)) {z | z.re ≤ M} :=
    fun z hz => (hre z hz).trans_le (hb z hz)
  have hxR : (x : ℂ) ∈ ball 0 R := by rwa [mem_ball_zero_iff, Complex.norm_of_nonneg x0.le]
  have h1R : (-1 : ℂ) ∈ ball 0 R := by simp [hx.trans_lt hR]
  have sub : ball (0 : ℂ) R ⊆ ball 0 (2 * R) := ball_subset_ball (by linarith)
  have h := (dist_triangle_right (dslope g 0 x) (dslope g 0 (-1)) (dslope g 0 0)).trans
    (add_le_add (dslope_diff hM r0 hg bg g0 hxR) (dslope_diff hM r0 hg bg g0 h1R))
  rw [dist_eq_norm_sub, Complex.norm_of_nonneg x0.le, norm_neg, norm_one] at h
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr x0.ne'
  have heq : (x : ℂ) * (dslope g 0 x - dslope g 0 (-1)) = g x + x * g (-1) := by
    rw [dslope_of_ne _ hx', dslope_of_ne _ (neg_ne_zero.mpr one_ne_zero),
      slope_def_field, slope_def_field, g0]
    field_simp
    ring
  have hval : contrast u x = ((x : ℂ) * (dslope g 0 x - dslope g 0 (-1))).re := by
    rw [heq, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, hre _ (sub hxR), hre _ (sub h1R)]
    rfl
  rw [hval]
  apply (abs_re_le_norm _).trans
  rw [norm_mul, Complex.norm_of_nonneg x0.le]
  exact (mul_le_mul_of_nonneg_left h x0.le).trans_eq (by ring)

theorem affine_bound {g : ℂ → ℂ} {M R : ℝ}
    (hM : 0 < M) (hR : 0 < R) (hg : DifferentiableOn ℂ g (ball 0 (2 * R)))
    (hb : MapsTo g (ball 0 (2 * R)) {z | z.re ≤ M}) (h0 : g 0 = 0)
    {z : ℂ} (hz : z ∈ ball 0 R) :
    ‖g z - z * deriv g 0‖ ≤ 4 * (M / R ^ 2) * ‖z‖ ^ 2 := by
  by_cases hn : z = 0
  · simp [hn, h0]
  have h := dslope_diff hM hR hg hb h0 hz
  have he : z * (dslope g 0 z - dslope g 0 0) = g z - z * deriv g 0 := by
    rw [dslope_of_ne _ hn, slope_def_field, dslope_same, h0, sub_zero, sub_zero, mul_sub,
      mul_div_cancel₀ _ hn]
  rw [← he, norm_mul, ← dist_eq_norm_sub]
  exact (mul_le_mul_of_nonneg_left h (norm_nonneg _)).trans_eq (by ring)

end TruthMines.ZetaMultiplicity
