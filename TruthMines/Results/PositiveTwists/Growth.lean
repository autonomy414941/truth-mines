module

public import TruthMines.Results.PositiveTwists.Weights
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # From regular parts on a half-plane to phase growth on the strip -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

namespace Rows

variable {ι : Type} {D : Rows ι} {L A : ℝ}

variable {F G B B' : ι → ℂ → ℂ} {ε : ℝ}

/-- The part of the interpolated logarithm after subtracting the Cauchy poles. -/
structure Regular (D : Rows ι) (L A : ℝ) (F : ι → ℂ → ℂ) : Prop where
  diff : ∀ i z, -(3/20 : ℝ) < z.re → DifferentiableAt ℂ (F i) z
  sym : ∀ i z, -(3/20 : ℝ) < z.re → F (D.dual i) (conj z) = conj (F i z)
  size : ∀ i z, -(3/20 : ℝ) < z.re → ‖F i z‖ ≤ A * D.height L i z.im

/-- B stands for a logarithm of the first summand in the reflection formula. -/
structure Driven (D : Rows ι) (L A : ℝ) (B : ι → ℂ → ℂ) : Prop where
  hL : 1 ≤ L
  hA : 1 ≤ A
  diff : ∀ i z, -(3/20 : ℝ) < z.re → DifferentiableAt ℂ (B i) z
  sym : ∀ i z, -(3/20 : ℝ) < z.re → B (D.dual i) (conj z) = conj (B i z)
  grow : ∀ i z, |z.re| ≤ 1/8 →
    (1000000 * A + 10 * D.β) * D.height L i z.im ≤ (deriv (B i) z).re

def Nearby (D : Rows ι) (L A ε : ℝ) (F G : ι → ℂ → ℂ) : Prop :=
  ∀ i z, -(3/20 : ℝ) < z.re → ‖F i z - G i z‖ ≤ A * ε * D.height L i z.im

theorem Nearby.symm (h : D.Nearby L A ε F G) : D.Nearby L A ε G F :=
  fun i z hz => by rw [norm_sub_rev]; exact h i z hz

theorem Nearby.add (h : D.Nearby L A ε F G) (g : ι → ℂ → ℂ) :
    D.Nearby L A ε (g+F) (g+G) := by
  intro i z hz
  simpa only [Pi.add_apply, add_sub_add_left_eq_sub] using h i z hz

theorem in_half {z : ℂ} (hz : |z.re| ≤ 1/8) : -(3/20 : ℝ) < z.re := by
  linarith [(abs_le.mp hz).1]

theorem Regular.deriv_le (h : D.Regular L A F) (hL : 1 ≤ L) (hA : 1 ≤ A)
    (i : ι) {z : ℂ} (hz : |z.re| ≤ 1/8) :
    ‖deriv (F i) z‖ ≤ 128 * A * D.height L i z.im := by
  have room {w : ℂ} (hw : ‖w - z‖ ≤ 1/64) : -(3/20 : ℝ) < w.re := by
    have ha := (Complex.abs_re_le_norm (w-z)).trans hw
    rw [Complex.sub_re] at ha
    linarith [(abs_le.mp hz).1, (abs_le.mp ha).1]
  have hd : DifferentiableOn ℂ (F i) (Metric.closedBall z (1/64)) := by
    intro w hw
    exact (h.diff _ _ (room (mem_closedBall_iff_norm.mp hw))).differentiableWithinAt
  have hl : ∀ w ∈ Metric.sphere z (1/64), ‖F i w‖ ≤ A * (2 * D.height L i z.im) := by
    intro w hw
    have hw' := (mem_sphere_iff_norm.mp hw).le
    refine (h.size _ _ (room hw')).trans (mul_le_mul_of_nonneg_left
      (D.height_close hL _ ?_) (by linarith))
    rw [← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans (hw'.trans (by norm_num))
  have hcl := (hd.mono Metric.closure_ball_subset_closedBall).diffContOnCl
  apply (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num) hcl hl).trans
  exact le_of_eq (by ring)

theorem Regular.driven (h : D.Regular L A F) (hL : 1 ≤ L) (hA : 1 ≤ A)
    (hg : D.Arch L A G) : D.Driven L A (G+F) := by
  refine ⟨hL, hA, fun i z hz => (hg.1 i z hz).add (h.diff i z hz), ?_, ?_⟩
  · intro i z hz
    simp only [Pi.add_apply, hg.2.1 i z hz, h.sym i z hz, map_add]
  intro i z hz
  rw [Pi.add_apply, deriv_add (hg.1 i z (in_half hz)) (h.diff i z (in_half hz)), Complex.add_re]
  have hm := neg_le_abs (deriv (F i) z).re
  have hk := hm.trans (Complex.abs_re_le_norm _)
  have hs : 1000000 * A + 10 * D.β + 128 * A ≤ D.slope A := by
    linarith [D.slope_le A, D.exponent]
  linarith only [mul_le_mul_of_nonneg_right hs (D.hpos hL i z.im).le,
    hk.trans (h.deriv_le hL hA i hz), hg.2.2 i z hz]

theorem Driven.rate (h : D.Driven L A B) (i : ι) {z : ℂ} (hz : |z.re| ≤ 1/8) :
    1000000 * A * L ≤ (deriv (B i) z).re := by
  apply le_trans _ (h.grow i z hz)
  exact mul_le_mul (by linarith [D.exponent]) (D.height_ge _ _ _)
    (by linarith [h.hL]) (by linarith [D.exponent, h.hA])

theorem Driven.pos (h : D.Driven L A B) (i : ι) {z : ℂ} (hz : |z.re| ≤ 1/8) :
    0 < (deriv (B i) z).re :=
  lt_of_lt_of_le (by have := h.hL; have := h.hA; positivity) (h.rate i hz)

end Rows

end TruthMines.Results.PositiveTwists
