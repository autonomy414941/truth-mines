module

public import TruthMines.Results.PositiveTwists.Cauchy

/-! # The sign and value of the jump between the two verticals -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

variable {f : ℂ → ℂ} {z : ℂ}

theorem sep_window (hx : z.re < 1/9 ∨ 1/8 < z.re) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w : ℂ, 1/9 ≤ w.re → w.re ≤ 1/8 → δ ≤ |z.re-w.re| := by
  rcases hx with h|h
  · refine ⟨1/9-z.re, by linarith, fun w hw _ => ?_⟩
    linarith [neg_le_abs (z.re-w.re)]
  · refine ⟨z.re-1/8, by linarith, fun w _ hw => ?_⟩
    linarith [le_abs_self (z.re-w.re)]

theorem Window.same (h : Window f) (hx : z.re < 1/9 ∨ 1/8 < z.re) :
    cauchy (1/9) f z = cauchy (1/8) f z := by
  obtain ⟨δ, hd, hl⟩ := sep_window hx
  have hh : DifferentiableOn ℂ (fun w : ℂ => f w / (z - w))
      {w : ℂ | 1/9 ≤ w.re ∧ w.re ≤ 1/8} := by
    intro w hw
    exact ((h.diff _ hw.1 hw.2).div (differentiableAt_const _ |>.sub differentiableAt_id)
      (avoid_line hd (hl w hw.1 hw.2))).differentiableWithinAt
  have hr := vertical_shift_regular (by norm_num : (1:ℝ)/9 ≤ 1/8)
    (show 0 ≤ 40/δ by positivity) hh
    (fun w ha hb => kernel_est hd (hl w ha hb) (h.bound w ha hb))
  exact hr.2.2

private theorem trans_line (z : ℂ) (v t : ℝ) :
    (↑(v-z.re) + ↑t * I) + z = (v : ℂ) + ↑(t+z.im) * I := by
  apply Complex.ext <;> simp

theorem cauchy_trans (f : ℂ → ℂ) (z : ℂ) (v : ℝ) :
    verticalIntegral (fun w => f (w+z) / w) (v-z.re) = -cauchy v f z := by
  rw [cauchy, verticalIntegral, verticalIntegral, ← mul_neg, ← integral_neg]
  congr 1
  rw [← integral_add_right_eq_self (μ := volume)
    (fun t : ℝ => -(f (v + t * I) / (z - (v + t * I)))) z.im]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  rw [← trans_line, sub_add_cancel_right, div_neg, neg_neg]

theorem plus_decay (t y : ℝ) :
    (40:ℝ)/(1+|t+y|)^2 ≤ (40*(1+|y|)^2)/(1+|t|)^2 := by
  have h : 1+|t| ≤ (1+|y|)*(1+|t+y|) := by
    have h₁ := abs_sub (t+y) y
    rw [add_sub_cancel_right] at h₁
    nlinarith [mul_nonneg (abs_nonneg y) (abs_nonneg (t+y))]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hh := pow_le_pow_left₀ (by positivity) h 2
  rw [mul_pow] at hh
  linarith

/-- Passing a pole. At each endpoint we first translate the ordinate in the
vertical integral, including its orientation. -/
theorem Window.jump (h : Window f) (hx : 1/9 < z.re) (hz : z.re < 1/8) :
    cauchy (1/9) f z = cauchy (1/8) f z + f z := by
  have hs (w : ℂ) (ha : 1/9-z.re ≤ w.re) (hb : w.re ≤ 1/8-z.re) :
      1/9 ≤ (w+z).re ∧ (w+z).re ≤ 1/8 := by
    rw [add_re]
    constructor <;> linarith
  have hh : DifferentiableOn ℂ (fun w => f (w+z))
      {w : ℂ | 1/9-z.re ≤ w.re ∧ w.re ≤ 1/8-z.re} := by
    intro w hw
    obtain ⟨h1,h2⟩ := hs w hw.1 hw.2
    exact ((h.diff _ h1 h2).comp w (differentiableAt_id.add_const z)).differentiableWithinAt
  have hb (w : ℂ) (ha : 1/9-z.re ≤ w.re) (hb : w.re ≤ 1/8-z.re) :
      ‖f (w+z)‖ ≤ (40*(1+|z.im|)^2)/(1+|w.im|)^2 := by
    obtain ⟨h1,h2⟩ := hs w ha hb
    apply (h.bound _ h1 h2).trans
    rw [add_im]
    exact plus_decay _ _
  have he := (vertical_shift_single_pole (by linarith) (sub_neg.mpr hx)
    (sub_pos.mpr hz) (by positivity) hh hb).2.2
  rw [cauchy_trans, cauchy_trans, zero_add] at he
  linear_combination he

namespace Rows

variable {ι : Type} {D : Rows ι} {u : ι → ℂ → ℂ}

def polar (D : Rows ι) (v : ℝ) (u : ι → ℂ → ℂ) (i : ι) (z : ℂ) :=
  cauchy v (u i) z + cauchy v (u (D.dual i)) (-z)

theorem polar_fe (D : Rows ι) (v : ℝ) (u : ι → ℂ → ℂ) (i : ι) (z : ℂ) :
    D.polar v u (D.dual i) (-z) = D.polar v u i z := by
  rw [polar, polar, dual_dual, neg_neg, add_comm]

theorem polar_same (D : Rows ι) (h : ∀ i, Window (u i)) (i : ι)
    (hz : 1/8 < z.re) : D.polar (1/9) u i z = D.polar (1/8) u i z := by
  rw [polar, polar, (h i).same (Or.inr hz), (h _).same (z := -z) (Or.inl (by rw [neg_re]; linarith))]

theorem polar_jump (D : Rows ι) (h : ∀ i, Window (u i)) (i : ι)
    (hx : 1/9 < z.re) (hz : z.re < 1/8) :
    D.polar (1/9) u i z = D.polar (1/8) u i z + u i z := by
  rw [polar, polar, (h i).jump hx hz, (h _).same (z := -z) (Or.inl (by rw [neg_re]; linarith))]
  ring

theorem polar_diff (D : Rows ι) (h : ∀ i, Window (u i)) (i : ι)
    {v : ℝ} (hv : v ∈ Icc (1/9 : ℝ) (1/8)) (ha : z.re ≠ v) (hb : -z.re ≠ v) :
    DifferentiableAt ℂ (D.polar v u i) z := by
  exact ((h i).holo hv ha).add (((h (D.dual i)).holo hv
    (show (-z).re ≠ v by rw [neg_re]; exact hb)).comp z differentiableAt_id.neg)

end Rows

end TruthMines.Results.PositiveTwists
