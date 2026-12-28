module

public import TruthMines.Results.PositiveTwists.Growth
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Convex

/-! # Uniform decay of the reflected exponential, with its Lipschitz estimate -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex
open scoped ComplexConjugate

namespace Rows

variable {ι : Type} {D : Rows ι} {L A : ℝ}

variable {F G B B' : ι → ℂ → ℂ} {ε : ℝ}


def difference (D : Rows ι) (B : ι → ℂ → ℂ) (i : ι) (z : ℂ) : ℂ :=
  B (D.dual i) (-z) - B i z

def ratio (D : Rows ι) (B : ι → ℂ → ℂ) (i : ι) (z : ℂ) : ℂ :=
  D.sign i * exp (D.difference B i z)

theorem Driven.stretch (h : D.Driven L A B) (i : ι)
    {z : ℂ} (hx : 0 ≤ z.re) (hz : z.re ≤ 1/8) :
    (D.difference B i z).re ≤
      -(1000000 * A + 10 * D.β) * D.height L i z.im * (2*z.re) := by
  let f (x : ℝ) := (B i (x + z.im * I)).re
  have hd (x : ℝ) (hxi : x ∈ Icc (-z.re) z.re) :
      HasDerivAt f (deriv (B i) (x + z.im * I)).re x := by
    have ht : -(3/20 : ℝ) < ((x : ℂ) + z.im * I).re := by
      simp only [add_re, ofReal_re, mul_I_re, ofReal_im]
      linarith [hxi.1]
    have he := (h.diff i _ ht).hasDerivAt.comp (x:ℂ) ((hasDerivAt_id' (x:ℂ)).add_const (z.im*I))
    simpa [Function.comp_def, f] using he.real_of_complex
  have hle : -z.re ≤ z.re := by linarith
  have hder : DifferentiableOn ℝ f (Icc (-z.re) z.re) :=
    fun x hxi => (hd x hxi).differentiableAt.differentiableWithinAt
  have hl (x : ℝ) (hxi : x ∈ interior (Icc (-z.re) z.re)) :
      (1000000 * A + 10 * D.β) * D.height L i z.im ≤ deriv f x := by
    have ht := interior_subset hxi
    rw [(hd x ht).deriv]
    have h1 : |((x : ℂ) + z.im * I).re| ≤ 1/8 := by
      simp only [add_re, ofReal_re, mul_I_re, ofReal_im, neg_zero, add_zero, abs_le]
      constructor <;> linarith [ht.1, ht.2]
    simpa using h.grow i _ h1
  have he := (convex_Icc (-z.re) z.re).mul_sub_le_image_sub_of_le_deriv
    hder.continuousOn (hder.mono interior_subset) hl _ (left_mem_Icc.mpr hle)
      _ (right_mem_Icc.mpr hle) hle
  have hc : -(3/20 : ℝ) < (-(conj z)).re := by simp; linarith
  have hr := h.sym i _ hc
  rw [map_neg, starRingEnd_self_apply] at hr
  have en : ((-z.re : ℝ) : ℂ) + z.im * I = -(conj z) := by apply Complex.ext <;> simp
  simp only [f, re_add_im, en] at he
  rw [difference, hr, sub_re, conj_re]
  linarith only [he]

theorem Driven.ratio_lt (h : D.Driven L A B) (i : ι)
    {z : ℂ} (hx : 0 < z.re) (hz : z.re ≤ 1/8) :
    ‖D.ratio B i z‖ < 1 := by
  rw [ratio, norm_mul, sign_unit, one_mul, norm_exp, Real.exp_lt_one_iff]
  apply (h.stretch i hx.le hz).trans_lt
  rw [neg_mul, neg_mul]
  have := h.hA
  have := D.exponent
  have := D.hpos h.hL i z.im
  exact neg_neg_of_pos (by positivity)

def cutoff (D : Rows ι) (L A : ℝ) (i : ι) (t : ℝ) : ℝ :=
  -(100000 * A + (D.β+2)) * D.height L i t

theorem Driven.cut (h : D.Driven L A B) (i : ι) {z : ℂ} (hx : 1/9 ≤ z.re)
    (hz : z.re ≤ 1/8) : (D.difference B i z).re ≤ D.cutoff L A i z.im := by
  apply (h.stretch i (by linarith) hz).trans
  have h1 : 100000 * A + (D.β+2) ≤ (1000000 * A + 10 * D.β) * (2*z.re) := by
    nlinarith [h.hA, D.exponent, mul_le_mul_of_nonneg_left hx
      (show 0 ≤ 1000000 * A + 10 * D.β by linarith [h.hA, D.exponent])]
  unfold cutoff
  linarith only [mul_le_mul_of_nonneg_right h1 (D.hpos h.hL i z.im).le]

theorem exp_cut (D : Rows ι) (hL : 1 ≤ L) (A : ℝ) (i : ι) (t : ℝ) :
    Real.exp (D.cutoff L A i t) * (100000 * A * D.height L i t) ≤ D.decay i t := by
  let y := 100000 * A * D.height L i t
  have eq : D.cutoff L A i t + y = -(D.β + 2) * D.height L i t := by
    unfold cutoff y
    ring
  calc
    _ ≤ Real.exp (D.cutoff L A i t) * Real.exp y :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp y] : y ≤ _) (Real.exp_pos _).le
    _ ≤ _ := by rw [← Real.exp_add, eq]; exact D.decay_exp hL i t

theorem Driven.small (h : D.Driven L A B) (i : ι) {z : ℂ} (hx : 1/9 ≤ z.re)
    (hz : z.re ≤ 1/8) : ‖D.ratio B i z‖ ≤ D.decay i z.im / 100000 := by
  rw [ratio, norm_mul, sign_unit, one_mul, norm_exp, le_div_iff₀ (by norm_num)]
  apply le_trans _ (D.exp_cut h.hL A i z.im)
  have hh := D.height_one h.hL i z.im
  exact mul_le_mul (Real.exp_le_exp.mpr (h.cut i hx hz))
    (by nlinarith [h.hA]) (by norm_num) (Real.exp_pos _).le

theorem Driven.ratio_close (h : D.Driven L A B) (h' : D.Driven L A B')
    (hε : 0 ≤ ε) (hc : D.Nearby L A ε B B') (i : ι)
    {z : ℂ} (hx : 1/9 ≤ z.re) (hz : z.re ≤ 1/8) :
    ‖D.ratio B i z - D.ratio B' i z‖ ≤ ε * D.decay i z.im / 50000 := by
  have hd : ‖D.difference B i z - D.difference B' i z‖ ≤ 2 * A * ε * D.height L i z.im := by
    rw [difference, difference, sub_sub_sub_comm]
    have hm := hc (D.dual i) (-z) (by simp; linarith)
    simp only [neg_im, height_dual, height_neg] at hm
    apply (norm_sub_le _ _).trans
    linarith only [hm, hc i z (by linarith)]
  let t := D.cutoff L A i z.im
  have hg (x : ℂ) (ht : x ∈ {w : ℂ | w.re ≤ t}) :
      ‖deriv exp x‖ ≤ Real.exp t := by
    rw [(hasDerivAt_exp _).deriv, norm_exp, Real.exp_le_exp]
    exact ht
  rw [ratio, ratio, ← mul_sub, norm_mul, sign_unit, one_mul]
  apply ((convex_halfSpace_re_le t).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => (hasDerivAt_exp x).differentiableAt) hg (h'.cut i hx hz) (h.cut i hx hz)).trans
  refine (mul_le_mul_of_nonneg_left hd (Real.exp_pos _).le).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (D.exp_cut h.hL A i z.im) hε]

end Rows

end TruthMines.Results.PositiveTwists
