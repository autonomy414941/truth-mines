module

public import TruthMines.Results.PositiveTwists.Jump
public import TruthMines.Core.NumberTheory.Analytic.DirichletAFE.VerticalContours
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.HolomorphicIntegral

/-! # Holomorphy and absolute convergence off an integration line -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.HolomorphicIntegral

def line (v t : ℝ) : ℂ := v + t * I

@[simp] theorem line_re (v t : ℝ) : (line v t).re = v := by simp [line]
@[simp] theorem line_im (v t : ℝ) : (line v t).im = t := by simp [line]
@[simp] theorem line_conj (v t : ℝ) : conj (line v t) = line v (-t) := by simp [line]

theorem line_cont (v : ℝ) : Continuous (line v) := by unfold line; fun_prop

/-- The decay in the closed contour window, before multiplication by the
Cauchy kernel. -/
structure Window (f : ℂ → ℂ) : Prop where
  diff : ∀ w, 1/9 ≤ w.re → w.re ≤ 1/8 → DifferentiableAt ℂ f w
  bound : ∀ w, 1/9 ≤ w.re → w.re ≤ 1/8 → ‖f w‖ ≤ 40/(1+|w.im|)^2

theorem Rows.Driven.window {ι : Type} {D : Rows ι} {L A a : ℝ} {B : ι → ℂ → ℂ}
    (h : D.Driven L A B) (move : Bool) (ha : 0 < a) (hu : a ≤ 1/10) (i : ι) :
    Window (D.jump move a B i) := by
  refine ⟨fun _ => h.jump_diff move ha hu i, ?_⟩
  intro w hw ht
  refine (h.jump_size move ha hu i hw ht).trans ?_
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (D.decay_le i _) (by norm_num)

def cauchy (v : ℝ) (f : ℂ → ℂ) (z : ℂ) :=
  verticalIntegral (fun w => f w / (z-w)) v

theorem decay_int (c : ℝ) : Integrable (fun t : ℝ => c / (1+|t|)^2) := by
  have h : Integrable (fun t : ℝ => 1 / (1+|t|)^2) := by
    refine integrable_inv_one_add_sq.mono' (by apply Continuous.aestronglyMeasurable; fun_prop (disch := intro; positivity)) (ae_of_all _ fun t => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_abs t, abs_nonneg t])
  simpa only [← mul_div_assoc, mul_one] using h.const_mul c

theorem avoid_line {z w : ℂ} {δ : ℝ} (hd : 0 < δ) (hx : δ ≤ |z.re-w.re|) : z-w ≠ 0 := by
  rw [← sub_re] at hx
  exact norm_pos_iff.mp ((hd.trans_le hx).trans_le (abs_re_le_norm _))

theorem kernel_est {z w : ℂ} {δ : ℝ} (hd : 0 < δ) (hx : δ ≤ |z.re-w.re|)
    {y : ℂ} (hy : ‖y‖ ≤ 40/(1+|w.im|)^2) :
    ‖y / (z-w)‖ ≤ (40/δ)/(1+|w.im|)^2 := by
  rw [norm_div, div_right_comm]
  apply div_le_div₀ (by positivity) hy hd
  rw [← sub_re] at hx
  exact hx.trans (abs_re_le_norm _)

namespace Window
variable {f : ℂ → ℂ} {v : ℝ} {z : ℂ}

theorem cont (h : Window f) (hv : v ∈ Icc (1/9 : ℝ) (1/8)) :
    Continuous (fun t => f (line v t)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (h.diff _ (by rw [line_re]; exact hv.1) (by rw [line_re]; exact hv.2)).continuousAt.comp
      ((line_cont _).continuousAt (x := t))

theorem quot_cont (h : Window f) (hv : v ∈ Icc (1/9 : ℝ) (1/8)) (hz : z.re ≠ v) :
    Continuous (fun t => f (line v t) / (z - line v t)) := by
  apply (h.cont hv).div (continuous_const.sub (line_cont v))
  intro t he
  apply hz
  have ht := congrArg Complex.re (sub_eq_zero.mp he)
  simpa using ht

theorem quot_bound (h : Window f) (hv : v ∈ Icc (1/9 : ℝ) (1/8)) {δ : ℝ}
    (hd : 0 < δ) (hx : δ ≤ |z.re - v|) (t : ℝ) :
    ‖f (line v t) / (z - line v t)‖ ≤ (40/δ)/(1+|t|)^2 := by
  have hh := h.bound (line v t) (by simpa using hv.1) (by simpa using hv.2)
  simpa only [line_im] using kernel_est (w := line v t) (z := z) hd (by simpa using hx) hh

theorem integrable (h : Window f) (hv : v ∈ Icc (1/9 : ℝ) (1/8)) (hz : z.re ≠ v) :
    Integrable (fun t => f (line v t) / (z - line v t)) := by
  have hd := abs_pos.mpr (sub_ne_zero.mpr hz)
  exact (decay_int _).mono' (h.quot_cont hv hz).aestronglyMeasurable
    (ae_of_all _ (h.quot_bound hv hd le_rfl))

theorem holo (h : Window f) (hv : v ∈ Icc (1/9 : ℝ) (1/8)) (hz : z.re ≠ v) :
    DifferentiableAt ℂ (cauchy v f) z := by
  let δ := |z.re - v| / 2
  have hd : 0 < δ := half_pos (abs_pos.mpr (sub_ne_zero.mpr hz))
  have hs : {w : ℂ | δ < |w.re - v|} ∈ 𝓝 z :=
    (isOpen_lt continuous_const (continuous_re.sub continuous_const).abs).mem_nhds
      (half_lt_self (abs_pos.mpr (sub_ne_zero.mpr hz)))
  unfold cauchy verticalIntegral
  apply DifferentiableAt.const_mul
  apply differentiableAt_integral hs (f := fun w t => f (line v t) / (w - line v t))
    _ (decay_int (40/δ))
  · refine ae_of_all _ fun t w (hw : δ < |w.re-v|) => ⟨?_, h.quot_bound hv hd hw.le t⟩
    have hn := avoid_line (w := line v t) (z := w) hd (by simpa using hw.le)
    exact (differentiableAt_const _).div (differentiableAt_id.sub_const _) hn
  · intro w hw
    apply (h.quot_cont hv _).aestronglyMeasurable
    exact sub_ne_zero.mp (abs_pos.mp (hd.trans hw))

end Window

end TruthMines.Results.PositiveTwists
