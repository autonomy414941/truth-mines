-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/Sol.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Reflection.LogGrowth
public import TruthMines.Results.TwistPatterns.Reflection.Contour

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection

namespace Sol

variable {ι : Type*} {P : Params} {X : Chars ι} {Γ : GammaData P X} (F : Sol Γ)

lemma B_diff (i : ι) {w : ℂ} (hw : -P.θ ≤ w.re) : DifferentiableAt ℂ (Γ.B F.D i) w :=
  (F.B_hasDerivAt i hw).differentiableAt

lemma R_diff (i : ι) {w : ℂ} (hw : |w.re| ≤ P.θ) : DifferentiableAt ℂ (Γ.R F.D i) w := by
  have h1 : -P.θ ≤ w.re := by have := neg_abs_le w.re; linarith
  have h2 : -P.θ ≤ (-w).re := by have := le_abs_self w.re; simp; linarith
  have hb : DifferentiableAt ℂ (fun z => Γ.B F.D (X.bar i) (-z)) w :=
    DifferentiableAt.comp (g := Γ.B F.D (X.bar i)) w (F.B_diff _ h2)
      differentiable_neg.differentiableAt
  show DifferentiableAt ℂ (fun z => Γ.ω i * Γ.B F.D (X.bar i) (-z) / Γ.B F.D i z) w
  exact (hb.const_mul _).div (F.B_diff i h1) (F.B_ne i h1)

lemma norm_R_lt (i : ι) {w : ℂ} (hw0 : 0 < w.re) (hw : w.re ≤ P.θ) : ‖Γ.R F.D i w‖ < 1 := by
  rw [eq_pt w]
  refine (F.norm_R_le i hw0.le hw w.im).trans_lt ?_
  rw [← Real.exp_zero, Real.exp_lt_exp, neg_lt_zero]
  exact mul_pos hw0 (Γ.ℓ_pos i _)

lemma f_diff (i : ι) {w : ℂ} (hw0 : 0 < w.re) (hw : w.re ≤ P.θ) :
    DifferentiableAt ℂ (Γ.f F.D i) w := by
  have hR := F.R_diff i (w := w) (by rw [abs_of_pos hw0]; exact hw)
  show DifferentiableAt ℂ (fun z => Complex.log (1 + Γ.R F.D i z)) w
  exact ((differentiableAt_const _).add hR).clog
    (mem_slitPlane_of_norm_lt_one (F.norm_R_lt i hw0 hw))

lemma norm_R_le_rpow (i : ι) {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ P.θ) (t : ℝ) :
    ‖Γ.R F.D i (pt x t)‖ ≤ (2 + |t|) ^ (-x) := by
  refine (F.norm_R_le i hx0 hx t).trans ?_
  have h2 : 0 < 2 + |t| := by positivity
  rw [Real.rpow_def_of_pos h2, Real.exp_le_exp]
  have hl := Γ.ℓ_log i t
  have hq := X.q_ge i
  have hlog : Real.log (2 + |t|) ≤ Γ.ℓ i t := by
    refine le_trans ?_ hl
    rw [Real.log_mul (by linarith) h2.ne']
    linarith [Real.log_nonneg hq]
  nlinarith

lemma norm_R_le_half (i : ι) {x : ℝ} (hx0 : P.θ / 8 ≤ x) (hx : x ≤ P.θ) (t : ℝ) :
    ‖Γ.R F.D i (pt x t)‖ ≤ 1 / 2 := by
  have hθ := P.θ_pos
  refine (F.norm_R_le i (by linarith) hx t).trans ?_
  have hl := F.ℓ_big i t
  have h : Real.log 2 ≤ x * Γ.ℓ i t := by
    have h1 : P.θ / 8 * (8 * Real.log 2 / P.θ) = Real.log 2 := by field_simp
    have h2 : 0 ≤ 8 * Real.log 2 / P.θ := by positivity
    calc Real.log 2 = P.θ / 8 * (8 * Real.log 2 / P.θ) := h1.symm
      _ ≤ x * Γ.ℓ i t := mul_le_mul hx0 hl h2 (by linarith)
  calc Real.exp (-(x * Γ.ℓ i t)) ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
    _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num

lemma norm_f_le (i : ι) {x : ℝ} (hx0 : P.θ / 8 ≤ x) (hx : x ≤ P.θ) (t : ℝ) :
    ‖Γ.f F.D i (pt x t)‖ ≤ 2 * (2 + |t|) ^ (-x) := by
  have hθ := P.θ_pos
  have h1 := F.norm_R_le_half i hx0 hx t
  have h2 := F.norm_R_le_rpow i (by linarith) hx t
  unfold GammaData.f
  refine (norm_log_one_add_half_le_self h1).trans ?_
  nlinarith [norm_nonneg (Γ.R F.D i (pt x t))]

lemma f_line (i : ι) {c : ℝ} (hc : P.θ / 8 ≤ c) (hcθ : c ≤ P.θ) :
    LineFn (fun t => Γ.f F.D i (pt c t)) 2 c := by
  have hθ := P.θ_pos
  refine ⟨?_, by norm_num, by linarith, F.norm_f_le i hc hcθ⟩
  rw [continuous_iff_continuousAt]
  intro t
  have hp : Continuous (fun t : ℝ => pt c t) := by unfold pt; fun_prop
  exact (F.f_diff i (w := pt c t) (by simp; linarith) (by simp; linarith)).continuousAt.comp
    hp.continuousAt

lemma decay (i : ι) {a b : ℝ} (ha : P.θ / 8 ≤ a) (hb : b ≤ P.θ) {den : ℂ → ℂ} {y : ℝ}
    (hden : ∀ x t, |y| + 1 ≤ |t| → 1 ≤ ‖den (pt x t)‖) :
    Decay (fun w => Γ.f F.D i w / den w) a b := by
  have hθ := P.θ_pos
  intro ε hε
  have ht : Tendsto (fun T : ℝ => 2 * (2 + T) ^ (-a)) atTop (𝓝 (2 * 0)) :=
    ((tendsto_rpow_neg_atTop (by linarith)).comp (tendsto_atTop_add_const_left _ 2 tendsto_id)).const_mul 2
  rw [mul_zero] at ht
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((tendsto_order.1 ht).2 ε hε)
  refine ⟨max T₁ (|y| + 1), fun x t hax hxb ht => ?_⟩
  have hd := hden x t (le_of_max_le_right ht)
  have hf := F.norm_f_le i (x := x) (by linarith) (hxb.trans hb) t
  have h2 : 1 ≤ 2 + |t| := by linarith [abs_nonneg t]
  have hmono : (2 + |t|) ^ (-x) ≤ (2 + |t|) ^ (-a) :=
    Real.rpow_le_rpow_of_exponent_le h2 (by linarith)
  have hT := hT₁ |t| (le_of_max_le_left ht)
  rw [norm_div, div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg (Γ.f F.D i (pt x t))]

lemma den_sub (z : ℂ) (x t : ℝ) (h : |z.im| + 1 ≤ |t|) : 1 ≤ ‖z - pt x t‖ := by
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  simp only [sub_im, pt_im]
  have := abs_sub_abs_le_abs_sub t z.im
  rw [abs_sub_comm] at this
  linarith

lemma den_add (z : ℂ) (x t : ℝ) (h : |z.im| + 1 ≤ |t|) : 1 ≤ ‖z + pt x t‖ := by
  refine le_trans ?_ (Complex.abs_im_le_norm _)
  simp only [add_im, pt_im]
  have := abs_sub_abs_le_abs_sub t (-z.im)
  rw [abs_neg, sub_neg_eq_add, add_comm] at this
  linarith


end Sol

end TruthMines.Results.TwistPatterns.Reflection
