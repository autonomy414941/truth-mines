-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/Integral.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Reflection.KernelIntegral

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection
namespace Data

variable {ι : Type*} [DecidableEq ι] (A : Data ι)

lemma combo_le {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (ν : ι) (t : ℝ) {x1 x2 : ℂ} {L : ℝ}
    (hL : 0 ≤ L) (h1 : ‖x1‖ ≤ A.CH * (L + A.Γ.ℓ ν t)) (h2 : ‖x2‖ ≤ A.CH * (L + A.Γ.ℓ ν t)) :
    ‖(2 * Real.pi : ℂ)⁻¹ * (A.Γ.fb Dp Dm ν t * x1 - A.Γ.fb Dp Dm (A.X.bar ν) t * x2)‖ ≤
      (2 * A.CH * (L + 1) / Real.pi) * (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2) := by
  have hf1 := A.Γ.norm_fb_le h ν t
  have hf2 := A.Γ.norm_fb_le h (A.X.bar ν) t
  rw [A.Γ.E_bar] at hf2
  have hCH := A.CH_nonneg
  have hEL := A.EL_le ν t _ hL
  have key : ‖A.Γ.fb Dp Dm ν t * x1 - A.Γ.fb Dp Dm (A.X.bar ν) t * x2‖ ≤
        4 * A.CH * (A.Γ.E ν t * (L + A.Γ.ℓ ν t)) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have e1 := mul_le_mul hf1 h1 (norm_nonneg _) (by linarith [A.Γ.E_nonneg ν t])
    have e2 := mul_le_mul hf2 h2 (norm_nonneg _) (by linarith [A.Γ.E_nonneg ν t])
    nlinarith
  rw [norm_mul, norm_two_pi_inv]
  have hpi := Real.pi_pos
  calc (2 * Real.pi)⁻¹ * ‖_‖ ≤ (2 * Real.pi)⁻¹ * (4 * A.CH * (A.Γ.E ν t * (L + A.Γ.ℓ ν t))) := by
        gcongr
    _ = (2 * A.CH / Real.pi) * (A.Γ.E ν t * (L + A.Γ.ℓ ν t)) := by
        field_simp; ring
    _ ≤ (2 * A.CH / Real.pi) * ((L + 1) * (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2)) := by
        gcongr
    _ = _ := by ring

def Iint' (Dp Dm : ι → ℝ → ℂ) (i : ι) (z : ℂ) (ν : ι) (t : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * (A.Γ.fb Dp Dm ν t * deriv (A.K.H i ν) (1 + z - pt A.P.θ t) -
    A.Γ.fb Dp Dm (A.X.bar ν) t * deriv (A.K.H i ν) (1 + z + pt A.P.θ t))

lemma Iint'_norm_le {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (i : ι) {z : ℂ} (hz : A.lo ≤ z.re)
    (ν : ι) (t : ℝ) :
    ‖A.Iint' Dp Dm i z ν t‖ ≤
      (2 * A.CH * (A.Lz i z.im + 1) / Real.pi) * (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2) :=
  A.combo_le h ν t (A.Lz_nonneg i z.im)
    (le_trans (le_add_of_nonneg_left (norm_nonneg _)) (A.H_sub_le i ν hz t))
    (le_trans (le_add_of_nonneg_left (norm_nonneg _)) (A.H_add_le i ν hz t))

lemma H_hasDerivAt (i ν : ι) {u : ℂ} (hu : 1 / 2 < u.re) :
    HasDerivAt (A.K.H i ν) (deriv (A.K.H i ν) u) u :=
  ((A.K.holo i ν).differentiableAt
    (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hu)).hasDerivAt

lemma deriv_H_continuousAt (i ν : ι) {u : ℂ} (hu : 1 / 2 < u.re) :
    ContinuousAt (deriv (A.K.H i ν)) u := by
  have hO : IsOpen {u : ℂ | 1 / 2 < u.re} := isOpen_lt continuous_const Complex.continuous_re
  exact (((A.K.holo i ν).deriv hO).differentiableAt (hO.mem_nhds hu)).continuousAt

lemma Iint_hasDerivAt {Dp Dm : ι → ℝ → ℂ} (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) (ν : ι) (t : ℝ) :
    HasDerivAt (fun z => A.Iint Dp Dm i z ν t) (A.Iint' Dp Dm i z ν t) z := by
  have h1 : HasDerivAt (fun z => A.K.H i ν (1 + z - pt A.P.θ t))
      (deriv (A.K.H i ν) (1 + z - pt A.P.θ t)) z := by
    have := (A.H_hasDerivAt i ν (A.half_lt_of_ge (A.re_sub_ge hz t))).comp z
      (((hasDerivAt_id z).const_add 1).sub_const (pt A.P.θ t))
    simp only [mul_one] at this
    exact this
  have h2 : HasDerivAt (fun z => A.K.H i ν (1 + z + pt A.P.θ t))
      (deriv (A.K.H i ν) (1 + z + pt A.P.θ t)) z := by
    have := (A.H_hasDerivAt i ν (A.half_lt_of_ge (A.re_add_ge hz t))).comp z
      (((hasDerivAt_id z).const_add 1).add_const (pt A.P.θ t))
    simp only [mul_one] at this
    exact this
  unfold Iint Iint'
  exact ((h1.const_mul _).sub (h2.const_mul _)).const_mul _

lemma Iint'_continuous {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (i : ι) {z : ℂ}
    (hz : A.lo ≤ z.re) (ν : ι) : Continuous (A.Iint' Dp Dm i z ν) := by
  have c1 := A.Γ.fb_continuous h ν
  have c2 := A.Γ.fb_continuous h (A.X.bar ν)
  have c3 : Continuous fun t : ℝ => deriv (A.K.H i ν) (1 + z - pt A.P.θ t) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hc : Continuous fun t : ℝ => 1 + z - pt A.P.θ t := by unfold pt; fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => 1 + z - pt A.P.θ t) (g := deriv (A.K.H i ν))
      (A.deriv_H_continuousAt i ν (A.half_lt_of_ge (A.re_sub_ge hz t))) hc.continuousAt
  have c4 : Continuous fun t : ℝ => deriv (A.K.H i ν) (1 + z + pt A.P.θ t) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hc : Continuous fun t : ℝ => 1 + z + pt A.P.θ t := by unfold pt; fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => 1 + z + pt A.P.θ t) (g := deriv (A.K.H i ν))
      (A.deriv_H_continuousAt i ν (A.half_lt_of_ge (A.re_add_ge hz t))) hc.continuousAt
  unfold Iint'
  exact continuous_const.mul ((c1.mul c3).sub (c2.mul c4))

lemma integral_Iint_hasDerivAt {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (i : ι) {z₀ : ℂ}
    (hz₀ : A.lo < z₀.re) (ν : ι) :
    HasDerivAt (fun z => ∫ t, A.Iint Dp Dm i z ν t) (∫ t, A.Iint' Dp Dm i z₀ ν t) z₀ := by
  set ε := min 1 (z₀.re - A.lo) with hε
  have hε0 : 0 < ε := lt_min one_pos (by linarith)
  have hball : ∀ z ∈ Metric.ball z₀ ε, A.lo ≤ z.re ∧ |z.im - z₀.im| ≤ 1 := by
    intro z hz
    rw [Metric.mem_ball, Complex.dist_eq] at hz
    have h1 : |z.re - z₀.re| ≤ ‖z - z₀‖ := by
      rw [← Complex.sub_re]; exact Complex.abs_re_le_norm _
    have h2 : |z.im - z₀.im| ≤ ‖z - z₀‖ := by
      rw [← Complex.sub_im]; exact Complex.abs_im_le_norm _
    have h3 : ε ≤ z₀.re - A.lo := min_le_right _ _
    have h4 : ε ≤ 1 := min_le_left _ _
    constructor
    · have := neg_abs_le (z.re - z₀.re); linarith
    · linarith
  have hc := A.CH_nonneg
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := fun z t => A.Iint' Dp Dm i z ν t)
    (bound := fun t => (2 * A.CH * (A.Lz i z₀.im + 2) / Real.pi) * (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2))
    (Metric.ball_mem_nhds z₀ hε0) ?_ ?_ ?_ ?_ ?_ ?_).2
  · filter_upwards [Metric.ball_mem_nhds z₀ hε0] with z hz
    exact (A.Iint_continuous h i (hball z hz).1 ν).aestronglyMeasurable
  · exact ((A.Γ.int ν).const_mul _).mono' (A.Iint_continuous h i hz₀.le ν).aestronglyMeasurable
      (Eventually.of_forall (A.Iint_norm_le h i hz₀.le ν))
  · exact (A.Iint'_continuous h i hz₀.le ν).aestronglyMeasurable
  · refine Eventually.of_forall (fun t z hz => ?_)
    obtain ⟨h1, h2⟩ := hball z hz
    refine (A.Iint'_norm_le h i h1 ν t).trans ?_
    have := A.Lz_le_add i z.im z₀.im
    have hE := mul_nonneg (A.Γ.E_nonneg ν t) (sq_nonneg (A.Γ.ℓ ν t))
    have hpi := Real.pi_pos
    apply mul_le_mul_of_nonneg_right _ hE
    apply div_le_div_of_nonneg_right _ hpi.le
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  · exact (A.Γ.int ν).const_mul _
  · exact Eventually.of_forall (fun t z hz => A.Iint_hasDerivAt i (hball z hz).1 ν t)

lemma integral_Iint_norm_le {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (i : ι) {z : ℂ}
    (hz : A.lo ≤ z.re) (ν : ι) :
    ‖∫ t, A.Iint Dp Dm i z ν t‖ ≤
      (2 * A.CH * (A.Lz i z.im + 1) / Real.pi) * ∫ t, A.Γ.E ν t * A.Γ.ℓ ν t ^ 2 := by
  have hi := ((A.Γ.int ν).const_mul (2 * A.CH * (A.Lz i z.im + 1) / Real.pi))
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul]
  exact integral_mono ((hi.mono' (A.Iint_continuous h i hz ν).aestronglyMeasurable
    (Eventually.of_forall (A.Iint_norm_le h i hz ν))).norm) hi (A.Iint_norm_le h i hz ν)

lemma Int_differentiableOn {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (i : ι) :
    DifferentiableOn ℂ (A.Int Dp Dm i) {z | A.lo < z.re} := by
  intro z₀ hz₀
  set M := |z₀.im| + 1
  set V := {z : ℂ | A.lo < z.re} ∩ {z : ℂ | |z.im| < M}
  have hV : IsOpen V := (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const)
  have hz₀V : z₀ ∈ V := ⟨hz₀, show |z₀.im| < M by simp only [M]; linarith⟩
  have hd : DifferentiableOn ℂ (A.Int Dp Dm i) V := by
    have hc := A.CH_nonneg
    have hpi := Real.pi_pos
    refine differentiableOn_tsum_of_summable_norm
      (u := fun ν => (2 * A.CH * (Real.log (A.X.q i * (2 + M)) + 1) / Real.pi) *
        ∫ t, A.Γ.E ν t * A.Γ.ℓ ν t ^ 2) (A.Γ.summ.mul_left _) (fun ν z hz =>
          (A.integral_Iint_hasDerivAt h i hz.1 ν).differentiableAt.differentiableWithinAt) hV ?_
    intro ν z hz
    refine (A.integral_Iint_norm_le h i (le_of_lt hz.1) ν).trans ?_
    have hL : A.Lz i z.im ≤ Real.log (A.X.q i * (2 + M)) := by
      unfold Lz
      have := A.X.q_ge i
      apply Real.log_le_log (by positivity)
      have : |z.im| < M := hz.2
      gcongr
    have hI : 0 ≤ ∫ t, A.Γ.E ν t * A.Γ.ℓ ν t ^ 2 :=
      integral_nonneg fun t => mul_nonneg (A.Γ.E_nonneg ν t) (sq_nonneg _)
    gcongr
  exact ((hd z₀ hz₀V).differentiableAt (hV.mem_nhds hz₀V)).differentiableWithinAt


end Data
end TruthMines.Results.TwistPatterns.Reflection
