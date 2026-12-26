-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/Integral.lean. Changed imports, module boundaries and namespace.
module

public import TruthMines.Results.TwistPatterns.Reflection.PrimePowers

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology Metric
open scoped ComplexConjugate

namespace TruthMines.Results.TwistPatterns.Reflection
namespace Data

variable {ι : Type*} [DecidableEq ι] (A : Data ι)

lemma norm_two_pi_inv : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
  rw [norm_inv, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  norm_num

lemma Iint_norm_le {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (i : ι) {z : ℂ} (hz : A.lo ≤ z.re)
    (ν : ι) (t : ℝ) :
    ‖A.Iint Dp Dm i z ν t‖ ≤
      (2 * A.CH * (A.Lz i z.im + 1) / Real.pi) * (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2) := by
  have hf1 := A.Γ.norm_fb_le h ν t
  have hf2 := A.Γ.norm_fb_le h (A.X.bar ν) t
  rw [A.Γ.E_bar] at hf2
  have hH1 := A.H_sub_le i ν hz t
  have hH2 := A.H_add_le i ν hz t
  have hL := A.Lz_nonneg i z.im
  have hCH := A.CH_nonneg
  have hEL := A.EL_le ν t _ hL
  have hM : 0 ≤ A.CH * (A.Lz i z.im + A.Γ.ℓ ν t) := by
    have := A.Γ.ℓ_pos ν t; positivity
  have key : ‖A.Γ.fb Dp Dm ν t * A.K.H i ν (1 + z - pt A.P.θ t) -
      A.Γ.fb Dp Dm (A.X.bar ν) t * A.K.H i ν (1 + z + pt A.P.θ t)‖ ≤
        4 * A.CH * (A.Γ.E ν t * (A.Lz i z.im + A.Γ.ℓ ν t)) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have e1 := mul_le_mul hf1 (le_trans (le_add_of_nonneg_right (norm_nonneg _)) hH1)
      (norm_nonneg _) (by linarith [A.Γ.E_nonneg ν t])
    have e2 := mul_le_mul hf2 (le_trans (le_add_of_nonneg_right (norm_nonneg _)) hH2)
      (norm_nonneg _) (by linarith [A.Γ.E_nonneg ν t])
    nlinarith
  unfold Iint
  rw [norm_mul, norm_two_pi_inv]
  have hpi := Real.pi_pos
  calc (2 * Real.pi)⁻¹ * ‖_‖ ≤ (2 * Real.pi)⁻¹ * (4 * A.CH * (A.Γ.E ν t * (A.Lz i z.im + A.Γ.ℓ ν t))) := by
        gcongr
    _ = (2 * A.CH / Real.pi) * (A.Γ.E ν t * (A.Lz i z.im + A.Γ.ℓ ν t)) := by
        field_simp; ring
    _ ≤ (2 * A.CH / Real.pi) * ((A.Lz i z.im + 1) * (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2)) := by
        gcongr
    _ = _ := by ring

lemma Iint_sub_le {Dp Dm Dp' Dm' : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (h' : A.Γ.Ball Dp' Dm')
    {ε : ℝ} (hp : ∀ j s, ‖Dp j s - Dp' j s‖ ≤ ε * A.Γ.ℓ j s)
    (hm : ∀ j s, ‖Dm j s - Dm' j s‖ ≤ ε * A.Γ.ℓ j s) (i : ι) {z : ℂ} (hz : A.lo ≤ z.re)
    (ν : ι) (t : ℝ) :
    ‖A.Iint Dp Dm i z ν t - A.Iint Dp' Dm' i z ν t‖ ≤
      (4 * A.CH * ε * (A.Lz i z.im + 1) / Real.pi) * (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2) := by
  have hf1 := A.Γ.norm_fb_sub_le h h' hp hm ν t
  have hf2 := A.Γ.norm_fb_sub_le h h' hp hm (A.X.bar ν) t
  rw [A.Γ.E_bar, A.Γ.ℓ_bar] at hf2
  have hε : 0 ≤ ε := by
    have := (norm_nonneg _).trans (hp ν t)
    exact nonneg_of_mul_nonneg_left this (A.Γ.ℓ_pos ν t)
  have hH1 := A.H_sub_le i ν hz t
  have hH2 := A.H_add_le i ν hz t
  have hL := A.Lz_nonneg i z.im
  have hCH := A.CH_nonneg
  have hEL := A.EℓL_le ν t _ hL
  have hE0 := A.Γ.E_nonneg ν t
  have hℓ := A.Γ.ℓ_pos ν t
  have key : ‖(A.Γ.fb Dp Dm ν t - A.Γ.fb Dp' Dm' ν t) * A.K.H i ν (1 + z - pt A.P.θ t) -
      (A.Γ.fb Dp Dm (A.X.bar ν) t - A.Γ.fb Dp' Dm' (A.X.bar ν) t) *
        A.K.H i ν (1 + z + pt A.P.θ t)‖ ≤
        8 * A.CH * ε * (A.Γ.E ν t * A.Γ.ℓ ν t * (A.Lz i z.im + A.Γ.ℓ ν t)) := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have e1 := mul_le_mul hf1 (le_trans (le_add_of_nonneg_right (norm_nonneg _)) hH1)
      (norm_nonneg _) (by positivity)
    have e2 := mul_le_mul hf2 (le_trans (le_add_of_nonneg_right (norm_nonneg _)) hH2)
      (norm_nonneg _) (by positivity)
    nlinarith
  have heq : A.Iint Dp Dm i z ν t - A.Iint Dp' Dm' i z ν t = (2 * Real.pi : ℂ)⁻¹ *
      ((A.Γ.fb Dp Dm ν t - A.Γ.fb Dp' Dm' ν t) * A.K.H i ν (1 + z - pt A.P.θ t) -
      (A.Γ.fb Dp Dm (A.X.bar ν) t - A.Γ.fb Dp' Dm' (A.X.bar ν) t) *
        A.K.H i ν (1 + z + pt A.P.θ t)) := by
    unfold Iint; ring
  rw [heq, norm_mul, norm_two_pi_inv]
  have hpi := Real.pi_pos
  calc (2 * Real.pi)⁻¹ * ‖_‖ ≤ (2 * Real.pi)⁻¹ *
        (8 * A.CH * ε * (A.Γ.E ν t * A.Γ.ℓ ν t * (A.Lz i z.im + A.Γ.ℓ ν t))) := by gcongr
    _ = (4 * A.CH * ε / Real.pi) * (A.Γ.E ν t * A.Γ.ℓ ν t * (A.Lz i z.im + A.Γ.ℓ ν t)) := by
        field_simp; ring
    _ ≤ (4 * A.CH * ε / Real.pi) * ((A.Lz i z.im + 1) * (A.Γ.E ν t * A.Γ.ℓ ν t ^ 2)) := by
        gcongr
    _ = _ := by ring

lemma H_continuousAt (i ν : ι) {u : ℂ} (hu : 1 / 2 < u.re) : ContinuousAt (A.K.H i ν) u :=
  ((A.K.holo i ν).differentiableAt
    (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds hu)).continuousAt

lemma Iint_continuous {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (i : ι) {z : ℂ}
    (hz : A.lo ≤ z.re) (ν : ι) : Continuous (A.Iint Dp Dm i z ν) := by
  have c1 := A.Γ.fb_continuous h ν
  have c2 := A.Γ.fb_continuous h (A.X.bar ν)
  have c3 : Continuous fun t : ℝ => A.K.H i ν (1 + z - pt A.P.θ t) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hc : Continuous fun t : ℝ => 1 + z - pt A.P.θ t := by unfold pt; fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => 1 + z - pt A.P.θ t) (g := A.K.H i ν)
      (A.H_continuousAt i ν (A.half_lt_of_ge (A.re_sub_ge hz t))) hc.continuousAt
  have c4 : Continuous fun t : ℝ => A.K.H i ν (1 + z + pt A.P.θ t) := by
    rw [continuous_iff_continuousAt]
    intro t
    have hc : Continuous fun t : ℝ => 1 + z + pt A.P.θ t := by unfold pt; fun_prop
    exact ContinuousAt.comp (f := fun t : ℝ => 1 + z + pt A.P.θ t) (g := A.K.H i ν)
      (A.H_continuousAt i ν (A.half_lt_of_ge (A.re_add_ge hz t))) hc.continuousAt
  unfold Iint
  exact continuous_const.mul ((c1.mul c3).sub (c2.mul c4))

lemma Int_bound {Dp Dm : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) :
    ‖A.Int Dp Dm i z‖ ≤ (2 * A.CH * (A.Lz i z.im + 1) / Real.pi) * A.Γ.η :=
  (A.Γ.sum_bound (fun ν => (A.Iint_continuous h i hz ν).aestronglyMeasurable)
    (A.Iint_norm_le h i hz)).2.2.2

lemma Int_sub_bound {Dp Dm Dp' Dm' : ι → ℝ → ℂ} (h : A.Γ.Ball Dp Dm) (h' : A.Γ.Ball Dp' Dm')
    {ε : ℝ} (hp : ∀ j s, ‖Dp j s - Dp' j s‖ ≤ ε * A.Γ.ℓ j s)
    (hm : ∀ j s, ‖Dm j s - Dm' j s‖ ≤ ε * A.Γ.ℓ j s) (i : ι) {z : ℂ} (hz : A.lo ≤ z.re) :
    ‖A.Int Dp Dm i z - A.Int Dp' Dm' i z‖ ≤
      (4 * A.CH * ε * (A.Lz i z.im + 1) / Real.pi) * A.Γ.η :=
  A.Γ.sum_sub_bound (fun ν => (A.Iint_continuous h i hz ν).aestronglyMeasurable)
    (fun ν => (A.Iint_continuous h' i hz ν).aestronglyMeasurable) (A.Iint_norm_le h i hz)
    (A.Iint_norm_le h' i hz) (A.Iint_sub_le h h' hp hm i hz)

lemma Lz_le_add (i : ι) (y y0 : ℝ) : A.Lz i y ≤ A.Lz i y0 + |y - y0| := by
  have hq := A.X.q_ge i
  unfold Lz
  have h1 : 0 < A.X.q i * (2 + |y0|) := by positivity
  have h2 : A.X.q i * (2 + |y|) ≤ A.X.q i * (2 + |y0|) * (1 + |y - y0|) := by
    have : |y| ≤ |y0| + |y - y0| := by
      calc |y| = |y0 + (y - y0)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have h3 : 2 + |y| ≤ (2 + |y0|) * (1 + |y - y0|) := by
      nlinarith [abs_nonneg y0, abs_nonneg (y - y0)]
    calc A.X.q i * (2 + |y|) ≤ A.X.q i * ((2 + |y0|) * (1 + |y - y0|)) := by gcongr
      _ = _ := by ring
  calc Real.log (A.X.q i * (2 + |y|)) ≤ Real.log (A.X.q i * (2 + |y0|) * (1 + |y - y0|)) :=
        Real.log_le_log (by positivity) h2
    _ = Real.log (A.X.q i * (2 + |y0|)) + Real.log (1 + |y - y0|) :=
        Real.log_mul h1.ne' (by positivity)
    _ ≤ _ := by
        have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + |y - y0|)
        linarith


end Data
end TruthMines.Results.TwistPatterns.Reflection
