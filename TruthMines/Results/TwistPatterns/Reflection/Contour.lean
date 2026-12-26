-- SPDX-License-Identifier: Apache-2.0
-- Adapted for Truth Mines from Gu–Iskander, selberg-class-counterexamples (bee3461a),
-- Reflection/Contour.lean. Use normalized residues from Core.
module

public import TruthMines.Results.TwistPatterns.Reflection.Boundary
public import TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Rectangle

@[expose] public section
noncomputable section

open Complex MeasureTheory Filter Set Topology

open scoped Interval

namespace TruthMines.Results.TwistPatterns.Reflection

open TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Rectangle

def HIntegral (g : ℂ → ℂ) (a b y : ℝ) : ℂ := ∫ x in a..b, g (pt x y)

def Decay (g : ℂ → ℂ) (a b : ℝ) : Prop :=
  ∀ ε > 0, ∃ T₀, ∀ x t, a ≤ x → x ≤ b → T₀ ≤ |t| → ‖g (pt x t)‖ ≤ ε

lemma hint_small {g : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b) (hg : Decay g a b) :
    ∀ ε > 0, ∃ T₀, ∀ y, T₀ ≤ |y| → ‖HIntegral g a b y‖ ≤ ε := by
  intro ε hε
  have hba : 0 < b - a + 1 := by linarith
  obtain ⟨T₀, hT⟩ := hg (ε / (b - a + 1)) (div_pos hε hba)
  refine ⟨T₀, fun y hy => ?_⟩
  rw [HIntegral]
  have hb : ∀ x ∈ Ι a b, ‖g (↑x + ↑y * I)‖ ≤ ε / (b - a + 1) := by
    intro x hx
    rw [Set.uIoc_of_le hab] at hx
    exact hT x y hx.1.le hx.2 hy
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hb
  have h2 : ε / (b - a + 1) * |b - a| ≤ ε := by
    rw [abs_of_nonneg (by linarith), div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  exact h1.trans h2

lemma hint_tendsto {g : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b) (hg : Decay g a b) {u : ℝ → ℝ}
    (hu : ∀ T, 0 ≤ T → |u T| = T) :
    Tendsto (fun T : ℝ => HIntegral g a b (u T)) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨T₀, hT⟩ := hint_small hab hg (ε / 2) (by positivity)
  refine ⟨max T₀ 0, fun T hT' => ?_⟩
  rw [dist_zero_right]
  have h0 : 0 ≤ T := le_of_max_le_right hT'
  have := hT (u T) (by rw [hu T h0]; exact le_of_max_le_left hT')
  linarith


lemma vint_tendsto {g : ℂ → ℂ} {x : ℝ} (hg : Integrable (fun t => g (pt x t))) :
    Tendsto (fun T : ℝ => verticalEdge g x (-T) T) atTop
      (𝓝 ((∫ t, g (pt x t)) / (2 * Real.pi))) :=
  (intervalIntegral_tendsto_integral hg tendsto_neg_atTop_atBot tendsto_id).div_const _

lemma rect_tendsto {g : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b) (hg : Decay g a b)
    (ha : Integrable (fun t => g (pt a t))) (hb : Integrable (fun t => g (pt b t))) :
    Tendsto (fun T : ℝ => boundaryIntegral g a b (-T) T) atTop
      (𝓝 (((∫ t, g (pt b t)) - ∫ t, g (pt a t)) / (2 * Real.pi))) := by
  have h1 := hint_tendsto hab hg (u := fun T => -T) (fun T hT => by rw [abs_neg, abs_of_nonneg hT])
  have h2 := hint_tendsto hab hg (u := fun T => T) (fun _ hT => abs_of_nonneg hT)
  have h := ((vint_tendsto hb).sub (vint_tendsto ha)).add
    ((h1.div_const (2 * Real.pi * I)).sub (h2.div_const (2 * Real.pi * I)))
  rw [sub_div]
  simp only [zero_div, sub_zero, add_zero] at h
  exact h

lemma rect_sub_strip {a b T : ℝ} (hab : a ≤ b) :
    closedRect a b (-T) T ⊆ {w : ℂ | a ≤ w.re ∧ w.re ≤ b} := by
  intro w hw
  simpa only [closedRect, mem_reProdIm, uIcc_of_le hab, mem_ofPred_eq, mem_Icc] using
    (show w.re ∈ Set.uIcc a b from (mem_reProdIm.mp hw).1)

theorem shift_noPole {g : ℂ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hd : ∀ w : ℂ, a ≤ w.re → w.re ≤ b → DifferentiableAt ℂ g w) (hg : Decay g a b)
    (ha : Integrable (fun t => g (pt a t))) (hb : Integrable (fun t => g (pt b t))) :
    ∫ t, g (pt b t) = ∫ t, g (pt a t) := by
  have hlim := rect_tendsto hab hg ha hb
  have hz : ∀ T : ℝ, boundaryIntegral g a b (-T) T = 0 := by
    intro T
    exact boundaryIntegral_zero (fun w hw =>
      (hd w (rect_sub_strip hab hw).1 (rect_sub_strip hab hw).2).differentiableWithinAt)
  have h := tendsto_nhds_unique (hlim.congr' (Eventually.of_forall hz)) tendsto_const_nhds
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp h).resolve_right (by simp [Real.pi_ne_zero]))

theorem shift_pole {h : ℂ → ℂ} {a b : ℝ} {z : ℂ} (hza : a < z.re) (hzb : z.re < b)
    (hd : ∀ w : ℂ, a ≤ w.re → w.re ≤ b → DifferentiableAt ℂ h w)
    (hg : Decay (fun w => h w / (z - w)) a b)
    (ha : Integrable (fun t => h (pt a t) / (z - pt a t)))
    (hb : Integrable (fun t => h (pt b t) / (z - pt b t))) :
    (∫ t, h (pt b t) / (z - pt b t)) - ∫ t, h (pt a t) / (z - pt a t) =
      -(2 * Real.pi : ℂ) * h z := by
  have hab : a ≤ b := by linarith
  have hlim := rect_tendsto (g := fun w => h w / (z - w)) hab hg ha hb
  have hval : ∀ T : ℝ, |z.im| < T →
      boundaryIntegral (fun w => h w / (z - w)) a b (-T) T = -h z := by
    intro T hT
    have hi : z ∈ innerRect a b (-T) T :=
      mem_reProdIm.mpr ⟨⟨hza, hzb⟩, abs_lt.mp hT⟩
    have res := residues (s := {z}) (r := fun _ => -h z)
      (f := fun w => h w / (z - w)) (a := a) (b := b) (c := -T) (d := T)
      (by simpa using hi) (by
        intro w hw
        have hne : w ≠ z := by simpa using hw.2
        have hstrip := rect_sub_strip hab hw.1
        exact ((hd w hstrip.1 hstrip.2).div (differentiableAt_const z |>.sub differentiableAt_id)
          (sub_ne_zero.mpr hne.symm)).differentiableWithinAt) (by
        simp only [Finset.mem_singleton, forall_eq]
        refine (tendsto_nhdsWithin_of_tendsto_nhds
          (hd z hza.le hzb.le).continuousAt.tendsto.neg).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w (hne : w ≠ z)
        have : z - w ≠ 0 := sub_ne_zero.mpr hne.symm
        field_simp
        ring)
    simpa using res
  have hev : (fun T : ℝ => boundaryIntegral (fun w => h w / (z - w)) a b (-T) T) =ᶠ[atTop]
      fun _ => -h z :=
    eventually_atTop.mpr ⟨|z.im| + 1, fun T hT => hval T (by linarith)⟩
  have hu := tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds
  rw [(div_eq_iff (by simp [Real.pi_ne_zero])).mp hu]
  ring

end TruthMines.Results.TwistPatterns.Reflection
