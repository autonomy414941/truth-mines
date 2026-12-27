module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DriftHaarLaw
import Mathlib.Tactic

/-!
# Haar spin changes as edges of the directed path estimate

A bound on the field increment suffices even after a site-dependent
weight of log oscillation .12 is included. The law at the next site
is arbitrary. No derivative hypothesis is needed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DriftHaar

open _root_.MeasureTheory DirectionalPin DriftKernel
open scoped RealInnerProductSpace

def channel (μ : Measure (SUN 2)) [IsProbabilityMeasure μ] (Y : C(SUN 2, Row)) :
    C(SUN 2 × SUN 2, ℝ) where
  toFun p := test (Y p.2) p.1 / (∫ z, test (Y p.2) z ∂μ)
  continuous_toFun := by
    have e : Continuous (fun y => ∫ z, test (Y y) z ∂μ) :=
      continuousInt μ (tilt_cont.comp ((Y.continuous.comp continuous_fst).prodMk continuous_snd))
    exact (tilt_cont.comp ((Y.continuous.comp continuous_snd).prodMk continuous_fst)).div
      (e.comp continuous_snd)
      (fun p => (integral_exp_pos (μ := μ) (f := fun x => ⟪Y p.2,row x⟫)
        (finite (test (Y p.2)).continuous)).ne')

theorem channel_eq (μ : Measure (SUN 2)) [IsProbabilityMeasure μ]
    (Y : C(SUN 2, Row)) (H : Row) (x y : SUN 2) :
    channel μ Y (x,y) = plain H (Y y) x / (∫ z, plain H (Y y) z ∂μ) := by
  have h : 0 < ∫ z, test (Y y) z ∂law H := by
    rw [(momentsLaw H (Y y)).1]
    exact div_pos (pos _) (pos _)
  let a := ∫ z, test (Y y) z ∂law H
  change test (Y y) x / (∫ z, test (Y y) z ∂μ) =
    (test (Y y) x / a) / (∫ z, test (Y y) z / a ∂μ)
  rw [integral_div, div_div_div_cancel_right₀ h.ne']

variable {H : Row} {w : C(SUN 2, ℝ)} {Y : C(SUN 2, Row)}
  {ν : Measure (SUN 2)} [IsProbabilityMeasure ν]

theorem perturbed (H : Row) (hw : ∀ g, w g ∈ Set.Icc (0.886:ℝ) 1) :
    IsProbabilityMeasure (changeLaw (law H) w) := by
  have := lawProb H
  refine changeProb _ _ (fun g => le_trans (by norm_num : (0:ℝ) ≤ 0.886) (hw g).1) ?_
  have h := integral_mono (μ := law H) (integrable_const 0.886)
    (finite w.continuous) (fun g => (hw g).1)
  simp only [integral_const,probReal_univ,one_smul] at h
  exact lt_of_lt_of_le (by norm_num) h

theorem logRange {b : ℝ} (hl : -0.12 ≤ b) (hu : b ≤ 0) :
    Real.exp b ∈ Set.Icc (0.886:ℝ) 1 := by
  refine ⟨?_,Real.exp_le_one_iff.mpr hu⟩
  apply le_trans _ (Real.exp_le_exp.mpr hl)
  rw [Real.exp_neg,le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  exact factor.trans (by norm_num)

theorem path {c r : ℝ} (H : Row) (w : C(SUN 2, ℝ))
    (ν : Measure (SUN 2)) [IsProbabilityMeasure ν]
    (Y : C(SUN 2, Row)) (hw : ∀ g, w g ∈ Set.Icc (0.886:ℝ) 1)
    (hr : 0 ≤ r) (hc : ∀ g, Real.exp (‖Y g‖^2/4)-1 ≤ c)
    (hp : 0 < 0.886-(1-0.886)*c) (he : c ≤ r^2*(0.886-(1-0.886)*c)) :
    letI := perturbed H hw
    Path r (changeLaw (law H) w) ν (channel (changeLaw (law H) w) Y) 1 := by
  let := perturbed H hw
  have h (y : SUN 2) := shifted (H := H) (by norm_num : 0 < (0.886:ℝ)) hw (hc y)
    hp (sq_nonneg r) he
  apply ofColumns _ _ hr
  · intro y
    simp_rw [channel_eq _ Y H]
    exact (h y).1
  · intro y
    simp_rw [channel_eq _ Y H]
    exact (h y).2

theorem at110 (hw : ∀ g, w g ∈ Set.Icc (0.886:ℝ) 1)
    (hy : ∀ g, ‖Y g‖ ≤ 0.8) :
    letI := perturbed H hw
    Path 0.45 (changeLaw (law H) w) ν (channel (changeLaw (law H) w) Y) 1 := by
  apply path (c := 0.174) _ _ _ _ hw (by norm_num) _ (by norm_num) (by norm_num)
  intro y
  have h := Real.exp_bound' (x := 0.8^2/4) (by norm_num) (by norm_num)
    (n := 6) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have a := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hy y) 2) (by norm_num : (0:ℝ) ≤ 4))
  linarith only [h,a]

theorem at111 (hw : ∀ g, w g ∈ Set.Icc (0.886:ℝ) 1)
    (hy : ∀ g, ‖Y g‖ ≤ 0.65) :
    letI := perturbed H hw
    Path 0.36 (changeLaw (law H) w) ν (channel (changeLaw (law H) w) Y) 1 := by
  apply path (c := 0.112) _ _ _ _ hw (by norm_num) _ (by norm_num) (by norm_num)
  intro y
  have h := Real.exp_bound' (x := 0.65^2/4) (by norm_num) (by norm_num)
    (n := 6) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  have a := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (hy y) 2) (by norm_num : (0:ℝ) ≤ 4))
  linarith only [h,a]

end TruthMines.Core.MeasureTheory.GaugeTheory.DriftHaar
