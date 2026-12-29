module

public import TruthMines.Results.VacuumCumulativeContinuation.Kato
import Mathlib.Tactic.Linarith

/-! # Elementary comparison on compact time intervals -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar
variable {a b r K B : ℝ} {f g h H : ℝ → ℝ}

theorem primitive_cont (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (fun s => ∫ u in a..s, f u) (Icc a b) := by
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (hf.intervalIntegrable_of_Icc hab (μ := volume)) (a := a) left_mem_uIcc
  rwa [uIcc_of_le hab] at hc

theorem primitive_deriv (hf : ContinuousOn f (Icc a b)) {s : ℝ} (hs : s ∈ Ioo a b) :
    HasDerivAt (fun z => ∫ u in a..z, f u) (f s) s :=
  intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
    ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
    (hf.continuousAt (Icc_mem_nhds hs.1 hs.2))

theorem interval_increase (hf : ContinuousOn f (Icc a b))
    (hd : ∀ s ∈ Ioo a b, ∃ d, HasDerivAt f d s ∧ 0 ≤ d) :
    MonotoneOn f (Icc a b) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hf
  · rw [interior_Icc]
    intro s hs
    obtain ⟨d,hd,_⟩ := hd s hs
    exact hd.differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro s hs
    obtain ⟨d,hd,hn⟩ := hd s hs
    rwa [hd.deriv]

theorem interval_loss (hr : 0 ≤ r) (hf : ContinuousOn f (Icc 0 r))
    (hg : ContinuousOn g (Icc 0 r))
    (hd : ∀ s ∈ Ioo 0 r, ∃ d, HasDerivAt f d s ∧ -g s ≤ d) :
    f 0 ≤ f r + ∫ s in (0:ℝ)..r, g s := by
  have hi := interval_increase (hf.add (primitive_cont hr hg)) (fun s hs => by
    obtain ⟨d,hd,hn⟩ := hd s hs
    exact ⟨_,hd.add (primitive_deriv hg hs),by linarith only [hn]⟩)
  simpa only [Pi.add_apply,intervalIntegral.integral_same,add_zero] using
    hi (left_mem_Icc.mpr hr) (right_mem_Icc.mpr hr) hr

def rayFactor (K : ℝ) (H : ℝ → ℝ) (s : ℝ) := Real.exp (K * ∫ u in (0:ℝ)..s, H u)

theorem rayFactor_cont (K : ℝ) (hr : 0 ≤ r) (hc : ContinuousOn H (Icc 0 r)) :
    ContinuousOn (rayFactor K H) (Icc 0 r) :=
  Real.continuous_exp.comp_continuousOn ((primitive_cont hr hc).const_mul K)

theorem rayFactor_deriv (K : ℝ) (hc : ContinuousOn H (Icc 0 r)) {s : ℝ} (hs : s ∈ Ioo 0 r) :
    HasDerivAt (rayFactor K H) (rayFactor K H s * (K*H s)) s :=
  ((primitive_deriv hc hs).const_mul K).exp

end TruthMines.Results.VacuumCumulativeContinuation
