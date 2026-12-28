module

public import TruthMines.Results.VacuumCurvatureContinuation.CarryBound
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! # Relative growth on a short clock interval -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open TruthMines.Results.VacuumCurvatureContinuation.Radial
open TruthMines.Results.VacuumCurvatureContinuation.Fermi
namespace Terminal

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem relative_bound {x dx : ℝ → Y} {f df : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hx : ∀ t ∈ Icc a b, HasDerivAt x (dx t) t)
    (hf : ∀ t ∈ Icc a b, HasDerivAt f (df t) t)
    (h : ∀ t ∈ Icc a b, 0 ≤ df t ∧ ‖dx t‖ ≤ df t*‖x t‖)
    (he : ∀ t ∈ Icc a b, f t - f a ≤ 1/2) : ‖x b‖ ≤ 2*‖x a‖ := by
  have hc : ContinuousOn x (Icc a b) :=
    fun t ht => (hx t ht).continuousAt.continuousWithinAt
  obtain ⟨r,hr,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hc.norm
  let H := fun t => ‖x a‖ + (f t - f a) * ‖x r‖
  have hh (t) (ht : t ∈ Icc a b) : HasDerivAt H (df t*‖x r‖) t :=
    (((hf t ht).sub_const _).mul_const _).const_add _
  have hb : ‖x r‖ ≤ H r := by
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary' hc
      (fun t ht => (hx t (Ico_subset_Icc_self ht)).hasDerivWithinAt)
      (show ‖x a‖ ≤ H a by simp [H])
      (fun t ht => (hh t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hh t (Ico_subset_Icc_self ht)).hasDerivWithinAt) ?_ hr
    intro t ht
    have ht' := Ico_subset_Icc_self ht
    exact (h _ ht').2.trans (mul_le_mul_of_nonneg_left (hm ht') (h _ ht').1)
  change ‖x r‖ ≤ ‖x a‖ + (f r - f a) * ‖x r‖ at hb
  have hr' : ‖x b‖ ≤ ‖x r‖ := hm (right_mem_Icc.mpr hab)
  linarith [mul_le_mul_of_nonneg_right (he r hr) (norm_nonneg (x r))]

theorem bounded_tail {x dx : ℝ → Y} {f df : ℝ → ℝ} {y : ℝ}
    (hc : Tendsto f (𝓝[<] 0) (𝓝 y))
    (hh : ∀ᶠ t in 𝓝[<] (0:ℝ), HasDerivAt x (dx t) t ∧ HasDerivAt f (df t) t ∧
      0 ≤ df t ∧ ‖dx t‖ ≤ df t*‖x t‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[<] 0, ‖x t‖ ≤ C := by
  have he := hh.and (hc.eventually (Ioo_mem_nhds
    (by linarith : y-1/4 < y) (by linarith : y < y+1/4)))
  obtain ⟨u,hu,h⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp he
  obtain ⟨a,ha,hat⟩ := exists_between hu
  refine ⟨1+2*‖x a‖,by linarith [norm_nonneg (x a)],?_⟩
  filter_upwards [Ioo_mem_nhdsLT hat] with b hb
  have hs : Icc a b ⊆ Ioo u 0 := fun _ ht => ⟨ha.trans_le ht.1,ht.2.trans_lt hb.2⟩
  have hi (t) (ht : t ∈ Icc a b) := (h (hs ht)).1
  refine (relative_bound hb.1.le (fun t ht => (hi t ht).1)
    (fun t ht => (hi t ht).2.1) (fun t ht => (hi t ht).2.2) ?_).trans (by linarith)
  intro t ht
  have ha' : y-1/4 < f a := (h (show a ∈ Ioo u 0 from ⟨ha,hat⟩)).2.1
  have ht' : f t < y+1/4 := (h (hs ht)).2.2
  linarith

end Terminal

end TruthMines.Results.VacuumCurvatureContinuation
