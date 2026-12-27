module

public import TruthMines.Results.RingSpinMoments.DiagonalScale
import Mathlib.Tactic.LinearCombination

/-! Diagonal data and the inverse of the radius map. A single smooth
variable will serve as the signed difference of the squared radii. -/
@[expose] public noncomputable section
open Filter
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments

namespace Chart


/-- Extend the local inverse of w = c G / D² and differentiate the
defining relation at the root as well as away from it. -/
lemma radius_inverse {g P D : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hg : ContDiff ℝ ∞ g) (hd : ContDiff ℝ ∞ D) (hd0 : D 0 ≠ 0)
    (h0 : g 0 ≠ 0) (he : ∀ᶠ x in 𝓝 0,
      2 * quartic g x * deriv D x - deriv (quartic g) x * D x = -4 * P x) :
    ∃ u : ℝ → ℝ, ContDiff ℝ ∞ u ∧ u 0 = 0 ∧ ∀ᶠ w in 𝓝 0,
      w * (D (u w))^2 = c * quartic g (u w) ∧
      D (u w)^3 = 4*c*P (u w)*deriv u w := by
  obtain ⟨a,ha,hq⟩ := smooth_ratio (a := fun x => c*g x) (b := fun x => D x^2)
    (contDiff_const.mul hg) (hd.pow 2) (pow_ne_zero 2 hd0)
  have ha0 : a 0 ≠ 0 := left_ne_zero_of_mul (hq.self_of_nhds ▸ mul_ne_zero hc h0 :
      a 0 * D 0 ^ 2 ≠ 0)
  let f := fun x => x * a x
  have hf : ContDiff ℝ ∞ f := contDiff_id.mul ha
  have hdf : deriv f 0 ≠ 0 := by
    erw [((hasDerivAt_id' (0:ℝ)).mul (ha.differentiable (by simp) 0).hasDerivAt).deriv]
    simpa using ha0
  obtain ⟨u,hu,hu0,hi⟩ := inverse hf (zero_mul _) hdf
  have ht : Tendsto u (𝓝 0) (𝓝 0) := by
    simpa only [hu0] using (hu.continuous.continuousAt (x := 0)).tendsto
  have hrel : (fun w => w * (D (u w))^2) =ᶠ[𝓝 0] fun w => c * quartic g (u w) := by
    filter_upwards [ht.eventually hq,hi] with w hw hw'
    unfold f at hw'
    unfold quartic
    linear_combination u w * hw - (D (u w))^2 * hw'
  refine ⟨u,hu,hu0,?_⟩
  filter_upwards [hrel.eventuallyEq_nhds,ht.eventually he] with w hr hs
  refine ⟨hr.self_of_nhds,?_⟩
  have du := (hu.differentiable (by simp) w).hasDerivAt
  have dD := (hd.differentiable (by simp) (u w)).hasDerivAt
  have dG : HasDerivAt (quartic g) (deriv (quartic g) (u w)) (u w) :=
    (show ContDiff ℝ ∞ (quartic g) from contDiff_id.mul hg).differentiable (by simp) _
      |>.hasDerivAt
  have h := (((hasDerivAt_id' w).mul ((dD.comp w du).pow 2)).congr_of_eventuallyEq
    hr.symm).unique ((dG.comp w du).const_mul c)
  simp only [Function.comp_apply] at h
  norm_num at h
  linear_combination D (u w)*h - 2 * deriv D (u w) * deriv u w * hr.self_of_nhds -
    c * deriv u w * hs

end Chart

end TruthMines.Results.RingSpinMoments
