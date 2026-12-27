module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-! Local smooth components, represented by functions on the entire chart. -/
@[expose] public noncomputable section
open Metric Filter
open scoped ContDiff Topology
namespace TruthMines.Results.RingSpinMoments

namespace Chart


lemma extension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (h : ∀ᶠ x in 𝓝 (0 : E), ContDiffAt ℝ ∞ f x) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 0] f := by
  obtain ⟨r,hr,hs⟩ := nhds_basis_closedBall.eventually_iff.mp h
  let b : ContDiffBump (0 : E) := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  refine ⟨fun x => b x * f x,contDiff_iff_contDiffAt.mpr fun x => ?_,?_⟩
  · by_cases hb : x ∈ tsupport b
    · rw [b.tsupport_eq] at hb
      exact b.contDiffAt.mul (hs hb)
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hb] with y hy
    rw [hy,Pi.zero_apply,zero_mul]
  · filter_upwards [b.eventuallyEq_one] with y hy
    rw [hy,Pi.one_apply,one_mul]

lemma inverse {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0) (hn : deriv f 0 ≠ 0) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g 0 = 0 ∧ ∀ᶠ x in 𝓝 0, f (g x) = x := by
  have hd := hf.differentiable (by simp)
  have he := (hd 0).hasDerivAt.hasFDerivAt_equiv hn
  have hi := hf.contDiffAt (x := 0)
  let e := hi.toOpenPartialHomeomorph f he (by simp)
  have ht : (0:ℝ) ∈ e.target :=
    h0 ▸ hi.image_mem_toOpenPartialHomeomorph_target he (by simp)
  have hz : e.symm 0 = 0 := by
    have he0 : e.symm (f 0) = 0 := e.left_inv (hi.mem_toOpenPartialHomeomorph_source he (by simp))
    rw [h0] at he0
    exact he0
  have hn' : ∀ᶠ x in 𝓝 0, deriv f (e.symm x) ≠ 0 := by
    have hc := (contDiff_infty_iff_deriv.mp hf).2.continuous.continuousAt.comp
      (e.symm.continuousAt ht)
    exact hc.eventually_ne (by simpa only [Function.comp_apply,hz] using hn)
  have hne := e.open_target.eventually_mem ht
  have h : ∀ᶠ x in 𝓝 0, ContDiffAt ℝ ∞ e.symm x := by
    filter_upwards [hne,hn'] with x hx hx'
    exact e.contDiffAt_symm_deriv hx' hx (hd _).hasDerivAt hf.contDiffAt
  obtain ⟨g,hg,heq⟩ := extension h
  refine ⟨g,hg,heq.self_of_nhds.trans hz,?_⟩
  filter_upwards [heq,hne] with y hy hty
  rw [hy]
  exact e.right_inv hty

end Chart

end TruthMines.Results.RingSpinMoments
