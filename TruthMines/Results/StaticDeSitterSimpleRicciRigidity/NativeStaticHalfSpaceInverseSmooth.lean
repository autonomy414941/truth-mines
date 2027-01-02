/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticFiniteReflectionExtension
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # Finite-order local extension and smooth inverse germs on a half-space

Different finite extensions are allowed at every order. The actual
inverse is the same local homeomorphism inverse on the admitted side. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric
open scoped Topology ContDiff

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem local_halfSpace_finite_extension (k : ℕ) (f : (ℝ×E)→F) {x : ℝ×E}
    (hx : x∈positiveHalfSpace E)
    (hf : ContDiffWithinAt ℝ k f (positiveHalfSpace E) x) :
    ∃ g : (ℝ×E)→F, ContDiff ℝ k g ∧ g=ᶠ[𝓝[positiveHalfSpace E] x] f := by
  obtain ⟨U,hU,hxU,hC⟩ := hf.contDiffOn' le_rfl (by simp)
  rw [insert_eq_of_mem hx] at hC
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  let b : ContDiffBump x := ⟨r/4,r/2,by linarith,by linarith⟩
  let F₀ := fun z=>b z • f z
  have hF : ContDiffOn ℝ k F₀ (positiveHalfSpace E) := by
    intro z hz
    by_cases hzU : z∈U
    · exact (b.contDiffWithinAt.smul (hC z ⟨hz,hzU⟩)).mono_of_mem_nhdsWithin
        (inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hzU)))
    · have hzC : z∉closedBall x (r/2) := fun h=>hzU (hrU (by
        exact (mem_closedBall.mp h).trans_lt (by linarith)))
      have hN := isClosed_closedBall.isOpen_compl.mem_nhds hzC
      apply (contDiffWithinAt_const (c:=(0:F))).congr_of_eventuallyEq_of_mem _ hz
      filter_upwards [mem_nhdsWithin_of_mem_nhds hN] with w hw
      have hb : b w=0 := b.zero_of_le_dist (by
        change ¬ dist w x≤r/2 at hw
        exact (lt_of_not_ge hw).le)
      simp [F₀,hb]
  obtain ⟨g,hg,hEq⟩ := finite_halfSpace_extension k F₀ hF
  have hnear : F₀=ᶠ[𝓝[positiveHalfSpace E] x] f := by
    filter_upwards [b.eventuallyEq_one.filter_mono nhdsWithin_le_nhds] with z hz
    change b z=1 at hz
    simp [F₀,hz]
  have he : g=ᶠ[𝓝[positiveHalfSpace E] x] F₀ := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact hEq hz
  exact ⟨g,hg,he.trans hnear⟩

variable [CompleteSpace E]

theorem halfSpace_local_inverse_smooth
    (P : OpenPartialHomeomorph (ℝ×E) (ℝ×E)) {x : ℝ×E}
    (hxP : x∈P.source) (hx : x∈positiveHalfSpace E)
    (hPx : P x∈positiveHalfSpace E)
    (hC : ContDiffAt ℝ 1 P x)
    (hD : Function.Bijective (fderiv ℝ P x))
    (hS : ContDiffWithinAt ℝ ∞ P (positiveHalfSpace E) x)
    (hMap : MapsTo P.symm (P.target∩positiveHalfSpace E) (positiveHalfSpace E)) :
    ContDiffWithinAt ℝ ∞ P.symm (positiveHalfSpace E) (P x) := by
  refine contDiffWithinAt_infty.mpr fun k=>?_
  let l := max k 1
  have hkl : k≤l := le_max_left _ _
  have hl : 1≤l := le_max_right _ _
  obtain ⟨g,hg,hEg⟩ := local_halfSpace_finite_extension l P hx (hS.of_le (by simp))
  have hgx : g x=P x := hEg.self_of_nhdsWithin hx
  have hDg : fderiv ℝ g x=fderiv ℝ P x := by
    have hU : UniqueDiffWithinAt ℝ (positiveHalfSpace E) x := positiveHalfSpace_uniqueDiff x hx
    rw [←(hC.differentiableAt (by simp : (1:ℕ∞ω)≠0)).fderivWithin hU]
    rw [←(hg.differentiable (by exact_mod_cast (show l≠0 by omega)) x).fderivWithin hU]
    exact hEg.fderivWithin_eq_of_mem hx
  let L := (LinearEquiv.ofBijective (fderiv ℝ P x).toLinearMap hD).toContinuousLinearEquiv
  have hL : HasFDerivAt g (L : (ℝ×E)→L[ℝ](ℝ×E)) x := by
    have hh := (hg.differentiable (by exact_mod_cast (show l≠0 by omega)) x).hasFDerivAt
    rw [hDg] at hh
    convert hh using 1
    ext z <;> rfl
  have hln : (l:ℕ∞ω)≠0 := by exact_mod_cast (show l≠0 by omega)
  let Q := hg.contDiffAt.toOpenPartialHomeomorph g hL hln
  have hxQ : x∈Q.source := hg.contDiffAt.mem_toOpenPartialHomeomorph_source hL hln
  have hQ : ContDiffAt ℝ (l:ℕ∞ω) Q.symm (P x) := by
    rw [←hgx]
    exact hg.contDiffAt.to_localInverse hL hln
  have hPxP : P x∈P.target := P.map_source hxP
  have ht : Tendsto P.symm (𝓝[positiveHalfSpace E] (P x)) (𝓝[positiveHalfSpace E] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hh := (P.continuousAt_symm hPxP).tendsto.mono_left
        (show 𝓝[positiveHalfSpace E] (P x)≤𝓝 (P x) from nhdsWithin_le_nhds)
      rwa [P.left_inv hxP] at hh
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (P.open_target.mem_nhds hPxP)] with y hy hy'
      exact hMap ⟨hy',hy⟩
  have hT : ∀ᶠ y in 𝓝[positiveHalfSpace E] (P x), y∈P.target :=
    mem_nhdsWithin_of_mem_nhds (P.open_target.mem_nhds hPxP)
  have hQs : ∀ᶠ y in 𝓝[positiveHalfSpace E] (P x), P.symm y∈Q.source :=
    ht (mem_nhdsWithin_of_mem_nhds (Q.open_source.mem_nhds hxQ))
  have hG : ∀ᶠ y in 𝓝[positiveHalfSpace E] (P x), g (P.symm y)=P (P.symm y) := ht hEg
  have hSymm : P.symm=ᶠ[𝓝[positiveHalfSpace E] (P x)] Q.symm := by
    filter_upwards [hT,hQs,hG] with y hy hqs hEq
    have h : Q (P.symm y)=y := hEq.trans (P.right_inv hy)
    calc
      P.symm y=Q.symm (Q (P.symm y)) := (Q.left_inv hqs).symm
      _=Q.symm y := congrArg Q.symm h
  exact (hQ.of_le (by exact_mod_cast hkl)).contDiffWithinAt.congr_of_eventuallyEq_of_mem hSymm hPx

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
