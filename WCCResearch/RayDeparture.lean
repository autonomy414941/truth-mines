module
public import WCCResearch.RayOrder

public import TruthMines.Core.Geometry.Lorentzian.CauchyNeighborhood

/-!
# Positive affine time lies above the marked Cauchy surface

A normal coordinate on a spacelike patch differentiates strictly positively
at the prescribed initial phase. A causal return to the initial slice would
keep an entire initial segment on that slice, contradicting this derivative.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship

namespace Weighted

open TruthMines.Core.Geometry.Lorentzian.MGHD
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TopologicalSpace

namespace Rays

variable {a : Data} (D : Development a)
local notation "I₃" => 𝓘(ℝ, Space)
local notation "I₄" => 𝓘(ℝ, Model)
local notation "Iₚ" => 𝓘(ℝ, ℝ × Space)
variable {x v : Space}

theorem patch_tangent (P : D.marking.CausalPatch D.orient)
    (hx : D.marking.map x ∈ P.domain) (v : Space) :
    (mfderiv I₄ Iₚ P.chart (D.marking.map x)
      (mfderiv I₃ I₄ D.marking.map x v)).1 = 0 := by
  let f := (P.chart : D.M → ℝ × Space) ∘ D.marking.map
  have hp := P.smooth.contMDiffAt (P.chart.open_source.mem_nhds (P.inside hx))
  have hm := D.marking.embedded.contMDiff
  have hd : DifferentiableAt ℝ f x :=
    mdifferentiableAt_iff_differentiableAt.mp
      ((hp.comp x (hm x)).mdifferentiableAt (by simp))
  let L := ContinuousLinearMap.fst ℝ ℝ Space
  have he : (fun _ : Space => (0 : ℝ)) =ᶠ[𝓝 x] L ∘ f := by
    filter_upwards [hm.continuous.continuousAt.preimage_mem_nhds
      (P.open_domain.mem_nhds hx)] with y hy
    exact ((P.locus _ hy).mp (mem_range_self y)).symm
  have hr := (L.hasFDerivAt.comp x hd.hasFDerivAt).congr_of_eventuallyEq he
  have hz := hr.unique (hasFDerivAt_const (0 : ℝ) x)
  have hc := mfderiv_comp_apply x (hp.mdifferentiableAt (by simp))
      ((hm x).mdifferentiableAt (by simp)) v
  rw [← hc, mfderiv_eq_fderiv]
  exact congrArg (fun q : Space →L[ℝ] ℝ => q v) hz

theorem patch_departure (P : D.marking.CausalPatch D.orient)
    (hx : D.marking.map x ∈ P.domain) (v : Space) :
    ∃ r : ℝ, 0 < r ∧ HasDerivAt
      (fun s => (P.chart (affine D x v s)).1) r 0 := by
  let γ := affine D x v
  have h0 : γ 0 ∈ P.domain := by simpa only [γ, affine_zero] using hx
  have hp := P.smooth.contMDiffAt (P.chart.open_source.mem_nhds (P.inside h0))
  have hg : ContMDiffAt 𝓘(ℝ,ℝ) I₄ ∞ γ 0 :=
    (maximalGeodesic_spec (Transfer.conn D) (Transfer.reg D)
      (phase D x v)).1.1.contMDiffAt
        ((geodesicTimeDomain_open _ _ _).mem_nhds (valid_zero D x v))
  have h := chart_curve_hasDerivAt hp hg
  have hr := (ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt.comp_hasDerivAt 0 h
  let q := fun z : TangentBundle I₄ D.M => (mfderiv I₄ Iₚ P.chart z.1 z.2).1
  have ht : q (tangentLift (E := Model) γ 0) = q (phase D x v) :=
    congrArg q (maximalGeodesic_initial (Transfer.conn D) (Transfer.reg D) (phase D x v))
  refine ⟨q (tangentLift (E := Model) γ 0), ?_, hr⟩
  rw [ht]
  change 0 < (mfderiv I₄ Iₚ P.chart (D.marking.map x)
    (D.marking.normal x + mfderiv I₃ I₄ D.marking.map x v)).1
  rw [map_add, Prod.fst_add, patch_tangent D P hx v, add_zero]
  exact P.increasing _ hx _ ((D.marking.unit x).trans_lt (by norm_num)) (D.future_normal x)

theorem above_slice (hu : unitLabel a x v) {t : ℝ}
    (ht : t ∈ valid D x v) (hp : 0 < t) :
    affine D x v t ∈ D.orient.chronologicalFuture (range D.marking.map) := by
  have := ChartedSpace.locallyCompactSpace Model D.M
  have hF : affine D x v t ∈ D.orient.causalFuture (range D.marking.map) :=
    ⟨_,mem_range_self _,affine_from D hu ht hp.le⟩
  rw [causalFuture_eq_union_chronologicalFuture D.stronglyCausal D.achronal D.cauchy] at hF
  rcases hF with hS | hS
  · have hall (s : ℝ) (hs : s ∈ Icc (0 : ℝ) t) : affine D x v s ∈ range D.marking.map := by
      rw [← causalFuture_inter_causalPast_eq D.stronglyCausal D.achronal D.cauchy]
      have hd := valid_between D ht hs
      exact ⟨⟨_,mem_range_self _,affine_from D hu hd hs.1⟩, _,hS,affine_order D hu hd ht hs.2⟩
    have hdim : Module.finrank ℝ (ℝ × Space) = Module.finrank ℝ Model := by
      simp [Space, Model, Module.finrank_prod]
    obtain ⟨P,hx,_⟩ := D.marking.exists_causalPatch D.orient hdim
      D.future_normal x isOpen_univ (mem_univ _)
    obtain ⟨r, hr, hd⟩ := patch_departure D P hx v
    have h0 : affine D x v 0 ∈ P.domain := by rwa [affine_zero]
    have hc : ContinuousAt (affine D x v) 0 :=
      ((maximalGeodesic_spec (Transfer.conn D) (Transfer.reg D)
        (phase D x v)).1.1.contMDiffAt
          ((geodesicTimeDomain_open _ _ _).mem_nhds (valid_zero D x v))).continuousAt
    let J := Icc (0 : ℝ) t
    have hz : (0 : ℝ) ∈ J := left_mem_Icc.mpr hp.le
    have he : (fun _ => (0 : ℝ)) =ᶠ[𝓝[J] 0] (fun s => (P.chart (affine D x v s)).1) := by
      filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (hc.preimage_mem_nhds
          (P.open_domain.mem_nhds h0))] with s hs hy
      exact ((P.locus _ hy).mp (hall s hs)).symm
    have hder := (hd.hasDerivWithinAt.congr_of_eventuallyEq he (he.eq_of_nhdsWithin hz))
    have huniq := uniqueDiffOn_Icc hp _ hz
    have hzero : r = 0 := (hder.derivWithin huniq).symm.trans
      ((hasDerivAt_const 0 (0 : ℝ)).hasDerivWithinAt.derivWithin huniq)
    exact (hr.ne' hzero).elim
  · exact hS

end Rays


end Weighted
end TruthMines.Results.WeakCosmicCensorship
