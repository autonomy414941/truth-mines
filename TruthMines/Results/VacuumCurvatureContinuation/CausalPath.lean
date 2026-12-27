module

public import TruthMines.Results.VacuumCurvatureContinuation.Clocks

/-! # Pulling a global causal path back to every sufficiently late subcone -/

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
namespace Fermi

variable {X : Type*} [TopologicalSpace X] {dev : VacuumDevelopment4 X}
  {Φ : V → X} {R A Λ : ℝ} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ)

include W

theorem curve_velocity {a b : ℝ} {γ : ℝ → X}
    (h : IsFutureCausalSegmentAtlas4 dev.atlas dev.gChart dev.timeVec a b γ)
    (hs : MapsTo γ (Icc a b) W.chart.source)
    (hz : MapsTo (W.chart ∘ γ) (Icc a b) (cone R)) :
    Motion (dev.pullbackMetric Φ) a b (W.chart ∘ γ) := by
  let z := W.chart ∘ γ
  obtain ⟨⟨K,hl⟩,hv⟩ := compatible_chart_props_of_isFutureCausalSegment
    dev W.compatible_chart h le_rfl h.le_ab le_rfl hs
  refine ⟨⟨K,hl⟩,?_⟩
  filter_upwards [hv,(lipschitzOnWith_spacetimePt4_ftc h.le_ab hl).1] with t ht hd hx
  have hp := hz (Ioo_subset_Icc_self hx)
  have he : Φ =ᶠ[𝓝 (z t)] W.chart.symm :=
    (W.chart.open_target.eventually_mem (W.cone_subset_target hp)).mono W.eq_symm_on_target
  have hi : (fun i => deriv (fun s => W.chart (γ s) i) t) = flat (deriv z t) := by
    funext i
    exact ((EuclideanSpace.proj i).hasFDerivAt.comp_hasDerivAt t (hd hx).1.hasDerivAt).deriv
  obtain ⟨hg,hu⟩ := pullbackMetric_and_timePairing_congr_nhds dev he
  obtain ⟨hc,hf⟩ := ht hx
  have hm : dotProduct (flat (deriv z t))
      ((dev.pullbackMetric Φ (z t)).mulVec (flat (deriv z t))) ≤ 0 := by
    rw [hg,← hi]
    exact hc
  refine ⟨(hd hx).1,future_time W hp hm ?_,hm⟩
  change dev.pullbackTimePairing Φ (z t) (flat (deriv z t)) < 0
  rw [hu,← hi]
  exact hf

theorem old_motion [T2Space X] (hr : 0 < R) (hl : 0 < Λ)
    (hc : clearance (dev.pullbackMetric Φ) R Λ) (ha : A ≤ R)
    {p q : V} (hp : p ∈ deeper A 0) (hq : q ∈ deeper A 0)
    (h : HasFutureCausalCurve4 dev (Φ p) (Φ q)) :
    ∃ a b z, a < b ∧ Motion (dev.pullbackMetric Φ) a b z ∧
      z a = p ∧ z b = q ∧ MapsTo z (Icc a b) (deeper A 0) := by
  obtain ⟨a,b,γ,hab,hγ,he,hf⟩ := h
  have hm : deeper A 0 ⊆ deeper R 0 :=
    fun _ hx => ⟨(neg_le_neg ha).trans_lt hx.1,hx.2⟩
  have ha' := fullOpenCone_causally_convex_in_M dev hr (outflow W hl hc) hγ
    ⟨p,hm hp,he.symm⟩ ⟨q,hm hq,hf.symm⟩
  have haux {x : V} (hx : x ∈ deeper R 0) :
      Φ x ∈ W.chart.source ∧ W.chart (Φ x) = x := by
    have ht := W.cone_subset_target (late_cone R hx)
    rw [W.eq_symm_on_target _ ht]
    exact ⟨W.chart.map_target ht,W.chart.right_inv ht⟩
  let z := W.chart ∘ γ
  have hs : MapsTo γ (Icc a b) W.chart.source ∧ MapsTo z (Icc a b) (deeper R 0) := by
    constructor
    · intro s hs
      obtain ⟨x,hx,hγx⟩ := ha' s hs
      rw [← hγx]
      exact (haux hx).1
    intro s hs
    obtain ⟨x,hx,hγx⟩ := ha' s hs
    rwa [show z s = x by rw [show z s = W.chart (γ s) from rfl,← hγx,(haux hx).2]]
  have hz := curve_velocity W hγ hs.1 (hs.2.mono_right (late_cone R))
  have h₀ : z a = p := (congrArg W.chart he).trans (haux (hm hp)).2
  have h₁ : z b = q := (congrArg W.chart hf).trans (haux (hm hq)).2
  refine ⟨a,b,z,hab,hz,h₀,h₁,?_⟩
  intro t ht
  have ht' := hz.time t ht
  rw [show W.chart ∘ γ = z from rfl,h₀] at ht'
  exact ⟨hp.1.trans_le ht',(hs.2 ht).2⟩

end Fermi

end TruthMines.Results.VacuumCurvatureContinuation
