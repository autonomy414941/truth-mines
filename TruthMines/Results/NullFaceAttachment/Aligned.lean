module

public import TruthMines.Results.NullFaceAttachment.NativeOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Normalization at a single smooth timelike exit -/

@[expose] public noncomputable section

open Set Metric Filter MeasureTheory Function
open scoped ContDiff Topology
open TruthMines.Results.WeakNullPatchEnergy

namespace TruthMines.Results.NullFaceAttachment

open scoped Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.AsymptoticallyKasnerInextendibility
open TruthMines.Results.BlackHoleCauchyHorizonInextendibility

local notation "I₄" => 𝓘(ℝ, Vec4)
local notation "Iₑ" => 𝓘(ℝ, Event)

namespace Atlas

open Chart
attribute [local instance] Chart.formSpace Chart.formGroup

variable {M N : Type} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace Vec4 N] [IsManifold I₄ ∞ N] [ConnectedSpace N]
  {G : LorentzianMetric I₄ M} {G' : ContinuousLorentzianMetric4 N} {ι : M → N}
  {g : Optical} {Φ : OpenPartialHomeomorph Event M} {γ : ℝ → N}

lemma aligned (H : IsProperC0Extension4 G G' ι) (h : OpticalPatch g G Φ)
    (hγ : Reaches Φ G' ι γ) :
    ∃ (c : OpenPartialHomeomorph N Vec4) (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ N)
      (k : Event ≃L[ℝ] Vec4) (C : ℝ),
      MapsTo k (closedBall (0:Event) 1) c.target ∧ γ 1 ∈ c.source ∧ c (γ 1) = 0 ∧
      1 ≤ C ∧ Target (components k (cMetricInChart4 G' c)) C ∧
      Overlap g (change Φ (pullbackChart4 H c hc (Φ 0)) k) (components k (cMetricInChart4 G' c)) := by
  obtain ⟨c,hc,ε,_,σ,hε,_,_,hz,hz',_,hm,_,hs,h0,_,hσ,hline⟩ :=
    exists_alignedNearlyMinkowskiChart4 G' hγ.smooth hγ.timelike isClosed_empty
      (notMem_empty _) zero_lt_one
  have hz0 : (0:Vec4) ∈ c.target := hz' ▸ c.map_source hz
  obtain ⟨r,hr,hk,C,hC,ht⟩ := shrink (b := cMetricInChart4 G' c) c.open_target hz0
    (fun z h i j => (C0ExtensionChart.chartComponents_continuousOn G' c hc basisVec4 i j).continuousAt
      (c.open_target.mem_nhds h)) hm (fun _ _ _ => G'.symmetric _ _ _)
  refine ⟨c,hc,scaled r hr,C,hk,hz,hz',hC,ht,?_⟩
  have hscale : Tendsto (fun t : ℝ => r*t) (𝓝[<] 0) (𝓝 0) := by
    have hh : Tendsto (fun t : ℝ => r*t) (𝓝 0) (𝓝 (r*0)) :=
      (continuous_const.mul continuous_id).tendsto 0
    rw [mul_zero] at hh
    exact hh.mono_left nhdsWithin_le_nhds
  have hi : ∀ᶠ t in 𝓝[<] (0:ℝ), r*t ∈ Ico (-ε) 0 := by
    filter_upwards [hscale.eventually (lt_mem_nhds (neg_lt_zero.mpr hε)),
      eventually_mem_nhdsWithin] with t h₁ h₂
    exact ⟨le_of_lt h₁,mul_neg_of_pos_of_neg hr h₂⟩
  have hcont := hs.continuousOn.continuousAt
    (isOpen_Ioo.mem_nhds (show (0:ℝ) ∈ Ioo (-2*ε) (2*ε) by constructor <;> linarith))
  have hτ : Tendsto (fun t : ℝ => σ (r*t)) (𝓝[<] 0) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hi.mono fun _ h => (hσ _ h).2⟩
    rw [← h0]
    exact hcont.tendsto.comp hscale
  apply overlap H hc hk h hγ hτ
  filter_upwards [hi] with t ht
  rw [scaled_axis]
  exact hline _ ⟨ht.1,ht.2.le⟩

end Atlas

end TruthMines.Results.NullFaceAttachment
