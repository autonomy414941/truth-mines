module

public import TruthMines.Results.NullFaceAttachment.Graph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # One smooth timelike approach supplies all the overlap hypotheses -/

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
  (H : IsProperC0Extension4 G G' ι) {c : OpenPartialHomeomorph N Vec4}
  (hc : c ∈ IsManifold.maximalAtlas I₄ ∞ N) {k : Event ≃L[ℝ] Vec4}
  (hk : MapsTo k (closedBall (0:Event) 1) c.target)

local notation "e₀" => pullbackChart4 H c hc (Φ 0)
local notation "Y₀" => change Φ e₀ k

lemma isometry (h : OpticalPatch g G Φ) {p : Event} (hp : p ∈ (Y₀).source) (V W : Event) :
    g.metric p V W =
    components k (cMetricInChart4 G' c) (Y₀ p) (J Y₀ p V) (J Y₀ p W) := by
  have he := pullbackChart4_mem_maximalAtlas H c hc (Φ 0)
  have hf := (src.mp hp).2.1
  have ht := (dest.mp ((Y₀).map_source hp)).2.1
  rw [h.metric _ (h.domain ▸ (src.mp hp).1),components,matrix_eval,pull_eq H hc (Φ 0) ht,
    coord,change_J h he hp,change_J h he hp]
  exact frame_sum he hf _ _

include hk in
lemma overlap (h : OpticalPatch g G Φ) (hγ : Reaches Φ G' ι γ)
    {τ : ℝ → ℝ} (hτ : Tendsto τ (𝓝[<] 0) (𝓝[<] 1))
    (he : ∀ᶠ t in 𝓝[<] 0, γ (τ t) ∈ c.source ∧ c (γ (τ t)) = k (axis t)) :
    Overlap g Y₀ (components k (cMetricInChart4 G' c)) := by
  have ha := pullbackChart4_mem_maximalAtlas H c hc (Φ 0)
  refine ⟨fun p hp => h.domain ▸ (src.mp hp).1,fun _ hy => (dest.mp hy).1,
    fun _ hp _ hy => closed_graph H hc hk h hp hy,fun _ => smooth h ha,fun _ => inverse h ha,
    fun _ hy => tensor_smooth k (chart_smooth H hc (Φ 0) (dest.mp hy).2.1),
    fun _ hp => isometry H hc h hp,?_⟩
  obtain ⟨q,hq,hγq⟩ := hγ.tail
  have hs : ∀ᶠ t in 𝓝[<] (0:ℝ), q (τ t) ∈ (Y₀).source ∧ Y₀ (q (τ t)) = axis t := by
    filter_upwards [hτ.eventually hγq,he,mem_nhdsWithin_of_mem_nhds
      (isOpen_ball.mem_nhds (mem_ball_self (show (0:ℝ) < 1 from zero_lt_one)) :
        ball (0:ℝ) 1 ∈ 𝓝 0)] with t ht hi hb
    have eq : Y₀ (q (τ t)) = axis t := by
      apply k.injective
      rw [coord]
      change c (ι (Φ (q (τ t)))) = _
      rw [ht.2,hi.2]
    refine ⟨src.mpr ⟨ht.1,?_,show Y₀ (q (τ t)) ∈ ball 0 1 from ?_⟩,eq⟩
    · change ι (Φ (q (τ t))) ∈ c.source
      exact ht.2.symm ▸ hi.1
    · rw [eq,mem_ball_zero_iff,axis_norm]
      exact Real.norm_eq_abs t ▸ mem_ball_zero_iff.mp hb
  constructor
  · filter_upwards [hs] with t ht using ht.2 ▸ (Y₀).map_source ht.1
  · apply (hq.comp hτ).congr'
    filter_upwards [hs] with t ht
    rw [← ht.2,(Y₀).left_inv ht.1]
    rfl

end Atlas

end TruthMines.Results.NullFaceAttachment
