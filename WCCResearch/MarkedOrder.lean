module
public import WCCResearch.RayDeparture

/-!
# Acausality of the marking and the initial gap

A causal comparison between two points of the marked Cauchy surface
forces equality. Compactness then excludes instantaneous contact with
the closure of the causal future of a disjoint inner cut.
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
local notation "Σ₀" => range D.marking.map

theorem marked_time {p : D.M} (hx : p ∈ Σ₀)
    (w : TangentSpace I₄ p) (hf : D.metric.FutureCausalAt (D.orient.field p) w)
    (hn : w ≠ 0) :
    ∃ e : OpenPartialHomeomorph D.M (ℝ × Space),
      ContMDiffAt I₄ Iₚ ∞ (e : D.M → ℝ × Space) p ∧
      (∀ᶠ q in 𝓝 p, q ∈ Σ₀ → (e q).1 = 0) ∧
      0 < (mfderiv I₄ Iₚ e p w).1 := by
  obtain ⟨x,rfl⟩ := hx
  let u := chartAt Space x
  have hu : u ∈ IsManifold.maximalAtlas I₃ ∞ Space :=
    IsManifold.chart_mem_maximalAtlas _
  have hm : x ∈ u.source := mem_chart_source Space x
  have hdim : Module.finrank ℝ (ℝ × Space) = Module.finrank ℝ Model := by
    simp [Space, Model, Module.finrank_prod]
  obtain ⟨e,K,hx,h⟩ := D.marking.exists_normalCoordinatesOn hdim u hu hm
  obtain ⟨O,ho,hp,hi,hl,hs⟩ := h.marked_patch hm hx
  have he := hi hp
  refine ⟨e, h.smooth.contMDiffAt (e.open_source.mem_nhds he), ?_, ?_⟩
  · exact eventually_of_mem (ho.mem_nhds hp) (fun q hq => (hl q hq).mp)
  let p := D.marking.map x
  let z : ℝ × Space := mfderiv I₄ Iₚ e p w
  have de : e.MDifferentiable I₄ Iₚ :=
    ⟨h.smooth.mdifferentiableOn (by simp),h.inverse.mdifferentiableOn (by simp)⟩
  have hz : z ≠ 0 := fun eq => hn
    ((de.mfderiv_injective he) (eq.trans (map_zero _).symm))
  have hv : D.metric.FutureCausalAt (D.orient.field (e.symm (e p)))
      (mfderiv Iₚ I₄ e.symm (e p) z) := by
    have hcancel : mfderiv Iₚ I₄ e.symm (e p) z = w := (de.mfderiv he).left_inv w
    rw [hcancel]
    exact (congrArg (fun q : D.M => D.metric.FutureCausalAt (D.orient.field q) (w : Model))
      (e.left_inv he)).mpr hf
  have heq : e p = (0,(e p).2) := Prod.ext ((hl _ hp).mp (mem_range_self _)) rfl
  rw [heq] at hv
  exact h.future_time D.orient D.future_normal (hs x hp).1 z hz hv

theorem between_marked {p q r : D.M} (hp : p ∈ Σ₀) (hq : q ∈ Σ₀)
    (ha : D.orient.Causal p r) (hb : D.orient.Causal r q) : r ∈ Σ₀ := by
  have := ChartedSpace.locallyCompactSpace Model D.M
  rw [← causalFuture_inter_causalPast_eq D.stronglyCausal D.achronal D.cauchy]
  exact ⟨⟨p,hp,ha⟩,q,hq,hb⟩

theorem no_marked_piece {p q : D.M} (hp : p ∈ Σ₀) (hq : q ∈ Σ₀) :
    ¬D.orient.CausalPiece p q := by
  rintro ⟨c,hc⟩
  let J := Ioo c.start c.finish
  have hi (s : ℝ) (hs : s ∈ J) : c.curve s ∈ Σ₀ := by
    apply between_marked D hp hq
    · apply (congrArg (fun z => D.orient.Causal z (c.curve s)) c.start_eq).mp
      exact Relation.ReflTransGen.single
        ⟨c.restrict le_rfl hs.2.le hs.1,fun t ht => hc t ⟨ht.1, ht.2.trans hs.2.le⟩⟩
    · apply (congrArg (D.orient.Causal (c.curve s)) c.finish_eq).mp
      exact Relation.ReflTransGen.single
        ⟨c.restrict hs.1.le le_rfl hs.2, fun t ht => hc t ⟨hs.1.le.trans ht.1,ht.2⟩⟩
  obtain ⟨s,hs⟩ := nonempty_Ioo.mpr c.ordered
  have hin := Ioo_subset_Icc_self hs
  obtain ⟨e,he,hz,ha⟩ := marked_time D (hi s hs) _ (hc s hin).1 (hc s hin).2
  have hg := c.smooth s hin
  have hd := (ContinuousLinearMap.fst ℝ ℝ Space).hasFDerivAt.comp_hasDerivAt s
      (chart_curve_hasDerivAt he hg)
  have eq : (fun _ => (0 : ℝ)) =ᶠ[𝓝 s] (fun t => (e (c.curve t)).1) := by
    filter_upwards [hg.continuousAt.eventually hz, isOpen_Ioo.mem_nhds hs] with t ht hj
    exact (ht (hi t hj)).symm
  have h0 := (hd.congr_of_eventuallyEq eq).unique (hasDerivAt_const s 0)
  exact ha.ne' h0

theorem marked_acausal {p q : D.M} (hp : p ∈ Σ₀) (hq : q ∈ Σ₀)
    (hc : D.orient.Causal p q) : p = q := by
  cases hc with
  | refl => rfl
  | tail h k =>
    have hb := between_marked D hp hq h (Relation.ReflTransGen.single k)
    exact (no_marked_piece D hb hq k).elim

end Rays


end Weighted
end TruthMines.Results.WeakCosmicCensorship
