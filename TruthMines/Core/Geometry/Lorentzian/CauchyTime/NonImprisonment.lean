module

public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.CompactEndpointGraph

/-! # Native strong causality prevents endpoint-free imprisonment

The proof uses genuine causal chains only between three successively
ordered events. It applies to any ordered parameter family of events,
and hence includes null curves, without assuming differentiability
or pre-existing compactness of a curve space.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {T : TimeOrientation G}

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- If both ends of a native causal concatenation are captured in a
set, then so is its intermediate event. -/
theorem captured_between {V W : Set M}
    (capture : ∀ {a b : M}, a ∈ V → b ∈ V →
      ∀ P : T.CausalChainWithin univ a b, P.image ⊆ W)
    {a b x : M} (ha : a ∈ V) (hb : b ∈ V) (hax : T.Causal a x) (hxb : T.Causal x b) :
    x ∈ W := by
  obtain ⟨P⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
    ((TimeOrientation.causalWithin_univ_iff T).2 hax)
  obtain ⟨Q⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
    ((TimeOrientation.causalWithin_univ_iff T).2 hxb)
  exact capture ha hb (P.append Q) (P.image_prefix_append Q P.finish_mem)

variable {ι : Type*} [LinearOrder ι] [Nonempty ι]
variable {γ : ι → M}

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- In a strongly causal spacetime, a cluster point of a monotonically
causal future tail is its actual future endpoint. -/
theorem stronglyCausal_future_cluster_endpoint (strong : T.StronglyCausal)
    (mono : ∀ {a b : ι}, a ≤ b → T.Causal (γ a) (γ b)) {x : M}
    (cluster : MapClusterPt x atTop γ) : Tendsto γ atTop (𝓝 x) := by
  apply tendsto_def.2
  intro W hW
  obtain ⟨O,sub,oO,hx⟩ := mem_nhds_iff.mp hW
  obtain ⟨V,oV,hxV,_,capture⟩ := strong x O oO hx
  have frequent := frequently_atTop.mp (mapClusterPt_iff_frequently.mp cluster V (oV.mem_nhds hxV))
  obtain ⟨s,hs⟩ := (mapClusterPt_iff_frequently.mp cluster V (oV.mem_nhds hxV)).exists
  filter_upwards [eventually_ge_atTop s] with t st
  obtain ⟨u,tu,hu⟩ := frequent t
  exact sub (captured_between capture hs hu (mono st) (mono tu))

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- The past-tail counterpart: a past cluster point is the genuine past
endpoint, by the same strong-causality neighborhood capture. -/
theorem stronglyCausal_past_cluster_endpoint (strong : T.StronglyCausal)
    (mono : ∀ {a b : ι}, a ≤ b → T.Causal (γ a) (γ b)) {x : M}
    (cluster : MapClusterPt x atBot γ) : Tendsto γ atBot (𝓝 x) := by
  apply tendsto_def.2
  intro W hW
  obtain ⟨O,sub,oO,hx⟩ := mem_nhds_iff.mp hW
  obtain ⟨V,oV,hxV,_,capture⟩ := strong x O oO hx
  have frequent := frequently_atBot.mp (mapClusterPt_iff_frequently.mp cluster V (oV.mem_nhds hxV))
  obtain ⟨s,hs⟩ := (mapClusterPt_iff_frequently.mp cluster V (oV.mem_nhds hxV)).exists
  filter_upwards [eventually_le_atBot s] with t ts
  obtain ⟨u,ut,hu⟩ := frequent t
  exact sub (captured_between capture hu hs (mono ut) (mono ts))


omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- An endpoint-free future causal tail in a strongly causal spacetime
with compact diamonds eventually escapes the causal past of every
fixed event. Otherwise a compact diamond contains arbitrarily late
parameters and supplies a cluster point, hence a genuine endpoint. -/
theorem future_escape (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
    (mono : ∀ {a b : ι}, a ≤ b → T.Causal (γ a) (γ b))
    (free : ∀ x, ¬ Tendsto γ atTop (𝓝 x)) (q : M) :
    ∀ᶠ t in atTop, ¬ T.Causal (γ t) q := by
  by_contra h
  have freq : ∃ᶠ t in atTop, T.Causal (γ t) q := by simpa only [not_eventually,not_not] using h
  let s : ι := Classical.choice inferInstance
  have inside : ∃ᶠ t in atTop, γ t ∈ T.causalDiamond (γ s) q :=
    (freq.and_eventually (eventually_ge_atTop s)).mono fun _ h => ⟨mono h.2,h.1⟩
  obtain ⟨x,_,cluster⟩ := (compact (γ s) q).exists_mapClusterPt_of_frequently inside
  exact free x (stronglyCausal_future_cluster_endpoint strong mono cluster)

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- An endpoint-free past tail eventually escapes the causal future of
every fixed event. -/
theorem past_escape (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
    (mono : ∀ {a b : ι}, a ≤ b → T.Causal (γ a) (γ b))
    (free : ∀ x, ¬ Tendsto γ atBot (𝓝 x)) (p : M) :
    ∀ᶠ t in atBot, ¬ T.Causal p (γ t) := by
  by_contra h
  have freq : ∃ᶠ t in atBot, T.Causal p (γ t) := by simpa only [not_eventually,not_not] using h
  let s : ι := Classical.choice inferInstance
  have inside : ∃ᶠ t in atBot, γ t ∈ T.causalDiamond p (γ s) :=
    (freq.and_eventually (eventually_le_atBot s)).mono fun _ h => ⟨h.1,mono h.2⟩
  obtain ⟨x,_,cluster⟩ := (compact p (γ s)).exists_mapClusterPt_of_frequently inside
  exact free x (stronglyCausal_past_cluster_endpoint strong mono cluster)

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
