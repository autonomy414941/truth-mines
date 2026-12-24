module

public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.AvezSeifert
public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.ChronologicalOpen

/-! # Compact comparison for varying endpoints

All actual curves between endpoints in two small chronological
neighborhoods are confined to a single compact causal diamond. The
finite normal-cell graph of that diamond controls these curves
simultaneously, with genuine realizers for every record.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff ENNReal
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {T : TimeOrientation G}

/-- Around any pair of endpoints, a single compact weighted graph
dominates all actual causal chains with neighboring endpoints.
Every record of the graph is an actual chain, everywhere on its domain. -/
theorem local_compact_weight_graph (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q)) (z : M × M) :
    ∃ U : Set (M × M), IsOpen U ∧ z ∈ U ∧
      ∃ V : Set (M × M × ℝ), IsCompact V ∧
        (∀ e ∈ V, ∃ P : T.CausalChainWithin univ e.1 e.2.1, P.length = e.2.2) ∧
        ∀ {x y : M}, (x,y) ∈ U → ∀ P : T.CausalChainWithin univ x y,
          ∃ w : ℝ, (x,y,w) ∈ V ∧ P.length ≤ w := by
  obtain ⟨p,_,hp⟩ := mem_closure_iff_nhds.1 (T.self_mem_closure_chronological z.1).2 univ
    Filter.univ_mem
  obtain ⟨q,_,hq⟩ := mem_closure_iff_nhds.1 (T.self_mem_closure_chronological z.2).1 univ
    Filter.univ_mem
  let U : Set (M × M) := {w | T.Chronological p w.1 ∧ T.Chronological w.2 q}
  have oU : IsOpen U := (T.isOpen_chronological.preimage (continuous_const.prodMk continuous_fst)).inter
    (T.isOpen_chronological.preimage (continuous_snd.prodMk continuous_const))
  obtain ⟨D,met,tor⟩ := AtlasConnection.existsCompatibleTorsionFree G.toPseudoRiemannianMetric
  have hreg := G.toPseudoRiemannianMetric.compatible_torsionFree_smooth D met tor
  obtain ⟨V,cV,realize,major⟩ := exists_compact_weight_graph strong hreg met tor (compact p q)
  refine ⟨U,oU,⟨hp,hq⟩,V,cV,?_,?_⟩
  · intro e he
    obtain ⟨P,_,len⟩ := realize e he
    exact ⟨P,len⟩
  · intro x y hxy P
    apply major P
    intro a ha
    have h := P.image_subset_causalDiamond ha
    exact ⟨hxy.1.causal.trans h.1,h.2.trans hxy.2.causal⟩

/-- The ambient causal relation of a traditional globally hyperbolic
spacetime is closed in the actual product manifold. The local compact
graph projects to the precise causal relation in each endpoint
neighborhood, including the reflexive case. -/
theorem globallyHyperbolic_isClosed_causal (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q)) :
    IsClosed {z : M × M | T.Causal z.1 z.2} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.2
  intro z hz
  obtain ⟨U,oU,hU,V,cV,realize,major⟩ := local_compact_weight_graph strong compact z
  let R := (fun e : M × M × ℝ => (e.1,e.2.1)) '' V
  have cR : IsClosed R := (cV.image (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).isClosed
  have notR : z ∉ R := by
    rintro ⟨e,he,eq⟩
    obtain ⟨P,_⟩ := realize e he
    apply hz
    rw [←eq]
    exact P.ambient_causal
  have nei := (oU.inter cR.isOpen_compl).mem_nhds ⟨hU,notR⟩
  apply Filter.mem_of_superset nei
  rintro ⟨x,y⟩ ⟨inU,outR⟩ hc
  obtain ⟨P⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
    ((TimeOrientation.causalWithin_univ_iff T).2 hc)
  obtain ⟨w,hw,_⟩ := major inU P
  exact outR ⟨(x,y,w),hw,rfl⟩

omit [CompleteSpace E] [FiniteDimensional ℝ E] in
/-- Strong causality excludes every actual causal loop through two
distinct points. -/
theorem stronglyCausal_antisymm (strong : T.StronglyCausal) {p q : M}
    (hpq : T.Causal p q) (hqp : T.Causal q p) : p = q := by
  by_contra neq
  obtain ⟨P⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
    ((TimeOrientation.causalWithin_univ_iff T).2 hpq)
  obtain ⟨Q⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
    ((TimeOrientation.causalWithin_univ_iff T).2 hqp)
  have member {r : M} (S : T.CausalChainWithin univ q r) : q ∈ (P.append S).image := by
    induction S with
    | nil _ => simpa only [TimeOrientation.CausalChainWithin.append] using P.finish_mem
    | snoc S c hc hi ih =>
      simp only [TimeOrientation.CausalChainWithin.append,TimeOrientation.CausalChainWithin.image]
      exact Or.inl ih
  obtain ⟨V,_,hp,_,capture⟩ :=
    strong p ({q}ᶜ : Set M) isClosed_singleton.isOpen_compl (by simpa using neq)
  have h := capture hp hp (P.append Q) (member Q)
  exact h (mem_singleton q)

/-- Upper semicontinuity of the extended time separation at each pair,
proved by compact projection of a closed upper level of the weights.
No limiting curve regularity or assumed uniform length bound is used. -/
theorem globallyHyperbolic_timeSeparation_eventually_lt (strong : T.StronglyCausal)
    (compact : ∀ p q : M, IsCompact (T.causalDiamond p q)) (z : M × M)
    {b : ℝ≥0∞} (hb : timeSeparation T z.1 z.2 < b) :
    ∀ᶠ w in 𝓝 z, timeSeparation T w.1 w.2 < b := by
  obtain ⟨a,ha,ab⟩ := exists_between hb
  obtain ⟨U,oU,hU,V,cV,realize,major⟩ := local_compact_weight_graph strong compact z
  let H := V ∩ {e : M × M × ℝ | a ≤ ENNReal.ofReal e.2.2}
  have cH : IsCompact H := cV.inter_right
    (isClosed_le continuous_const (ENNReal.continuous_ofReal.comp (continuous_snd.comp continuous_snd)))
  let R := (fun e : M × M × ℝ => (e.1,e.2.1)) '' H
  have cR : IsClosed R := (cH.image (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).isClosed
  have notR : z ∉ R := by
    rintro ⟨e,⟨he,level⟩,eq⟩
    obtain ⟨P,len⟩ := realize e he
    have le := length_le_timeSeparation P
    rw [len] at le
    change a ≤ ENNReal.ofReal e.2.2 at level
    have h := level.trans le
    have hz : a ≤ timeSeparation T z.1 z.2 := by
      rw [←eq]
      exact h
    exact (not_le_of_gt ha) hz
  filter_upwards [(oU.inter cR.isOpen_compl).mem_nhds ⟨hU,notR⟩] with w hw
  rcases w with ⟨x,y⟩
  have bound : timeSeparation T x y ≤ a := by
    unfold timeSeparation
    apply sSup_le
    rintro l ⟨P,rfl⟩
    obtain ⟨t,ht,le⟩ := major hw.1 P
    have small : ENNReal.ofReal t < a := by
      apply lt_of_not_ge
      intro large
      exact hw.2 ⟨(x,y,t),⟨ht,large⟩,rfl⟩
    exact (ENNReal.ofReal_le_ofReal le).trans small.le
  exact bound.trans_lt ab

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
