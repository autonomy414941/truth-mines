module

public import TruthMines.Core.Geometry.Lorentzian.GlobalMaximization.CompactEdges

/-! # Attaining the global proper-time maximum over actual causal chains

Every chain lies in its compact causal diamond. Exact subdivision and
color compression reduce its bound to a compact weighted path with at
most the finite cover size many true normal chords. The compact
weighted relation has a greatest weight at the required endpoints;
that weight is achieved by actual causal paths, not a proxy curve.
-/

@[expose] public noncomputable section
open Set
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {T : TimeOrientation G}
variable {D : CovariantDerivative 𝓘(ℝ,E) E (TangentSpace 𝓘(ℝ,E) : M → Type _)}
variable (C : ι → NormalCell D T) {K : Set M}

namespace ColoredChain

omit [T2Space M] in
/-- Each actual block has an attainable normal chord no shorter than
that block. Hence an exact finite weighted path of the same block count
dominates the entire actual chain. -/
theorem dominates_weighted_path (met : G.toPseudoRiemannianMetric.Compatible D)
    (tor : D.torsion = 0) {p q : M} (P : ColoredChain C K p q) :
    ∃ w : ℝ, (p,q,w) ∈ WeightedPaths.exact K (⋃ i, (C i).edges K) P.blockCount ∧
      P.length ≤ w := by
  induction P with
  | nil hp =>
    refine ⟨0,?_,?_⟩
    · simp only [blockCount,WeightedPaths.exact]
      exact ⟨p,hp,rfl⟩
    · simp only [length,le_rfl]
  | @snoc a b prev i block first last ih =>
    obtain ⟨w,hw,hwl⟩ := ih
    obtain ⟨t,ht,htl⟩ := (C i).edge_dominates K met tor first last block
    refine ⟨w+t,?_,?_⟩
    · simp only [blockCount,WeightedPaths.exact]
      refine ⟨((p,a,w),(a,b,t)),⟨⟨hw,mem_iUnion.mpr ⟨i,ht⟩⟩,rfl⟩,rfl⟩
    · simp only [length]
      exact add_le_add hwl htl

end ColoredChain

/-- For endpoints in a compact causal diamond, in a strongly causal
spacetime, the global proper-time maximum is attained by an actual
finite causal chain. -/
theorem global_chain_maximum (strong : T.StronglyCausal)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (met : G.toPseudoRiemannianMetric.Compatible D) (tor : D.torsion = 0)
    {p q : M} (causal : T.Causal p q) (compact : IsCompact (T.causalDiamond p q)) :
    ∃ P : T.CausalChainWithin univ p q, P.IsPiecewiseAffine D ∧ ∀ Q : T.CausalChainWithin univ p q,
      Q.length ≤ P.length := by
  classical
  let K := T.causalDiamond p q
  obtain ⟨S,C,cover⟩ := NormalCell.finite_cover strong hreg compact
  let A := ⋃ i : S, (C i).edges K
  have cA : IsCompact A := isCompact_iUnion (fun i => (C i).edges_compact K compact)
  let V := WeightedPaths.bounded K A (Fintype.card S)
  have cV : IsCompact V := WeightedPaths.bounded_compact compact cA _
  let W := V ∩ {z : M × M × ℝ | z.1 = p ∧ z.2.1 = q}
  have cW : IsCompact W := cV.inter_right
    ((isClosed_eq continuous_fst continuous_const).inter
      (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const))
  let L := (fun z : M × M × ℝ => z.2.2) '' W
  have cL : IsCompact L := cW.image (continuous_snd.comp continuous_snd)
  have major (P : T.CausalChainWithin univ p q) :
      ∃ w ∈ L, P.length ≤ w := by
    obtain ⟨Q,eq⟩ := ColoredChain.of_ambient_chain C cover P P.image_subset_causalDiamond
    obtain ⟨R,dis,er⟩ := Q.compress
    obtain ⟨w,hw,le⟩ := R.dominates_weighted_path C met tor
    have b := R.blockCount_le dis
    have hV : (p,q,w) ∈ V :=
      mem_iUnion.mpr ⟨⟨R.blockCount,Nat.lt_succ_of_le b⟩,hw⟩
    refine ⟨w,⟨(p,q,w),⟨hV,rfl,rfl⟩,rfl⟩,?_⟩
    simpa only [er,eq] using le
  obtain ⟨P⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
    ((TimeOrientation.causalWithin_univ_iff T).2 causal)
  obtain ⟨w,hw,_⟩ := major P
  obtain ⟨m,hm,top⟩ := cL.exists_isGreatest ⟨w,hw⟩
  obtain ⟨z,⟨hz,hpq⟩,zm⟩ := hm
  obtain ⟨k,hk⟩ := mem_iUnion.mp hz
  have realizable : ∀ e ∈ A, ∃ P : T.CausalChainWithin univ e.1 e.2.1,
      P.IsPiecewiseAffine D ∧ P.length = e.2.2 := by
    intro e he
    obtain ⟨i,hi⟩ := mem_iUnion.mp he
    exact (C i).edge_realization K met tor hi
  rcases z with ⟨a,b,v⟩
  change a = p ∧ b = q at hpq
  obtain ⟨rfl,rfl⟩ := hpq
  obtain ⟨Q,gQ,hQ⟩ := WeightedPaths.realize_exact realizable k.1 hk
  have eq : Q.length = m := hQ.trans zm
  refine ⟨Q,gQ,?_⟩
  intro P'
  obtain ⟨w,hw,le⟩ := major P'
  rw [eq]
  exact le.trans (top hw)

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
