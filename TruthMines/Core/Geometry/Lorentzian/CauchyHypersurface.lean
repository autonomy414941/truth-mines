module

public import TruthMines.Core.Geometry.Lorentzian.CauchyNeighborhood

/-!
# A Cauchy neighborhood of a whole embedded spacelike marking

The sign of chart time is intrinsic as a germ along the marking, even when no
one global time coordinate is available. The glued signs rule out any
second crossing, while a component of a visit to a smaller diamond supplies
one crossing of each inextendible future timelike curve.
-/
@[expose] public section
open Set Filter Bundle
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian
noncomputable section
set_option autoImplicit false
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {S M : Type*} [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]
  {G : LorentzianMetric 𝓘(ℝ,V) M} {m : SpacelikeMarking G X S} {T : TimeOrientation G}
local notation "Iₘ" => 𝓘(ℝ,V)
local notation "Iₚ" => 𝓘(ℝ,ℝ × X)

def SpacelikeMarking.CausalPatch.side (B : m.CausalPatch T) (x : M) : SignType :=
  SignType.sign (B.chart x).1

/-- Two native diamonds through a common marked point give exactly the same
positive and negative side germs there. The time derivative of their genuine
smooth transition is one, not an imposed coorientation compatibility axiom. -/
theorem SpacelikeMarking.CausalPatch.side_germ (A B : m.CausalPatch T)
    (s : S) (ha : m.map s ∈ A.domain) (hb : m.map s ∈ B.domain) :
    A.side =ᶠ[𝓝 (m.map s)] B.side := by
  let x := m.map s
  let q := A.chart x
  let y := q.2
  let w : ℝ × X := (1,0)
  let F := (B.chart : M → ℝ × X) ∘ (A.chart.symm : ℝ × X → M)
  let f := fun z => (F z).1
  have asrc := A.inside ha
  have bsrc := B.inside hb
  have qtar : q ∈ A.chart.target := A.chart.map_source asrc
  have inv : A.chart.symm q = x := A.chart.left_inv asrc
  have qzero : q = (0,y) := Prod.ext ((A.locus x ha).1 ⟨s,rfl⟩) rfl
  have back : Tendsto (A.chart.symm : ℝ × X → M) (𝓝 q) (𝓝 x) :=
    inv ▸ (A.chart.symm.continuousOn.continuousAt (A.chart.open_target.mem_nhds qtar)).tendsto
  have reg : ∀ᶠ z in 𝓝 q, ContDiffAt ℝ ∞ F z := by
    filter_upwards [A.chart.open_target.mem_nhds qtar,back (B.chart.open_source.mem_nhds bsrc)] with z za zb
    exact (((B.smooth.contMDiffAt (B.chart.open_source.mem_nhds zb)).comp z
      (A.inverse.contMDiffAt (A.chart.open_target.mem_nhds za))).contDiffAt)
  have se : A.chart.MDifferentiable Iₘ Iₚ :=
    ⟨A.smooth.mdifferentiableOn (by simp),A.inverse.mdifferentiableOn (by simp)⟩
  have sb : B.chart.MDifferentiable Iₘ Iₚ :=
    ⟨B.smooth.mdifferentiableOn (by simp),B.inverse.mdifferentiableOn (by simp)⟩
  have pushed : mfderiv Iₘ Iₚ B.chart x (m.normal s) = w := by
    rw [← B.normal s hb]
    exact (sb.mfderiv bsrc).right_inv _
  have binv : A.chart.symm q ∈ B.chart.source := by rw [inv]; exact bsrc
  have diffF : fderiv ℝ F q w = w := by
    have chain := mfderiv_comp_apply (g := (B.chart : M → ℝ × X)) (f := (A.chart.symm : ℝ × X → M)) q
      (sb.mdifferentiableAt binv)
      (se.mdifferentiableAt_symm qtar) w
    rw [mfderiv_eq_fderiv] at chain
    let n : V := m.normal s
    have eqn : mfderiv Iₚ Iₘ A.chart.symm q w = n := A.normal s ha
    let dA : (ℝ × X) →L[ℝ] V := mfderiv Iₚ Iₘ A.chart.symm q
    let dB (z : M) : V →L[ℝ] (ℝ × X) := mfderiv Iₘ Iₚ B.chart z
    have c1 : fderiv ℝ F q w = dB (A.chart.symm q) (dA w) := chain
    have c2 : dA w = n := eqn
    rw [c2,inv] at c1
    exact c1.trans pushed
  have dc : fderiv ℝ f q w = 1 := by
    have hF := ((ContinuousLinearMap.fst ℝ ℝ X).hasFDerivAt).comp q
      ((reg.self_of_nhds.differentiableAt (by simp)).hasFDerivAt)
    change fderiv ℝ ((ContinuousLinearMap.fst ℝ ℝ X) ∘ F) q w = 1
    rw [hF.fderiv,ContinuousLinearMap.comp_apply,diffF]
    rfl
  have positive : ∀ᶠ z in 𝓝 q, 0 < fderiv ℝ f z w := by
    have cd : ContinuousAt (fun z => fderiv ℝ f z w) q :=
      ((reg.self_of_nhds.fst).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
    exact cd.tendsto (isOpen_Ioi.mem_nhds (show 0 < fderiv ℝ f q w by rw [dc]; norm_num))
  have slope : ∀ᶠ z in 𝓝 ((0:ℝ),y), ∃ a, HasDerivAt (fun t => f (t,z.2)) a z.1 ∧ 0 < a := by
    rw [← qzero]
    filter_upwards [reg,positive] with z hz hp
    have line : HasDerivAt (fun t : ℝ => (t,z.2)) w z.1 := (hasFDerivAt_prodMk_left z.1 z.2).hasDerivAt
    have outer : HasFDerivAt f (fderiv ℝ f z) z := (hz.fst.differentiableAt (by simp)).hasFDerivAt
    exact ⟨_,outer.comp_hasDerivAt (f := fun t : ℝ => (t,z.2)) z.1 line,hp⟩
  have embed : Tendsto (fun z : X => ((0:ℝ),z)) (𝓝 y) (𝓝 q) := by
    rw [qzero]
    exact (continuous_const.prodMk continuous_id).continuousAt.tendsto
  have both : ∀ᶠ t in 𝓝 y, A.chart.symm (0,t) ∈ A.domain ∩ B.domain :=
    (back.comp embed) ((A.open_domain.inter B.open_domain).mem_nhds ⟨ha,hb⟩)
  have zero : ∀ᶠ t in 𝓝 y, f (0,t) = 0 := by
    filter_upwards [both,embed (A.chart.open_target.mem_nhds qtar)] with t ht htar
    apply (B.locus _ ht.2).1
    apply (A.locus _ ht.1).2
    rw [A.chart.right_inv htar]
  have agree : (fun z => SignType.sign (f z)) =ᶠ[𝓝 q] (fun z => SignType.sign z.1) :=
    qzero.symm ▸ CausalCurve.time_side_germ y f zero slope
  have pull := (A.chart.continuousOn.continuousAt (A.chart.open_source.mem_nhds asrc)).tendsto agree
  filter_upwards [pull,A.chart.open_source.mem_nhds asrc] with z eq hz
  change SignType.sign (A.chart z).1 = SignType.sign (B.chart z).1
  change SignType.sign (B.chart (A.chart.symm (A.chart z))).1 = SignType.sign (A.chart z).1 at eq
  rw [A.chart.left_inv hz] at eq
  exact eq.symm

/-- Along a future timelike curve the ambient side is locally the sign of one
strictly increasing real coordinate. No common global time is used. -/
theorem SpacelikeMarking.CausalPatch.local_time (B : m.CausalPatch T)
    {J : Set ℝ} (oj : IsOpen J) {γ : ℝ → M} (fut : T.IsFutureTimelikeCurveOn J γ)
    {a : ℝ} (ha : a ∈ J) (atB : γ a ∈ B.domain) (label : M → SignType)
    (ag : label =ᶠ[𝓝 (γ a)] B.side) :
    ∃ U : Set ℝ, IsOpen U ∧ a ∈ U ∧ U ⊆ J ∧ ∃ t : ℝ → ℝ, StrictMonoOn t U ∧
      ∀ s ∈ U, label (γ s) = SignType.sign (t s) := by
  have cont := (fut.1.contMDiffAt (oj.mem_nhds ha)).continuousAt.tendsto
  have near : {t : ℝ | t ∈ J ∧ γ t ∈ B.domain ∧ label (γ t) = B.side (γ t)} ∈ 𝓝 a :=
    inter_mem (oj.mem_nhds ha) (inter_mem (cont (B.open_domain.mem_nhds atB)) (cont ag))
  obtain ⟨l,r,point,sub⟩ := mem_nhds_iff_exists_Ioo_subset.1 near
  let t := fun s : ℝ => (B.chart (γ s)).1
  have dt (s : ℝ) (hs : s ∈ Ioo l r) : ∃ v, HasDerivAt t v s ∧ 0 < v := by
    have hj := (sub hs).1
    have bdom := (sub hs).2.1
    have d := chart_curve_hasDerivAt
      (B.smooth.contMDiffAt (B.chart.open_source.mem_nhds (B.inside bdom)))
      (fut.1.contMDiffAt (oj.mem_nhds hj))
    exact ⟨_,(ContinuousLinearMap.fst ℝ ℝ X).hasFDerivAt.comp_hasDerivAt s d,
      B.increasing _ bdom _ (fut.2 s hj).1 (fut.2 s hj).2⟩
  refine ⟨Ioo l r,isOpen_Ioo,point,fun _ h => (sub h).1,t,?_,fun _ h => (sub h).2.2⟩
  apply strictMonoOn_of_deriv_pos (convex_Ioo l r)
  · intro s hs
    obtain ⟨_,d,_⟩ := dt s hs
    exact d.continuousAt.continuousWithinAt
  · intro s hs
    obtain ⟨_,d,p⟩ := dt s (interior_subset hs)
    exact d.deriv.symm ▸ p

/-- A whole embedded spacelike hypersurface with future choice of normal
has, inside every prescribed open neighborhood, one open region in which
the entire hypersurface is Cauchy. Neither compactness, closed ambient image,
global hyperbolicity, global time function nor causal convexity is assumed. -/
theorem SpacelikeMarking.exists_cauchy_neighborhood
    [CompleteSpace X] [FiniteDimensional ℝ X] [CompleteSpace V] [FiniteDimensional ℝ V]
    [T2Space M] [SecondCountableTopology M]
    (m : SpacelikeMarking G X S) (T : TimeOrientation G)
    (dim : Module.finrank ℝ (ℝ × X) = Module.finrank ℝ V)
    (orient : ∀ s : S, G.form (m.map s) (T.field (m.map s)) (m.normal s) < 0)
    {P : Set M} (op : IsOpen P) (allP : range m.map ⊆ P) :
    ∃ W : Set M, IsOpen W ∧ range m.map ⊆ W ∧ W ⊆ P ∧ (ConnectedSpace S → IsConnected W) ∧
      T.IsCauchyOn (range m.map) W := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace V M
  let : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace X S
  have lc := NeighborhoodGluing.locallyClosed_range_of_locallyCompact m.embedded.isEmbedding.toIsInducing
  choose B atB bP using fun s : S => m.exists_causalPatch T dim orient s op (allP ⟨s,rfl⟩)
  obtain ⟨N,label,oN,allN,loc,_⟩ := NeighborhoodGluing.glue_near_locally_closed lc
    (fun i : S => (B i).domain) (fun i => (B i).open_domain)
    (by rintro _ ⟨s,rfl⟩; exact mem_iUnion.2 ⟨s,atB s⟩) (fun i => (B i).side)
    (by rintro _ ⟨s,rfl⟩ i hi j hj; exact (B i).side_germ (B j) s hi hj)
  choose D atD dP using fun s : S => m.exists_causalPatch T dim orient s (oN.inter op)
    ⟨allN ⟨s,rfl⟩,allP ⟨s,rfl⟩⟩
  let W := ⋃ s : S, (D s).domain
  have allW : range m.map ⊆ W := by rintro _ ⟨s,rfl⟩; exact mem_iUnion.2 ⟨s,atD s⟩
  have sub {x : M} (hx : x ∈ W) : x ∈ N ∩ P := by
    obtain ⟨s,hs⟩ := mem_iUnion.1 hx
    exact dP s hs
  have connectedW (cs : ConnectedSpace S) : IsConnected W := by
    let s₀ : S := Classical.choice inferInstance
    have cA : IsPreconnected (range m.map) := isPreconnected_range m.embedded.contMDiff.continuous
    let E (i : S) := range m.map ∪ (D i).domain
    have cv (i : S) : IsPreconnected (E i) :=
      cA.union (m.map i) (mem_range_self i) (atD i) (D i).preconnected
    have pt : (⋂ i : S, E i).Nonempty :=
      ⟨m.map s₀,mem_iInter.2 (fun _ => Or.inl (mem_range_self s₀))⟩
    have eq : (⋃ i : S, E i) = W := by
      ext x
      constructor
      · intro hx
        obtain ⟨i,hi⟩ := mem_iUnion.1 hx
        exact hi.elim (fun h => allW h) (fun h => mem_iUnion.2 ⟨i,h⟩)
      · intro hx
        obtain ⟨i,hi⟩ := mem_iUnion.1 hx
        exact mem_iUnion.2 ⟨i,Or.inr hi⟩
    exact ⟨⟨m.map s₀,allW (mem_range_self _)⟩,eq ▸ isPreconnected_iUnion pt cv⟩
  have zero {x : M} (hx : x ∈ W) : label x = 0 ↔ x ∈ range m.map := by
    obtain ⟨i,hi,eq⟩ := loc x (sub hx).1
    rw [eq.self_of_nhds]
    exact sign_eq_zero_iff.trans ((B i).locus x hi).symm
  refine ⟨W,isOpen_iUnion fun i => (D i).open_domain,allW,fun _ hx => (sub hx).2,connectedW,allW,?_⟩
  intro J nj oj ord γ future into free
  obtain ⟨r,hr,hit⟩ := T.exists_hit_of_cauchy_cover (fun i : S => (D i).domain)
    (fun i => (D i).open_domain) (range m.map) (fun i => (D i).cauchy) nj oj ord future into free
  refine ⟨r,⟨hr,hit⟩,?_⟩
  intro s hs
  apply CausalCurve.unique_zero_of_local_increasing_side ord (label ∘ γ) _ s hs.1 r hr
    ((zero (into hs.1)).2 hs.2) ((zero (into hr)).2 hit)
  intro a ha
  obtain ⟨i,hi,eq⟩ := loc (γ a) (sub (into ha)).1
  exact (B i).local_time oj future ha hi label eq

end
end TruthMines.Core.Geometry.Lorentzian
