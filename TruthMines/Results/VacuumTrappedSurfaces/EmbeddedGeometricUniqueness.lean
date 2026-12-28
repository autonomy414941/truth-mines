module

public import TruthMines.Results.VacuumTrappedSurfaces.EmbeddedInitialForms
public import TruthMines.Results.VacuumTrappedSurfaces.IsometryGermRigidity
/-!
# Marked local geometric uniqueness for smooth vacuum Einstein developments

The local comparison is between true smooth Lorentzian manifolds, around an
arbitrary point of the common spacelike initial hypersurface. It preserves
the marking and the chosen timelike normal and is itself unique as a germ.
This is the pointwise geometric uniqueness part of the classical Einstein
Cauchy theory, not a globally hyperbolic neighborhood of the whole initial
surface or the maximal development theorem.
-/
@[expose] public section
open Set Filter Finset Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.VacuumTrappedSurfaces.WaveCoordinates
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
namespace TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment
noncomputable section
set_option autoImplicit false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {S M N:Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  [TopologicalSpace N] [ChartedSpace Vec4 N] [IsManifold I₄ ∞ N] {G:LorentzianMetric I₄ M} {H:LorentzianMetric I₄ N}

/-- A germ of the comparison map fixes both the marking and its chosen
unit timelike normal. Normal equality is in the actual tangent bundle. -/
def PreservesMarkingAt (m:SpacelikeMarking G S) (n:SpacelikeMarking H S)
    (F:M→N) (p:S):Prop :=
  (F∘m.map)=ᶠ[𝓝 p] n.map ∧
  ∀ᶠ q in 𝓝 p,tangentMap I₄ I₄ F ⟨m.map q,m.normal q⟩=TotalSpace.mk' Vec4 (n.map q) (n.normal q)

/-- The marking determines the whole first jet, rather than just the
tangential derivative: the prescribed timelike normal supplies the remaining
direction. -/
theorem first_jet_of_marking (m:SpacelikeMarking G S) (n:SpacelikeMarking H S) (p:S)
    (F K:OpenPartialHomeomorph M N) (sf:G.IsLocalIsometry H F) (sk:G.IsLocalIsometry H K)
    (pf:m.map p∈F.source) (pk:m.map p∈K.source)
    (f:PreservesMarkingAt m n F p) (k:PreservesMarkingAt m n K p) :
    F (m.map p)=K (m.map p) ∧ ∀v:TangentSpace I₄ (m.map p),
      tangentMap I₄ I₄ (F:M→N) ⟨m.map p,v⟩=tangentMap I₄ I₄ (K:M→N) ⟨m.map p,v⟩ :=by
  have eq:(F:M→N)∘m.map=ᶠ[𝓝 p] (K:M→N)∘m.map:=f.1.trans k.1.symm
  let x:=m.map p
  have val:F x=K x:=eq.self_of_nhds
  let u:=chartAt Vec3 p
  have hu:u∈IsManifold.maximalAtlas I₃ ∞ S:=IsManifold.chart_mem_maximalAtlas p
  have pu:p∈u.source:=mem_chart_source Vec3 p
  obtain ⟨a,D,pD,ad⟩:=m.exists_adapted_chart u hu pu
  have coord:=ad.ident (u p) pD
  rw [u.left_inv pu] at coord
  let b:=chartAt Vec4 (F x)
  have hb:b∈IsManifold.maximalAtlas I₄ ∞ N:=IsManifold.chart_mem_maximalAtlas (F x)
  have fb:F x∈b.source:=mem_chart_source Vec4 (F x)
  let P: TangentSpace I₄ x→L[ℝ]Vec4:=(mvfderiv I₄ b (F x)).comp (mfderiv I₄ I₄ F x)
  let Q: TangentSpace I₄ x→L[ℝ]Vec4:=(mvfderiv I₄ b (K x)).comp (mfderiv I₄ I₄ K x)
  let C:=fun X:TangentBundle I₄ N=>mvfderiv I₄ b X.1 X.2
  have normal:P (m.normal p)=Q (m.normal p):=
    congrArg C (f.2.self_of_nhds.trans k.2.self_of_nhds.symm)
  have tangent(v:TangentSpace I₃ p):P (mfderiv I₃ I₄ m.map p v)=Q (mfderiv I₃ I₄ m.map p v):=by
    have same:=LorentzianMetric.tangentMap_congr_germ (I:=I₃) (J:=I₄) eq v
    have dm:=m.embedded.contMDiff.contMDiffAt (x:=p)
    rw [tangentMap_comp_at ⟨p,v⟩ ((sf.1.contMDiffAt (F.open_source.mem_nhds pf)).mdifferentiableAt (by simp))
      (dm.mdifferentiableAt (by simp)),
      tangentMap_comp_at ⟨p,v⟩ ((sk.1.contMDiffAt (K.open_source.mem_nhds pk)).mdifferentiableAt (by simp))
        (dm.mdifferentiableAt (by simp))] at same
    exact congrArg C same
  have axis(i:Fin 4):P (AtlasChart.field a (basisVec4 i) x)=Q (AtlasChart.field a (basisVec4 i) x):=by
    refine Fin.cases ?_ (fun j=>?_) i
    · have nn:AtlasChart.field a (basisVec4 0) x=m.normal p:=by
        apply (AtlasConnection.mvfderiv_chart_isInvertible a ad.atlas coord.2.1).injective
        exact (AtlasChart.push_field a ad.atlas _ coord.2.1).trans coord.2.2.2.symm
      rw [nn];exact normal
    · rw [←ad.push_spatial hu pu pD j]
      exact tangent _
  refine ⟨val,?_⟩
  intro v
  apply IsometryGerm.eq_of_push_in_chart b hb val fb
  change P v=Q v
  have full:=ManifoldCurvatureDerivative.chartFrameExpansion a ad.atlas coord.2.1 v
  conv_lhs=>rw [full]
  conv_rhs=>rw [full]
  simp only [map_sum,map_smul]
  exact Finset.sum_congr rfl fun i _=>congrArg (fun w:Vec4=>(mvfderiv I₄ a x v) i • w) (axis i)

/-- Pointwise geometric uniqueness for the smooth vacuum Einstein Cauchy
problem on a true abstract marked three-manifold. The given metric data are
the actual induced first and second fundamental forms. Neither an ambient slice
chart, a chosen wave gauge, equality of coordinate velocities, nor an isometry
candidate is part of the hypotheses. The normal-preserving local isometry is
itself unique as a germ. This is a pointwise theorem, not a common development
of the entire Cauchy surface or a maximal globally hyperbolic development. -/
theorem marked_vacuum_developments_locally_isometric
    (m:SpacelikeMarking G S) (n:SpacelikeMarking H S)
    (vg:G.IsVacuum) (vh:H.IsVacuum) (p:S)
    (first:∀s:S,∀v w:TangentSpace I₃ s,G.sliceFlat I₃ m.map s v w=H.sliceFlat I₃ n.map s v w)
    (K:∀s:S,TangentSpace I₃ s→L[ℝ]TangentSpace I₃ s→L[ℝ]ℝ) (km:m.HasSecondForm K) (kn:n.HasSecondForm K) :
    ∃F:OpenPartialHomeomorph M N,m.map p∈F.source ∧ G.IsLocalIsometry H F ∧ PreservesMarkingAt m n F p ∧
      ∀F':OpenPartialHomeomorph M N,m.map p∈F'.source→G.IsLocalIsometry H F'→PreservesMarkingAt m n F' p→
        (F:M→N)=ᶠ[𝓝 (m.map p)] (F':M→N) :=by
  let u:=chartAt Vec3 p
  have hu:u∈IsManifold.maximalAtlas I₃ ∞ S:=IsManifold.chart_mem_maximalAtlas p
  have pu:p∈u.source:=mem_chart_source Vec3 p
  obtain ⟨a,D₁,p₁,A⟩:=m.exists_adapted_chart u hu pu
  obtain ⟨b,D₂,p₂,B⟩:=n.exists_adapted_chart u hu pu
  let O:=D₁∩D₂
  have o:IsOpen O:=A.spatial.inter B.spatial
  have pO:u p∈O:=⟨p₁,p₂⟩
  have ab(y:Vec3)(hy:y∈O):initialSlice y∈a.target ∧ initialSlice y∈b.target:=by
    have aa:=A.ident y hy.1
    have bb:=B.ident y hy.2
    exact ⟨aa.2.2.1 ▸ a.map_source aa.2.1,bb.2.2.1 ▸ b.map_source bb.2.1⟩
  obtain ⟨da,na⟩:=A.native_data hu K km
  obtain ⟨db,nb⟩:=B.native_data hu K kn
  have spatial:m.firstCoordinates u=n.firstCoordinates u:=by
    funext y i j;exact first _ _ _
  have h₁:HasNativeChartData G a (m.firstCoordinates u) (formCoordinates u K) O:=
    fun y hy=>da y hy.1
  have h₂:HasNativeChartData H b (m.firstCoordinates u) (formCoordinates u K) O:=by
    rw [spatial];exact fun y hy=>db y hy.2
  obtain ⟨F,ps,_,_,sf,mark⟩:=native_marked_vacuum_germ G H vg vh a b A.atlas B.atlas o pO
    (m.firstCoordinates u) (formCoordinates u K) (fun y hy=>m.firstCoordinates_pos u hu (A.ident y hy.1).1)
    (ab (u p) pO).1 (ab (u p) pO).2 h₁ h₂
  have xy (q:S) (qu:q∈u.source) (qO:u q∈O):
      a.symm (initialSlice (u q))=m.map q ∧ b.symm (initialSlice (u q))=n.map q:=by
    have aa:=A.ident (u q) qO.1
    have bb:=B.ident (u q) qO.2
    rw [u.left_inv qu] at aa bb
    exact ⟨aa.2.2.1 ▸ a.left_inv aa.2.1,bb.2.2.1 ▸ b.left_inv bb.2.1⟩
  have pf:m.map p∈F.source:=(xy p pu pO).1 ▸ ps
  have localMap:PreservesMarkingAt m n F p:=by
    have EO:∀ᶠ q in 𝓝 p,u q∈O:=(contMDiffAt_of_mem_maximalAtlas hu pu).continuousAt.tendsto (o.mem_nhds pO)
    have EF:∀ᶠ q in 𝓝 p,m.map q∈F.source:=m.embedded.contMDiff.continuous.continuousAt.tendsto (F.open_source.mem_nhds pf)
    have entry:∀ᶠ q in 𝓝 p,F (m.map q)=n.map q ∧
      tangentMap I₄ I₄ (F:M→N) ⟨m.map q,m.normal q⟩=TotalSpace.mk' Vec4 (n.map q) (n.normal q):=by
      filter_upwards [u.open_source.mem_nhds pu,EO,EF] with q qu qO qF
      obtain ⟨xa,xb⟩:=xy q qu qO
      obtain ⟨_,fix,dF⟩:=mark (u q) qO (ab (u q) qO).1 (xa.symm ▸ qF)
      rw [xa,xb] at fix
      rw [xa] at dF
      let nv:=markedNormal (metricInChart4 H.toPseudoRiemannianMetric b (initialSlice (u q)))
      have v1:=na (u q) qO.1
      have v2:=nb (u q) qO.2
      rw [u.left_inv qu] at v1 v2
      rw [v1] at dF
      refine ⟨fix,?_⟩
      calc
        _=TotalSpace.mk' Vec4 (F (m.map q)) (AtlasChart.field b nv (F (m.map q))) :=
          congrArg (TotalSpace.mk' Vec4 (F (m.map q))) dF
        _=TotalSpace.mk' Vec4 (n.map q) (AtlasChart.field b nv (n.map q)) :=
          congrArg (fun z:N=>TotalSpace.mk' Vec4 z (AtlasChart.field b nv z)) fix
        _=_:=congrArg (TotalSpace.mk' Vec4 (n.map q)) v2
    exact ⟨entry.mono fun _ h=>h.1,entry.mono fun _ h=>h.2⟩
  refine ⟨F,pf,sf,localMap,?_⟩
  intro F' pf' sf' loc'
  obtain ⟨atp,j⟩:=first_jet_of_marking m n p F F' sf sf' pf pf' localMap loc'
  exact IsometryGerm.lorentzian_isometries_agree_of_first_jet G H F F' sf sf' pf pf' atp j

/-- The unique marked local identifications agree on any connected common
piece containing the chosen point. This supplies the compatibility step for
gluing local comparisons, without assuming global hyperbolicity. -/
theorem marked_comparisons_agree_on_connected [T2Space N]
    (m:SpacelikeMarking G S) (n:SpacelikeMarking H S) (p:S)
    (F K:OpenPartialHomeomorph M N) (sf:G.IsLocalIsometry H F) (sk:G.IsLocalIsometry H K)
    (f:PreservesMarkingAt m n F p) (k:PreservesMarkingAt m n K p)
    {U:Set M} (conn:IsPreconnected U) (pU:m.map p∈U) (uf:U⊆F.source) (uk:U⊆K.source) :
    Set.EqOn (F:M→N) (K:M→N) U :=by
  obtain ⟨val,jet⟩:=first_jet_of_marking m n p F K sf sk (uf pU) (uk pU) f k
  exact IsometryGerm.lorentzian_isometries_agree_on_connected G H F K sf sk conn uf uk pU val jet

end
end TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment
