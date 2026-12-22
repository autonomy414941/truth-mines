module

public import TruthMines.Core.Geometry.Lorentzian.SpacelikeCollar
public import TruthMines.Core.Geometry.Lorentzian.ConnectionRegularity
public import TruthMines.VacuumTrappedSurfaces.NativeMarkedVacuumGerm
public import Mathlib.Geometry.Manifold.SmoothEmbedding
/-!
# Marked embedded spacelike hypersurfaces

A marking is a true smooth embedding with its smooth unit timelike normal and
positive induced metric. Any such marking gives an adapted two-sided ambient
collar through the inverse function theorem; no adapted chart is assumed.
-/
@[expose] public section
open Set Filter Finset Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.BlackHoleUniqueness TruthMines.VacuumTrappedSurfaces
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
namespace TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment
noncomputable section
set_option autoImplicit false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {S M:Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

/-- A genuinely spacelike smooth marking with a choice of timelike unit normal.
The metric and all differential conditions are the native manifold objects. -/
structure SpacelikeMarking (G:LorentzianMetric I₄ M) (S:Type*) [TopologicalSpace S]
    [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S] where
  map:S→M
  embedded:Manifold.IsSmoothEmbedding I₃ I₄ ∞ map
  normal:∀s:S,TangentSpace I₄ (map s)
  smoothNormal:ContMDiff I₃ (I₄).tangent ∞ (fun s=>TotalSpace.mk' Vec4 (map s) (normal s))
  unit:∀s:S,G.form (map s) (normal s) (normal s)= -1
  orth:∀s:S,∀v:TangentSpace I₃ s,G.form (map s) (normal s) (mfderiv I₃ I₄ map s v)=0
  spacelike:∀s:S,∀v:TangentSpace I₃ s,v≠0→0<G.sliceFlat I₃ map s v v

/-- Signed second fundamental form of the embedded marking, tested against
actual smooth tangent fields and all ambient extensions that agree along the
marking near the point. The collar below provides the required extensions. -/
def SpacelikeMarking.HasSecondForm {G:LorentzianMetric I₄ M} (m:SpacelikeMarking G S)
    (K:∀s:S,TangentSpace I₃ s→L[ℝ]TangentSpace I₃ s→L[ℝ]ℝ) : Prop :=
  ∀(D:CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M→Type _)),
    G.toPseudoRiemannianMetric.Compatible D→D.torsion=0→∀(p:S) (v:TangentSpace I₃ p)
      (W:∀q:S,TangentSpace I₃ q) (Y:∀q:M,TangentSpace I₄ q),
       ContMDiffAt I₃ (I₃).tangent ∞ (fun q=>TotalSpace.mk' Vec3 q (W q)) p→
       ContMDiffAt I₄ (I₄).tangent ∞ (fun q=>TotalSpace.mk' Vec4 q (Y q)) (m.map p)→
       (∀ᶠ q in 𝓝 p,Y (m.map q)=mfderiv I₃ I₄ m.map q (W q))→
       G.form (m.map p) (m.normal p) (D Y (m.map p) (mfderiv I₃ I₄ m.map p v))=K p v (W p)

theorem inverse_chart_derivative {E P:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace P] [ChartedSpace E P] [IsManifold 𝓘(ℝ,E) ∞ P]
    (u:OpenPartialHomeomorph P E) (hu:u∈IsManifold.maximalAtlas 𝓘(ℝ,E) ∞ P)
    {y:E} (hy:y∈u.target) (v:E) :
    mvfderiv 𝓘(ℝ,E) u (u.symm y) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) u.symm y v)=v:=by
  have eq:(u:P→E)∘(u.symm:E→P)=ᶠ[𝓝 y] id:=
    Filter.mem_of_superset (u.open_target.mem_nhds hy) (fun z hz=>u.right_inv hz)
  have d:mvfderiv 𝓘(ℝ,E) ((u:P→E)∘(u.symm:E→P)) y v=mvfderiv 𝓘(ℝ,E) id y v:=by
    unfold mvfderiv;rw [eq.mfderiv_eq (I:=𝓘(ℝ,E)) (I':=𝓘(ℝ,E))];rfl
  have chain:=mvfderiv_comp_apply y ((contMDiffAt_of_mem_maximalAtlas hu (u.map_target hy)).mdifferentiableAt (by simp))
    ((contMDiffAt_symm_of_mem_maximalAtlas hu hy).mdifferentiableAt (by simp)) (v:TangentSpace 𝓘(ℝ,E) y)
  rw [chain] at d
  have h : mvfderiv 𝓘(ℝ,E) (id:E→E) y v=v:=by rw [mvfderiv_eq_fderiv,fderiv_id];rfl
  exact d.trans h

variable {G:LorentzianMetric I₄ M}
def SpacelikeMarking.parameter (m:SpacelikeMarking G S)
    (u:OpenPartialHomeomorph S Vec3) (c:OpenPartialHomeomorph M Vec4) (y:Vec3):Vec4:=c (m.map (u.symm y))
def SpacelikeMarking.normalCoordinates (m:SpacelikeMarking G S)
    (u:OpenPartialHomeomorph S Vec3) (c:OpenPartialHomeomorph M Vec4) (y:Vec3):Vec4:=
  mvfderiv I₄ c (m.map (u.symm y)) (m.normal (u.symm y))

theorem SpacelikeMarking.coordinates_smooth (m:SpacelikeMarking G S)
    (u:OpenPartialHomeomorph S Vec3) (c:OpenPartialHomeomorph M Vec4)
    (hu:u∈IsManifold.maximalAtlas I₃ ∞ S) (hc:c∈IsManifold.maximalAtlas I₄ ∞ M)
    {y:Vec3} (hy:y∈u.target) (mc:m.map (u.symm y)∈c.source) :
    ContDiffAt ℝ ∞ (m.parameter u c) y ∧ ContDiffAt ℝ ∞ (m.normalCoordinates u c) y ∧
    ∀v:Vec3,fderiv ℝ (m.parameter u c) y v = mvfderiv I₄ c (m.map (u.symm y))
      (mfderiv I₃ I₄ m.map (u.symm y) (mfderiv I₃ I₃ u.symm y v)) :=by
  let z:=u.symm y
  let X:TangentBundle I₄ M:=TotalSpace.mk' Vec4 (m.map z) (m.normal z)
  have su:=contMDiffAt_symm_of_mem_maximalAtlas hu hy
  have sc:=contMDiffAt_of_mem_maximalAtlas hc mc
  have sm:=m.embedded.contMDiff.contMDiffAt (x:=z)
  have p:= (sc.comp y (sm.comp y su)).contDiffAt
  have ht:ContMDiffAt (I₄).tangent (I₄).tangent ∞ (tangentMap I₄ I₄ c) X:=
    sc.contMDiffAt_tangentMap (by simp)
  have ho:=(contMDiff_snd_tangentBundle_modelSpace (n:=∞) Vec4 I₄).contMDiffAt (x:=tangentMap I₄ I₄ c X)
  have n:= (ho.comp y (ht.comp y (m.smoothNormal.contMDiffAt.comp y su))).contDiffAt
  refine ⟨p,n,?_⟩
  intro v
  change fderiv ℝ ((c:M→Vec4)∘(m.map∘(u.symm:Vec3→S))) y v=_
  have h:=mvfderiv_comp_apply y (f:=m.map∘(u.symm:Vec3→S)) (g:=(c:M→Vec4))
    (sc.mdifferentiableAt (by simp)) ((sm.comp y su).mdifferentiableAt (by simp)) (v:TangentSpace I₃ y)
  rw [mvfderiv_eq_fderiv] at h
  have b:=mfderiv_comp_apply (g:=m.map) (f:=(u.symm:Vec3→S)) y
    (sm.mdifferentiableAt (by simp)) (su.mdifferentiableAt (by simp)) (v:TangentSpace I₃ y)
  exact h.trans (congrArg (mvfderiv I₄ c (m.map z)) b)

/-- A smooth spacelike marking in arbitrary source and ambient chart models has
a true, two-sided ambient collar with the original parametrization and normal.
No adapted ambient chart is postulated. -/
theorem SpacelikeMarking.local_collar (m:SpacelikeMarking G S)
    (u:OpenPartialHomeomorph S Vec3) (c:OpenPartialHomeomorph M Vec4)
    (hu:u∈IsManifold.maximalAtlas I₃ ∞ S) (hc:c∈IsManifold.maximalAtlas I₄ ∞ M)
    {p:S} (pu:p∈u.source) (pc:m.map p∈c.source) :
    ∃(W:Set Vec3) (e:OpenPartialHomeomorph (ℝ×Vec3) Vec4),IsOpen W ∧ u p∈W ∧
      (∀y∈W,y∈u.target ∧ m.map (u.symm y)∈c.source) ∧
      (e:ℝ×Vec3→Vec4)=SpacelikeCollar.collar (m.parameter u c) (m.normalCoordinates u c) ∧
      (0,u p)∈e.source ∧ e.target⊆c.target ∧ (∀q∈e.source,q.2∈W) ∧
      ContDiffOn ℝ ∞ (e:ℝ×Vec3→Vec4) e.source ∧ ContDiffOn ℝ ∞ (e.symm:Vec4→ℝ×Vec3) e.target ∧
      ∀y∈W,e (0,y)=m.parameter u c y ∧ fderiv ℝ e (0,y)=
        SpacelikeCollar.collarTangent (fderiv ℝ (m.parameter u c) y) (m.normalCoordinates u c y) :=by
  let q:=u p
  have pq:q∈u.target:=u.map_source pu
  have uq:u.symm q=p:=u.left_inv pu
  have mc:m.map (u.symm q)∈c.source:=uq ▸ pc
  have cc:ContinuousAt (m.map∘(u.symm:Vec3→S)) q:=
    (m.embedded.contMDiff.continuous.continuousAt).comp (contMDiffAt_symm_of_mem_maximalAtlas hu pq).continuousAt
  obtain ⟨W,sub,oW,qW⟩:=mem_nhds_iff.mp (inter_mem (u.open_target.mem_nhds pq)
    (cc.preimage_mem_nhds (c.open_source.mem_nhds mc)))
  have bounds(y:Vec3)(hy:y∈W): y∈u.target ∧ m.map (u.symm y)∈c.source:=sub hy
  let sg:=fun (y:Vec3) (hy:y∈W)=>m.coordinates_smooth u c hu hc (bounds y hy).1 (bounds y hy).2
  have i:ContDiffOn ℝ ∞ (m.parameter u c) W:= fun y hy=>(sg y hy).1.contDiffWithinAt
  have n:ContDiffOn ℝ ∞ (m.normalCoordinates u c) W:=fun y hy=>(sg y hy).2.1.contDiffWithinAt
  let d:=mvfderiv I₄ c (m.map (u.symm q))
  let K:=G.form (m.map (u.symm q)) (m.normal (u.symm q))
  let ell:=K.comp d.inverse
  have inv:d.IsInvertible:=AtlasConnection.mvfderiv_chart_isInvertible c hc mc
  have tr:ell (m.normalCoordinates u c q)≠0:=by
    change K (d.inverse (d (m.normal (u.symm q))))≠0
    rw [inv.inverse_apply_self]
    exact ne_of_eq_of_ne (m.unit _) (by norm_num)
  have ort(v:Vec3):ell (fderiv ℝ (m.parameter u c) q v)=0:=by
    rw [(sg q qW).2.2]
    change K (d.inverse (d _))=0
    rw [inv.inverse_apply_self]
    exact m.orth _ _
  have inj:Function.Injective (fderiv ℝ (m.parameter u c) q):=by
    intro v w eq
    have zero:fderiv ℝ (m.parameter u c) q (v-w)=0:=by rw [map_sub,eq,sub_self]
    rw [(sg q qW).2.2] at zero
    let b:=mfderiv I₃ I₃ u.symm q (v-w)
    have ab:mfderiv I₃ I₄ m.map (u.symm q) b=0:=inv.injective (zero.trans d.map_zero.symm)
    have b0:b=0:=by
      by_contra hb
      have hp:=m.spacelike (u.symm q) b hb
      change 0<G.form _ (mfderiv I₃ I₄ m.map _ b) (mfderiv I₃ I₄ m.map _ b) at hp
      rw [ab,map_zero] at hp
      exact (lt_irrefl 0 hp)
    apply sub_eq_zero.1
    rw [←inverse_chart_derivative u hu pq (v-w)]
    change mvfderiv I₃ u (u.symm q) b=0
    rw [b0,map_zero]
  have dim:Module.finrank ℝ (ℝ×Vec3)=Module.finrank ℝ Vec4:=splitChart.symm.toLinearEquiv.finrank_eq
  have target:m.parameter u c q∈c.target:=c.map_source mc
  obtain ⟨e,eq,qe,ec,et,se,si,j⟩:=SpacelikeCollar.transverse_embedding_collar dim oW qW i n ell tr ort inj c.open_target target
  exact ⟨W,e,oW,qW,bounds,eq,qe,ec,et,se,si,j⟩

/-- An output chart that flattens the true embedding and sends its specified
normal to the actual time axis, on an open part of the original initial manifold. -/
structure SpacelikeMarking.Adapted (m:SpacelikeMarking G S)
    (u:OpenPartialHomeomorph S Vec3) (a:OpenPartialHomeomorph M Vec4) (D:Set Vec3):Prop where
  atlas:a∈IsManifold.maximalAtlas I₄ ∞ M
  spatial:IsOpen D
  ident:∀y∈D,y∈u.target ∧ m.map (u.symm y)∈a.source ∧
    a (m.map (u.symm y))=initialSlice y ∧
    mvfderiv I₄ a (m.map (u.symm y)) (m.normal (u.symm y))=basisVec4 0

/-- The adapted ambient chart is constructed around every point of an arbitrary
genuinely spacelike embedding, with any chosen smooth spatial coordinates. -/
theorem SpacelikeMarking.exists_adapted_chart (m:SpacelikeMarking G S)
    (u:OpenPartialHomeomorph S Vec3) (hu:u∈IsManifold.maximalAtlas I₃ ∞ S) {p:S} (pu:p∈u.source) :
    ∃(a:OpenPartialHomeomorph M Vec4) (D:Set Vec3),u p∈D ∧ m.Adapted u a D :=by
  let c:=chartAt Vec4 (m.map p)
  have hc:c∈IsManifold.maximalAtlas I₄ ∞ M:=IsManifold.chart_mem_maximalAtlas (m.map p)
  have pc:m.map p∈c.source:=mem_chart_source Vec4 (m.map p)
  obtain ⟨W,e,oW,qW,bounds,_,qe,_,_,se,si,jets⟩:=m.local_collar u c hu hc pu pc
  let l:=splitChart.toHomeomorph.toOpenPartialHomeomorph
  let φ:=l.trans e
  let a:=c.trans φ.symm
  let D:Set Vec3:=W∩(fun y:Vec3=>((0:ℝ),y)) ⁻¹' e.source
  have oD:IsOpen D:=oW.inter (e.open_source.preimage (continuous_const.prodMk continuous_id))
  have pD:u p∈D:=⟨qW,qe⟩
  have sp:ContDiffOn ℝ ∞ (φ:Vec4→Vec4) φ.source:=se.comp splitChart.contDiff.contDiffOn (fun _ h=>h.2)
  have ps:ContDiffOn ℝ ∞ (φ.symm:Vec4→Vec4) φ.target:=
    splitChart.symm.contDiff.comp_contDiffOn (si.mono (fun _ h=>h.1))
  have ha:a∈IsManifold.maximalAtlas I₄ ∞ M:=by
    apply OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn
    · intro q hq
      have q1:q∈c.source:=hq.1
      have q2:c q∈φ.target:=hq.2
      exact (((ps.contDiffAt (φ.open_target.mem_nhds q2)).contMDiffAt).comp q
        (contMDiffAt_of_mem_maximalAtlas hc q1)).contMDiffWithinAt
    · intro y hy
      have y1:y∈φ.source:=hy.1
      have y2:φ y∈c.target:=hy.2
      exact ((contMDiffAt_symm_of_mem_maximalAtlas hc y2).comp y
        ((sp.contDiffAt (φ.open_source.mem_nhds y1)).contMDiffAt)).contMDiffWithinAt
  refine ⟨a,D,pD,ha,oD,?_⟩
  intro y hy
  let x:=initialSlice y
  let q:=u.symm y
  have msc:m.map q∈c.source:=(bounds y hy.1).2
  have lx:splitChart x=((0:ℝ),y):=split_initial y
  have xe:x∈φ.source:=by
    refine ⟨Set.mem_univ _,?_⟩
    change splitChart x∈e.source;rw [lx];exact hy.2
  have px:φ x=c (m.map q):=by
    change e (splitChart x)=c (m.map q);rw [lx];exact (jets y hy.1).1
  have cmt:c (m.map q)∈φ.target:=px ▸ φ.map_source xe
  have ma:m.map q∈a.source:=⟨msc,cmt⟩
  have am:a (m.map q)=x:=by change φ.symm (c (m.map q))=x;rw [←px,φ.left_inv xe]
  refine ⟨(bounds y hy.1).1,ma,am,?_⟩
  let n:=m.normalCoordinates u c y
  have dn:fderiv ℝ (φ:Vec4→Vec4) x (basisVec4 0)=n:=by
    have ex:splitChart x∈e.source:=by rw [lx];exact hy.2
    have H:=((se.contDiffAt (e.open_source.mem_nhds ex)).differentiableAt (by simp)).hasFDerivAt.comp x splitChart.hasFDerivAt
    change fderiv ℝ ((e:ℝ×Vec3→Vec4)∘splitChart) x (basisVec4 0)=n
    rw [H.fderiv,ContinuousLinearMap.comp_apply,lx]
    have tm:splitChart (basisVec4 0)=((1:ℝ),(0:Vec3)):=split_time_axis
    change fderiv ℝ e ((0:ℝ),y) (splitChart (basisVec4 0))=n
    rw [tm,(jets y hy.1).2]
    simp [SpacelikeCollar.collarTangent,n]
  have inv:fderiv ℝ (φ.symm:Vec4→Vec4) (φ x) (fderiv ℝ (φ:Vec4→Vec4) x (basisVec4 0))=basisVec4 0:=by
    have q1: (φ.symm:Vec4→Vec4)∘(φ:Vec4→Vec4)=ᶠ[𝓝 x] id:=
      Filter.mem_of_superset (φ.open_source.mem_nhds xe) (fun z hz=>φ.left_inv hz)
    have der:=congrArg (fun K:Vec4→L[ℝ]Vec4=>K (basisVec4 0)) q1.fderiv_eq
    rw [fderiv_comp x ((ps.contDiffAt (φ.open_target.mem_nhds (φ.map_source xe))).differentiableAt (by simp))
      ((sp.contDiffAt (φ.open_source.mem_nhds xe)).differentiableAt (by simp)),fderiv_id] at der
    exact der
  have ch:=mvfderiv_comp_apply (f:=(c:M→Vec4)) (g:=(φ.symm:Vec4→Vec4)) (m.map q)
    (((ps.contDiffAt (φ.open_target.mem_nhds cmt)).differentiableAt (by simp)).mdifferentiableAt)
    ((contMDiffAt_of_mem_maximalAtlas hc msc).mdifferentiableAt (by simp)) (m.normal q)
  rw [mvfderiv_eq_fderiv] at ch
  change mvfderiv I₄ ((φ.symm:Vec4→Vec4)∘(c:M→Vec4)) (m.map q) (m.normal q)=basisVec4 0
  change _=fderiv ℝ (φ.symm:Vec4→Vec4) (c (m.map q)) n at ch
  rw [ch,←px,←dn]
  exact inv


end
end TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment
