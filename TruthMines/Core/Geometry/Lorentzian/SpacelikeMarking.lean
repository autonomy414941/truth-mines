module

public import TruthMines.Core.Geometry.Lorentzian.SpacelikeCollar
public import TruthMines.Core.Geometry.Lorentzian.ConnectionRegularity
public import Mathlib.Geometry.Manifold.SmoothEmbedding
/-!
# Marked embedded spacelike hypersurfaces

In arbitrary finite spatial dimension, a marking is a true smooth embedding with its smooth unit timelike normal and
positive induced metric. Any such marking gives an adapted two-sided ambient
collar through the inverse function theorem; no adapted chart is assumed.
-/
@[expose] public section
open Set Filter Finset Bundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian
noncomputable section
set_option autoImplicit false
variable {X V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]
variable {S M:Type*} [TopologicalSpace S] [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S]
  [TopologicalSpace M] [ChartedSpace V M] [IsManifold 𝓘(ℝ,V) ∞ M]

/-- A genuinely spacelike smooth marking with a choice of timelike unit normal.
The metric and all differential conditions are the native manifold objects. -/
structure SpacelikeMarking (G:LorentzianMetric 𝓘(ℝ,V) M) (X:Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] (S:Type*) [TopologicalSpace S]
    [ChartedSpace X S] [IsManifold 𝓘(ℝ,X) ∞ S] where
  map:S→M
  embedded:Manifold.IsSmoothEmbedding 𝓘(ℝ,X) 𝓘(ℝ,V) ∞ map
  normal:∀s:S,TangentSpace 𝓘(ℝ,V) (map s)
  smoothNormal:ContMDiff 𝓘(ℝ,X) (𝓘(ℝ,V)).tangent ∞ (fun s=>TotalSpace.mk' V (map s) (normal s))
  unit:∀s:S,G.form (map s) (normal s) (normal s)= -1
  orth:∀s:S,∀v:TangentSpace 𝓘(ℝ,X) s,G.form (map s) (normal s) (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,V) map s v)=0
  spacelike:∀s:S,∀v:TangentSpace 𝓘(ℝ,X) s,v≠0→0<G.sliceFlat 𝓘(ℝ,X) map s v v

/-- Signed second fundamental form of the embedded marking, tested against
actual smooth tangent fields and all ambient extensions that agree along the
marking near the point. The collar below provides the required extensions. -/
def SpacelikeMarking.HasSecondForm {G:LorentzianMetric 𝓘(ℝ,V) M} (m:SpacelikeMarking G X S)
    (K:∀s:S,TangentSpace 𝓘(ℝ,X) s→L[ℝ]TangentSpace 𝓘(ℝ,X) s→L[ℝ]ℝ) : Prop :=
  ∀(D:CovariantDerivative 𝓘(ℝ,V) V (TangentSpace 𝓘(ℝ,V) : M→Type _)),
    G.toPseudoRiemannianMetric.Compatible D→D.torsion=0→∀(p:S) (v:TangentSpace 𝓘(ℝ,X) p)
      (W:∀q:S,TangentSpace 𝓘(ℝ,X) q) (Y:∀q:M,TangentSpace 𝓘(ℝ,V) q),
       ContMDiffAt 𝓘(ℝ,X) (𝓘(ℝ,X)).tangent ∞ (fun q=>TotalSpace.mk' X q (W q)) p→
       ContMDiffAt 𝓘(ℝ,V) (𝓘(ℝ,V)).tangent ∞ (fun q=>TotalSpace.mk' V q (Y q)) (m.map p)→
       (∀ᶠ q in 𝓝 p,Y (m.map q)=mfderiv 𝓘(ℝ,X) 𝓘(ℝ,V) m.map q (W q))→
       G.form (m.map p) (m.normal p) (D Y (m.map p) (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,V) m.map p v))=K p v (W p)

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

variable {G:LorentzianMetric 𝓘(ℝ,V) M}
def SpacelikeMarking.parameter (m:SpacelikeMarking G X S)
    (u:OpenPartialHomeomorph S X) (c:OpenPartialHomeomorph M V) (y:X):V:=c (m.map (u.symm y))
def SpacelikeMarking.normalCoordinates (m:SpacelikeMarking G X S)
    (u:OpenPartialHomeomorph S X) (c:OpenPartialHomeomorph M V) (y:X):V:=
  mvfderiv 𝓘(ℝ,V) c (m.map (u.symm y)) (m.normal (u.symm y))

theorem SpacelikeMarking.coordinates_smooth (m:SpacelikeMarking G X S)
    (u:OpenPartialHomeomorph S X) (c:OpenPartialHomeomorph M V)
    (hu:u∈IsManifold.maximalAtlas 𝓘(ℝ,X) ∞ S) (hc:c∈IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ M)
    {y:X} (hy:y∈u.target) (mc:m.map (u.symm y)∈c.source) :
    ContDiffAt ℝ ∞ (m.parameter u c) y ∧ ContDiffAt ℝ ∞ (m.normalCoordinates u c) y ∧
    ∀v:X,fderiv ℝ (m.parameter u c) y v = mvfderiv 𝓘(ℝ,V) c (m.map (u.symm y))
      (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,V) m.map (u.symm y) (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) u.symm y v)) :=by
  let z:=u.symm y
  let state:TangentBundle 𝓘(ℝ,V) M:=TotalSpace.mk' V (m.map z) (m.normal z)
  have su:=contMDiffAt_symm_of_mem_maximalAtlas hu hy
  have sc:=contMDiffAt_of_mem_maximalAtlas hc mc
  have sm:=m.embedded.contMDiff.contMDiffAt (x:=z)
  have p:= (sc.comp y (sm.comp y su)).contDiffAt
  have ht:ContMDiffAt (𝓘(ℝ,V)).tangent (𝓘(ℝ,V)).tangent ∞ (tangentMap 𝓘(ℝ,V) 𝓘(ℝ,V) c) state:=
    sc.contMDiffAt_tangentMap (by simp)
  have ho:=(contMDiff_snd_tangentBundle_modelSpace (n:=∞) V 𝓘(ℝ,V)).contMDiffAt (x:=tangentMap 𝓘(ℝ,V) 𝓘(ℝ,V) c state)
  have n:= (ho.comp y (ht.comp y (m.smoothNormal.contMDiffAt.comp y su))).contDiffAt
  refine ⟨p,n,?_⟩
  intro v
  change fderiv ℝ ((c:M→V)∘(m.map∘(u.symm:X→S))) y v=_
  have h:=mvfderiv_comp_apply y (f:=m.map∘(u.symm:X→S)) (g:=(c:M→V))
    (sc.mdifferentiableAt (by simp)) ((sm.comp y su).mdifferentiableAt (by simp)) (v:TangentSpace 𝓘(ℝ,X) y)
  rw [mvfderiv_eq_fderiv] at h
  have b:=mfderiv_comp_apply (g:=m.map) (f:=(u.symm:X→S)) y
    (sm.mdifferentiableAt (by simp)) (su.mdifferentiableAt (by simp)) (v:TangentSpace 𝓘(ℝ,X) y)
  exact h.trans (congrArg (mvfderiv 𝓘(ℝ,V) c (m.map z)) b)

/-- A smooth spacelike marking in arbitrary source and ambient chart models has
a true, two-sided ambient collar with the original parametrization and normal.
No adapted ambient chart is postulated. -/
theorem SpacelikeMarking.local_collar (m:SpacelikeMarking G X S)
    (dim:Module.finrank ℝ (ℝ×X)=Module.finrank ℝ V)
    (u:OpenPartialHomeomorph S X) (c:OpenPartialHomeomorph M V)
    (hu:u∈IsManifold.maximalAtlas 𝓘(ℝ,X) ∞ S) (hc:c∈IsManifold.maximalAtlas 𝓘(ℝ,V) ∞ M)
    {p:S} (pu:p∈u.source) (pc:m.map p∈c.source) :
    ∃(W:Set X) (e:OpenPartialHomeomorph (ℝ×X) V),IsOpen W ∧ u p∈W ∧
      (∀y∈W,y∈u.target ∧ m.map (u.symm y)∈c.source) ∧
      (e:ℝ×X→V)=SpacelikeCollar.collar (m.parameter u c) (m.normalCoordinates u c) ∧
      (0,u p)∈e.source ∧ e.target⊆c.target ∧ (∀q∈e.source,q.2∈W) ∧
      ContDiffOn ℝ ∞ (e:ℝ×X→V) e.source ∧ ContDiffOn ℝ ∞ (e.symm:V→ℝ×X) e.target ∧
      ∀y∈W,e (0,y)=m.parameter u c y ∧ fderiv ℝ e (0,y)=
        SpacelikeCollar.collarTangent (fderiv ℝ (m.parameter u c) y) (m.normalCoordinates u c y) :=by
  let q:=u p
  have pq:q∈u.target:=u.map_source pu
  have uq:u.symm q=p:=u.left_inv pu
  have mc:m.map (u.symm q)∈c.source:=uq ▸ pc
  have cc:ContinuousAt (m.map∘(u.symm:X→S)) q:=
    (m.embedded.contMDiff.continuous.continuousAt).comp (contMDiffAt_symm_of_mem_maximalAtlas hu pq).continuousAt
  obtain ⟨W,sub,oW,qW⟩:=mem_nhds_iff.mp (inter_mem (u.open_target.mem_nhds pq)
    (cc.preimage_mem_nhds (c.open_source.mem_nhds mc)))
  have bounds(y:X)(hy:y∈W): y∈u.target ∧ m.map (u.symm y)∈c.source:=sub hy
  let sg:=fun (y:X) (hy:y∈W)=>m.coordinates_smooth u c hu hc (bounds y hy).1 (bounds y hy).2
  have i:ContDiffOn ℝ ∞ (m.parameter u c) W:= fun y hy=>(sg y hy).1.contDiffWithinAt
  have n:ContDiffOn ℝ ∞ (m.normalCoordinates u c) W:=fun y hy=>(sg y hy).2.1.contDiffWithinAt
  let d:=mvfderiv 𝓘(ℝ,V) c (m.map (u.symm q))
  let K:=G.form (m.map (u.symm q)) (m.normal (u.symm q))
  let ell:=K.comp d.inverse
  have inv:d.IsInvertible:=AtlasConnection.mvfderiv_chart_isInvertible c hc mc
  have tr:ell (m.normalCoordinates u c q)≠0:=by
    change K (d.inverse (d (m.normal (u.symm q))))≠0
    rw [inv.inverse_apply_self]
    exact ne_of_eq_of_ne (m.unit _) (by norm_num)
  have ort(v:X):ell (fderiv ℝ (m.parameter u c) q v)=0:=by
    rw [(sg q qW).2.2]
    change K (d.inverse (d _))=0
    rw [inv.inverse_apply_self]
    exact m.orth _ _
  have inj:Function.Injective (fderiv ℝ (m.parameter u c) q):=by
    intro v w eq
    have zero:fderiv ℝ (m.parameter u c) q (v-w)=0:=by rw [map_sub,eq,sub_self]
    rw [(sg q qW).2.2] at zero
    let b:=mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) u.symm q (v-w)
    have ab:mfderiv 𝓘(ℝ,X) 𝓘(ℝ,V) m.map (u.symm q) b=0:=inv.injective (zero.trans d.map_zero.symm)
    have b0:b=0:=by
      by_contra hb
      have hp:=m.spacelike (u.symm q) b hb
      change 0<G.form _ (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,V) m.map _ b) (mfderiv 𝓘(ℝ,X) 𝓘(ℝ,V) m.map _ b) at hp
      rw [ab,map_zero] at hp
      exact (lt_irrefl 0 hp)
    apply sub_eq_zero.1
    rw [←inverse_chart_derivative u hu pq (v-w)]
    change mvfderiv 𝓘(ℝ,X) u (u.symm q) b=0
    rw [b0,map_zero]
  have target:m.parameter u c q∈c.target:=c.map_source mc
  obtain ⟨e,eq,qe,ec,et,se,si,j⟩:=SpacelikeCollar.transverse_embedding_collar dim oW qW i n ell tr ort inj c.open_target target
  exact ⟨W,e,oW,qW,bounds,eq,qe,ec,et,se,si,j⟩

end
end TruthMines.Core.Geometry.Lorentzian
