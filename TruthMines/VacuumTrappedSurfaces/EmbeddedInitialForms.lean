module

public import TruthMines.VacuumTrappedSurfaces.SpacelikeEmbedding

/-!
# Intrinsic initial data in the adapted spacetime chart

The two native hypersurface forms determine the chart data used by the reduced
Einstein comparison. In particular the spatial frame fields really extend
the tangent pushforwards, so the second fundamental form is not postulated in
coordinates.
-/
@[expose] public section
open Set Filter Finset Bundle
open scoped Manifold ContDiff Topology Matrix
open TruthMines.Core.Geometry.Lorentzian TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.VacuumTrappedSurfaces.WaveCoordinates TruthMines.VacuumTrappedSurfaces.GaussianData
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
namespace TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment
noncomputable section
set_option autoImplicit false
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {S M:Type*} [TopologicalSpace S] [ChartedSpace Vec3 S] [IsManifold I₃ ∞ S]
  [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M] {G:LorentzianMetric I₄ M}

def SpacelikeMarking.firstCoordinates (m:SpacelikeMarking G S) (u:OpenPartialHomeomorph S Vec3) : Sym2Field3 :=
  fun y i j=>G.sliceFlat I₃ m.map (u.symm y) (AtlasChart.field u (basisVec3 i) (u.symm y))
    (AtlasChart.field u (basisVec3 j) (u.symm y))
def formCoordinates (u:OpenPartialHomeomorph S Vec3) (K:∀s:S,TangentSpace I₃ s→L[ℝ]TangentSpace I₃ s→L[ℝ]ℝ) : Sym2Field3 :=
  fun y i j=>K (u.symm y) (AtlasChart.field u (basisVec3 i) (u.symm y)) (AtlasChart.field u (basisVec3 j) (u.symm y))

theorem SpacelikeMarking.firstCoordinates_pos (m:SpacelikeMarking G S)
    (u:OpenPartialHomeomorph S Vec3) (hu:u∈IsManifold.maximalAtlas I₃ ∞ S) {y:Vec3} (hy:y∈u.target):
    (m.firstCoordinates u y).PosDef :=by
  let p:=u.symm y
  have ps:p∈u.source:=u.map_target hy
  let W:=fun i:Fin 3=>AtlasChart.field u (basisVec3 i) p
  let L:=mfderiv I₃ I₄ m.map p
  let B:=G.form (m.map p)
  let A:=m.firstCoordinates u y
  have vals(i j:Fin 3):A i j=B (L (W i)) (L (W j)):=rfl
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · ext i j;exact G.symmetric _ _ _
  intro x xn
  let v:=∑i,x i • W i
  have nv:v≠0:=by
    intro vz
    apply xn
    funext k
    let P: TangentSpace I₃ p→L[ℝ]ℝ:=(EuclideanSpace.proj k).comp (mvfderiv I₃ u p)
    have pw(i:Fin 3):P (W i)=basisVec3 i k:=
      congrArg (EuclideanSpace.proj k) (AtlasChart.push_field u hu (basisVec3 i) ps)
    have z:=congrArg P vz
    change P (∑i,x i • W i)=P 0 at z
    simp only [map_sum,map_smul,smul_eq_mul,pw,map_zero] at z
    simpa [basisVec3,PiLp.single_apply,eq_comm] using z
  have pos:=m.spacelike p v nv
  change 0<B (L v) (L v) at pos
  have eq:B (L v) (L v)=star x ⬝ᵥ (A *ᵥ x):=by
    unfold v
    simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,Finset.mul_sum,
      Matrix.mulVec,dotProduct,Pi.star_apply,star_trivial,vals]
    conv_lhs => rw [sum_comm]
    refine sum_congr rfl fun i _=>sum_congr rfl fun j _=>?_
    ring
  exact eq ▸ pos

/-- The differential of any smooth map whose chart germ is the
coordinate initial plane sends each spatial chart vector to the corresponding
ambient spatial vector. No unit normal or second fundamental form is used. -/
theorem push_spatial_of_initial_germ (f : S → M) (u : OpenPartialHomeomorph S Vec3)
    (a : OpenPartialHomeomorph M Vec4) (hu : u ∈ IsManifold.maximalAtlas I₃ ∞ S)
    (ha : a ∈ IsManifold.maximalAtlas I₄ ∞ M) {p : S} (pu : p ∈ u.source) (pc : f p ∈ a.source)
    (sf : MDifferentiableAt I₃ I₄ f p)
    (eq : (a : M → Vec4) ∘ f =ᶠ[𝓝 p] initialSlice ∘ (u : S → Vec3)) (i : Fin 3) :
    mfderiv I₃ I₄ f p (AtlasChart.field u (basisVec3 i) p) =
      AtlasChart.field a (basisVec4 i.succ) (f p) := by
  let v:=AtlasChart.field u (basisVec3 i) p
  have d:mvfderiv I₃ ((a:M→Vec4)∘f) p v=mvfderiv I₃ (initialSlice∘(u:S→Vec3)) p v:=by
    unfold mvfderiv;rw [eq.mfderiv_eq (I:=I₃) (I':=I₄)];rfl
  have ds:MDifferentiableAt I₃ I₄ initialSlice (u p):=(initialSlice_smooth.differentiable (by simp) (u p)).mdifferentiableAt
  have A:=mvfderiv_comp_apply (f:=f) (g:=(a:M→Vec4)) p
    ((contMDiffAt_of_mem_maximalAtlas ha pc).mdifferentiableAt (by simp))
    (sf) v
  have C:=mvfderiv_comp_apply (f:=(u:S→Vec3)) (g:=initialSlice) p ds
    ((contMDiffAt_of_mem_maximalAtlas hu pu).mdifferentiableAt (by simp)) v
  have axis:fderiv ℝ initialSlice (u p) (basisVec3 i)=basisVec4 i.succ:=by
    have s:= initial_spatial_jet (id:Vec4→Vec4) (u p) differentiableAt_id i
    simpa [chartJet,basisVec3,basisVec4] using s.symm
  have uv:mvfderiv I₃ u p v=basisVec3 i:=AtlasChart.push_field u hu _ pu
  apply (AtlasConnection.mvfderiv_chart_isInvertible a ha pc).injective
  change mvfderiv I₄ a (f p) (mfderiv I₃ I₄ f p v)=_
  rw [←A,d,C,mvfderiv_eq_fderiv]
  change fderiv ℝ initialSlice (u p) (mvfderiv I₃ u p v)=_
  rw [uv]
  exact axis.trans (AtlasChart.push_field a ha _ pc).symm

/-- Differentiating the marking identity gives the tangential coordinate
frame, everywhere on the open spatial patch, not only at the original point. -/
theorem SpacelikeMarking.Adapted.push_spatial {m:SpacelikeMarking G S}
    {u:OpenPartialHomeomorph S Vec3} {a:OpenPartialHomeomorph M Vec4} {D:Set Vec3}
    (h:m.Adapted u a D) (hu:u∈IsManifold.maximalAtlas I₃ ∞ S) {p:S} (pu:p∈u.source)
    (pD:u p∈D) (i:Fin 3) : mfderiv I₃ I₄ m.map p (AtlasChart.field u (basisVec3 i) p)=
      AtlasChart.field a (basisVec4 i.succ) (m.map p) :=by
  have ip:=h.ident (u p) pD
  rw [u.left_inv pu] at ip
  have eq:(a:M→Vec4)∘m.map=ᶠ[𝓝 p] initialSlice∘(u:S→Vec3):=by
    have c:= (contMDiffAt_of_mem_maximalAtlas hu pu).continuousAt.tendsto (h.spatial.mem_nhds pD)
    filter_upwards [u.open_source.mem_nhds pu,c] with q qu qD
    have qq:=(h.ident (u q) qD).2.2.1
    rwa [u.left_inv qu] at qq
  exact push_spatial_of_initial_germ m.map u a hu h.atlas pu ip.2.1
    (m.embedded.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) eq i

/-- The canonical chart normal is the actual prescribed timelike normal, and
the signed coordinate second fundamental form is the original intrinsic one. -/
theorem SpacelikeMarking.Adapted.native_data {m:SpacelikeMarking G S}
    {u:OpenPartialHomeomorph S Vec3} {a:OpenPartialHomeomorph M Vec4} {D:Set Vec3}
    (h:m.Adapted u a D) (hu:u∈IsManifold.maximalAtlas I₃ ∞ S)
    (K:∀s:S,TangentSpace I₃ s→L[ℝ]TangentSpace I₃ s→L[ℝ]ℝ) (k:m.HasSecondForm K) :
    HasNativeChartData G a (m.firstCoordinates u) (formCoordinates u K) D ∧
    ∀y∈D, AtlasChart.field a (markedNormal (metricInChart4 G.toPseudoRiemannianMetric a (initialSlice y)))
      (m.map (u.symm y))=m.normal (u.symm y) :=by
  have law (y:Vec3) (hy:y∈D) :
      let p:=u.symm y
      let x:=m.map p
      let E:=fun i:Fin 4=>AtlasChart.field a (basisVec4 i)
      let w:=fun i:Fin 3=>AtlasChart.field u (basisVec3 i)
      let N:=AtlasChart.field a (markedNormal (metricInChart4 G.toPseudoRiemannianMetric a (initialSlice y))) x
      N=m.normal p ∧
      (∀i j:Fin 3,G.form x (E i.succ x) (E j.succ x)=m.firstCoordinates u y i j) ∧
      ∀(D':CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M→Type _)),
        G.toPseudoRiemannianMetric.Compatible D'→D'.torsion=0→∀i j:Fin 3,
          G.form x N (D' (E j.succ) x (E i.succ x))=K p (w i p) (w j p) :=by
    let p:=u.symm y
    let x:=m.map p
    let z:=initialSlice y
    let E:=fun i:Fin 4=>AtlasChart.field a (basisVec4 i)
    let w:=fun i:Fin 3=>AtlasChart.field u (basisVec3 i)
    have ay:=h.ident y hy
    have pu:p∈u.source:=u.map_target ay.1
    have uy:u p=y:=u.right_inv ay.1
    have xa:x∈a.source:=ay.2.1
    have ax:a x=z:=ay.2.2.1
    have back:a.symm z=x:=by rw [←ax,a.left_inv xa]
    have sjet(i:Fin 3):mfderiv I₃ I₄ m.map p (w i p)=E i.succ x:=
      h.push_spatial hu pu (uy.symm ▸ hy) i
    have tjet:E 0 x=m.normal p:=by
      apply (AtlasConnection.mvfderiv_chart_isInvertible a h.atlas xa).injective
      exact (AtlasChart.push_field a h.atlas _ xa).trans ay.2.2.2.symm
    have f(i j:Fin 3):G.form x (E i.succ x) (E j.succ x)=m.firstCoordinates u y i j:=by
      rw [←sjet,←sjet];rfl
    let A:=metricInChart4 G.toPseudoRiemannianMetric a z
    let B:=m.firstCoordinates u y
    have ev(i j:Fin 4):A i j=G.form x (E i x) (E j x):=by
      change G.form (a.symm z) (E i (a.symm z)) (E j (a.symm z))=_
      rw [back]
    have gram:A=border (-1) 0 B:=by
      ext i j;rw [ev]
      refine Fin.cases ?_ (fun i=>?_) i <;> refine Fin.cases ?_ (fun j=>?_) j
      · rw [tjet];exact m.unit p
      · rw [tjet,←sjet];exact m.orth p _
      · rw [G.symmetric,tjet,←sjet];exact m.orth p _
      · exact f _ _
    have pos:B.PosDef:=m.firstCoordinates_pos u hu ay.1
    have binv:(border (-1) 0 B)⁻¹=border (-1) 0 B⁻¹:=gaussian_inverse pos
    have normal:markedNormal A=basisVec4 0:=by
      apply WithLp.ofLp_injective;funext i
      rw [gram]
      refine Fin.cases ?_ (fun j=>?_) i <;>
        simp [markedNormal,binv,basisVec4_apply]
    have N:AtlasChart.field a (markedNormal A) x=m.normal p:=by rw [normal];exact tjet
    refine ⟨N,f,?_⟩
    intro D₀ hg ht i j
    have near:∀ᶠ q in 𝓝 p,E j.succ (m.map q)=mfderiv I₃ I₄ m.map q (w j q):=by
      have c:∀ᶠ q in 𝓝 p,u q∈D:=(contMDiffAt_of_mem_maximalAtlas hu pu).continuousAt.tendsto
        (h.spatial.mem_nhds (uy.symm ▸ hy))
      filter_upwards [u.open_source.mem_nhds pu,c] with q qu qD
      exact (h.push_spatial hu qu qD j).symm
    have raw:=k D₀ hg ht p (w i p) (w j) (E j.succ)
      (AtlasChart.field_smooth u hu _ pu) (AtlasChart.field_smooth a h.atlas _ xa) near
    change G.form x (AtlasChart.field a (markedNormal A) x) (D₀ (E j.succ) x (E i.succ x))=_
    rw [N,←sjet];exact raw
  refine ⟨?_,fun y hy=>(law y hy).1⟩
  intro y hy _
  have hxy:=h.ident y hy
  have z:a.symm (initialSlice y)=m.map (u.symm y):=by rw [←hxy.2.2.1,a.left_inv hxy.2.1]
  dsimp only
  rw [z]
  exact (law y hy).2

end
end TruthMines.VacuumTrappedSurfaces.EmbeddedDevelopment
