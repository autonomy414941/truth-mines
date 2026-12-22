module

public import TruthMines.VacuumTrappedSurfaces.SpacelikeVacuumDevelopment
public import TruthMines.Core.Geometry.Lorentzian.LocalIsometry

/-!
# Native marked vacuum isometry germs in arbitrary spacelike slice charts

Both spacetimes carry genuine smooth Lorentzian metrics on their own
manifolds. No coordinate Ricci equation is assumed. The local isometry fixes
the initial marking, preserves its normal, and pulls back the metric on
all actual tangent vectors.
-/
@[expose] public section
open Set Filter Finset Bundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldVacuum TruthMines.BlackHoleUniqueness.ManifoldConnection
open TruthMines.VacuumTrappedSurfaces TruthMines.VacuumTrappedSurfaces.GaussianData
namespace TruthMines.VacuumTrappedSurfaces.WaveCoordinates
set_option autoImplicit false
noncomputable section
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M N:Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
  [TopologicalSpace N] [ChartedSpace Vec4 N] [IsManifold I₄ ∞ N]

/-- A genuinely vacuum smooth Lorentzian manifold solves the complete signed
coordinate vacuum system in each member of its maximal smooth atlas. -/
theorem intrinsic_chart_vacuum (G:LorentzianMetric I₄ M) (vac:G.IsVacuum)
    (c:OpenPartialHomeomorph M Vec4) (hc:c∈IsManifold.maximalAtlas I₄ ∞ M) :
    SatisfiesEinsteinVacuum4 (metricInChart4 G.toPseudoRiemannianMetric c) c.target :=by
  obtain ⟨D,hg,ht,_,ric⟩:=vac
  refine ⟨c.open_target,fun i j z hz=>(metricInChart4_contDiffAt G.toPseudoRiemannianMetric c hc i j hz).contDiffWithinAt,?_,?_⟩
  · intro z hz
    have L:=chart_has_lorentzian_signature G c hc (c.map_target hz)
    rw [c.right_inv hz] at L;exact L
  · intro z hz
    have eq:= (ManifoldCurvature.ricci_zero_iff_coordinate_germ G.toPseudoRiemannianMetric D hg ht c hc (c.map_target hz)
      (Filter.EventuallyEq.rfl (f:=metricInChart4 G.toPseudoRiemannianMetric c))).1 (ric _)
    rw [c.right_inv hz] at eq;exact eq

/-- The matrix equality of bilinear forms is the equality on all true tangent
vectors, not just a list of equations on coordinate vectors. -/
theorem chart_matrix_pairing (G:PseudoRiemannianMetric I₄ M) (c:OpenPartialHomeomorph M Vec4)
    (hc:c∈IsManifold.maximalAtlas I₄ ∞ M) {p:M} (hp:p∈c.source) (v w:TangentSpace I₄ p) :
    bilinForm4 (metricInChart4 G c (c p)) (mvfderiv I₄ c p v) (mvfderiv I₄ c p w)=G.form p v w := by
  let E:=fun i:Fin 4=>AtlasChart.field c (basisVec4 i) p
  let a:=mvfderiv I₄ c p v
  let b:=mvfderiv I₄ c p w
  have pair(i j:Fin 4):metricInChart4 G c (c p) i j=G.form p (E i) (E j):=by
    unfold metricInChart4;rw [c.left_inv hp]
  have ev:v=∑i,a i • E i:=ManifoldCurvatureDerivative.chartFrameExpansion c hc hp v
  have ew:w=∑j,b j • E j:=ManifoldCurvatureDerivative.chartFrameExpansion c hc hp w
  calc
    _=∑i,∑j,G.form p (E i) (E j)*a i*b j := by
      unfold bilinForm4;simp only [pair,a,b]
    _=G.form p (∑i,a i • E i) (∑j,b j • E j) := by
      simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,smul_eq_mul,Finset.mul_sum]
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun i _=>sum_congr rfl fun j _=>by ring
    _=_:=by rw [←ev,←ew]

/-- The actual first and second forms of the marked chart slice, on the
manifold's own tangent and covariant-derivative objects. There is no coordinate
Ricci, contracted-Gamma, harmonic-chart, or component-jet hypothesis. -/
def HasNativeChartData (G:LorentzianMetric I₄ M) (c:OpenPartialHomeomorph M Vec4)
    (g k:Sym2Field3) (Ω:Set Vec3) : Prop :=
  ∀y∈Ω,∀_hz:initialSlice y∈c.target,
    let x:=c.symm (initialSlice y)
    let e:=fun i:Fin 3=>AtlasChart.field c (basisVec4 i.succ)
    let n:=AtlasChart.field c (markedNormal (metricInChart4 G.toPseudoRiemannianMetric c (initialSlice y))) x
    (∀i j,G.form x (e i x) (e j x)=g y i j) ∧
    ∀D:CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M→Type _),G.toPseudoRiemannianMetric.Compatible D→
      D.torsion=0→∀i j,G.form x n (D (e j) x (e i x))=k y i j

theorem coordinate_data_of_native (G:LorentzianMetric I₄ M) (c:OpenPartialHomeomorph M Vec4)
    (hc:c∈IsManifold.maximalAtlas I₄ ∞ M) (g k:Sym2Field3) {Ω:Set Vec3}
    (data:HasNativeChartData G c g k Ω) :
    HasSpacelikeCoordinateData (metricInChart4 G.toPseudoRiemannianMetric c) g k Ω c.target :=by
  intro y hy hz
  let z:=initialSlice y
  let p:=c.symm z
  let h:=metricInChart4 G.toPseudoRiemannianMetric c
  let e:=fun i:Fin 3=>AtlasChart.field c (basisVec4 i.succ)
  let n:=markedNormal (h z)
  let N:=AtlasChart.field c n p
  have hp:p∈c.source:=c.map_target hz
  have cp:c p=z:=c.right_inv hz
  obtain ⟨first,second⟩:=data y hy hz
  refine ⟨?_,?_⟩
  · ext i j;exact first i j
  obtain ⟨D,_,hg,ht,_⟩:=intrinsicChartLeviCivita4_holds G.toPseudoRiemannianMetric
  intro i j
  let w:=D (e j) p (e i p)
  have normal:mvfderiv I₄ c p N=n:=AtlasChart.push_field c hc _ hp
  have coeff(b:Fin 4):(mvfderiv I₄ c p w) b=christoffel4 h z b i.succ j.succ :=by
    change connectionComponent4 D c p b i.succ j.succ=_
    rw [connectionComponent4_eq_christoffel4 G.toPseudoRiemannianMetric D hg ht c hc hp,cp]
  have raw:=chart_matrix_pairing G.toPseudoRiemannianMetric c hc hp N w
  change bilinForm4 (h (c p)) (mvfderiv I₄ c p N) (mvfderiv I₄ c p w)=_ at raw
  rw [cp,normal] at raw
  unfold bilinForm4 at raw
  simp only [coeff] at raw
  exact raw.trans (second D hg ht i j)


/-- A genuine smooth coordinate comparison conjugates to a native Lorentzian
local isometry; the formula for its differential includes the normal direction. -/
theorem native_isometry_of_coordinate_isometry (G:LorentzianMetric I₄ M) (H:LorentzianMetric I₄ N)
    (c:OpenPartialHomeomorph M Vec4) (d:OpenPartialHomeomorph N Vec4)
    (hc:c∈IsManifold.maximalAtlas I₄ ∞ M) (hd:d∈IsManifold.maximalAtlas I₄ ∞ N)
    (e:OpenPartialHomeomorph Vec4 Vec4)
    (he:IsLocalIsometry4 ⊤ (metricInChart4 G.toPseudoRiemannianMetric c)
      (metricInChart4 H.toPseudoRiemannianMetric d) e.source e.target e)
    (hei:ContDiffOn ℝ ∞ (e.symm:Vec4→Vec4) e.target) :
    let F:=(c.trans e).trans d.symm
    G.IsLocalIsometry H F ∧ ∀x∈F.source,∀v:TangentSpace I₄ x,
      mvfderiv I₄ d (F x) (mfderiv I₄ I₄ F x v)=fderiv ℝ (e:Vec4→Vec4) (c x) (mvfderiv I₄ c x v) := by
  let F:=(c.trans e).trans d.symm
  have src {x:M} (h:x∈F.source) : (x∈c.source ∧ c x∈e.source) ∧ e (c x)∈d.target:=h
  have dst {y:N} (h:y∈F.target) : y∈d.source ∧ d y∈e.target ∧ e.symm (d y)∈c.target:=h
  have sm (x:M) (hx:x∈F.source) : ContMDiffAt I₄ I₄ ∞ (F:M→N) x :=by
    obtain ⟨⟨sx,se⟩,sd⟩:=src hx
    have ce:ContMDiffAt I₄ I₄ ∞ (e:Vec4→Vec4) (c x):=((he.contDiff.contDiffAt (e.open_source.mem_nhds se))).contMDiffAt
    change ContMDiffAt I₄ I₄ ∞ ((d.symm:Vec4→N)∘((e:Vec4→Vec4)∘(c:M→Vec4))) x
    exact (contMDiffAt_symm_of_mem_maximalAtlas hd sd).comp x (ce.comp x (contMDiffAt_of_mem_maximalAtlas hc sx))
  have si (y:N) (hy:y∈F.target) : ContMDiffAt I₄ I₄ ∞ (F.symm:N→M) y :=by
    obtain ⟨sy,se,sc⟩:=dst hy
    have ce:ContMDiffAt I₄ I₄ ∞ (e.symm:Vec4→Vec4) (d y):=(hei.contDiffAt (e.open_target.mem_nhds se)).contMDiffAt
    change ContMDiffAt I₄ I₄ ∞ ((c.symm:Vec4→M)∘((e.symm:Vec4→Vec4)∘(d:N→Vec4))) y
    exact (contMDiffAt_symm_of_mem_maximalAtlas hc sc).comp y (ce.comp y (contMDiffAt_of_mem_maximalAtlas hd sy))
  have chain (x:M) (hx:x∈F.source) (v:TangentSpace I₄ x) :
      mvfderiv I₄ d (F x) (mfderiv I₄ I₄ F x v) = fderiv ℝ e (c x) (mvfderiv I₄ c x v) := by
    obtain ⟨⟨sx,se⟩,sd⟩:=src hx
    have a:= (contMDiffAt_of_mem_maximalAtlas hd (d.map_target sd)).mdifferentiableAt (by simp)
    have b:= (sm x hx).mdifferentiableAt (by simp)
    have ce:MDifferentiableAt I₄ I₄ (e:Vec4→Vec4) (c x):=(he.contDiff.contDiffAt (e.open_source.mem_nhds se)).differentiableAt (by simp) |>.mdifferentiableAt
    have cc:= (contMDiffAt_of_mem_maximalAtlas hc sx).mdifferentiableAt (by simp)
    have same : (d:N→Vec4)∘(F:M→N)=ᶠ[𝓝 x] (e:Vec4→Vec4)∘(c:M→Vec4):=by
      filter_upwards [F.open_source.mem_nhds hx] with y hy
      exact d.right_inv (src hy).2
    have q:mvfderiv I₄ ((d:N→Vec4)∘(F:M→N)) x v=mvfderiv I₄ ((e:Vec4→Vec4)∘(c:M→Vec4)) x v:=by
      unfold mvfderiv;rw [same.mfderiv_eq (I:=I₄) (I':=I₄)];rfl
    rw [mvfderiv_comp x a b,ContinuousLinearMap.comp_apply,mvfderiv_comp x ce cc,ContinuousLinearMap.comp_apply,mvfderiv_eq_fderiv] at q
    exact q
  refine ⟨⟨fun x hx=>(sm x hx).contMDiffWithinAt,fun y hy=>(si y hy).contMDiffWithinAt,?_⟩,chain⟩
  intro x hx v w
  obtain ⟨⟨sx,se⟩,sd⟩:=src hx
  have hD : F x∈d.source:=d.map_target sd
  have dF : d (F x)=e (c x):=d.right_inv sd
  rw [←chart_matrix_pairing H.toPseudoRiemannianMetric d hd hD,←chart_matrix_pairing G.toPseudoRiemannianMetric c hc sx,chain x hx,chain x hx,dF]
  exact pullbackSym2_4_to_bilinForm4 ((he.contDiff.contDiffAt (e.open_source.mem_nhds se)).differentiableAt (by simp)) (he.pullback_metric _ se) _ _


/-- Pointwise uniqueness up to a genuine local manifold isometry for two
native Ricci-flat Lorentzian developments in (arbitrary lapse/shift) charts
marking the same spatial parameters. No coordinate vacuum assumption and no
prescribed harmonic chart appears as an input. -/
theorem native_marked_vacuum_germ (G:LorentzianMetric I₄ M) (H:LorentzianMetric I₄ N)
    (vG:G.IsVacuum) (vH:H.IsVacuum) (c:OpenPartialHomeomorph M Vec4) (d:OpenPartialHomeomorph N Vec4)
    (hc:c∈IsManifold.maximalAtlas I₄ ∞ M) (hd:d∈IsManifold.maximalAtlas I₄ ∞ N)
    {Ω:Set Vec3} {p:Vec3} (oΩ:IsOpen Ω) (hp:p∈Ω) (g k:Sym2Field3) (pos:∀y∈Ω,(g y).PosDef)
    (cp:initialSlice p∈c.target) (dp:initialSlice p∈d.target)
    (dG:HasNativeChartData G c g k Ω) (dH:HasNativeChartData H d g k Ω) :
    ∃F:OpenPartialHomeomorph M N,c.symm (initialSlice p)∈F.source ∧ F.source⊆c.source ∧
      F.target⊆d.source ∧ G.IsLocalIsometry H F ∧
      ∀y∈Ω,∀_cy:initialSlice y∈c.target,c.symm (initialSlice y)∈F.source→
        initialSlice y∈d.target ∧ F (c.symm (initialSlice y))=d.symm (initialSlice y) ∧
        mfderiv I₄ I₄ F (c.symm (initialSlice y))
          (AtlasChart.field c (markedNormal (metricInChart4 G.toPseudoRiemannianMetric c (initialSlice y)))
            (c.symm (initialSlice y))) =
          AtlasChart.field d (markedNormal (metricInChart4 H.toPseudoRiemannianMetric d (initialSlice y)))
            (F (c.symm (initialSlice y))) := by
  let h₁:=metricInChart4 G.toPseudoRiemannianMetric c
  let h₂:=metricInChart4 H.toPseudoRiemannianMetric d
  obtain ⟨e,es,sub₁,sub₂,iso,si,mark⟩:=local_geometric_uniqueness Ω p g k c.target d.target h₁ h₂
    oΩ hp pos (intrinsic_chart_vacuum G vG c hc) (intrinsic_chart_vacuum H vH d hd)
    cp dp (coordinate_data_of_native G c hc g k dG) (coordinate_data_of_native H d hd g k dH)
  let F:=(c.trans e).trans d.symm
  obtain ⟨native,chain⟩:=native_isometry_of_coordinate_isometry G H c d hc hd e iso si
  have src {x:M} (h:x∈F.source) : (x∈c.source ∧ c x∈e.source) ∧ e (c x)∈d.target:=h
  have dst {y:N} (h:y∈F.target) : y∈d.source ∧ d y∈e.target ∧ e.symm (d y)∈c.target:=h
  have cp' := c.right_inv cp
  refine ⟨F,?_,fun _ h=>(src h).1.1,fun _ h=>(dst h).1,native,?_⟩
  · change (c.symm (initialSlice p)∈c.source ∧ c (c.symm (initialSlice p))∈e.source) ∧ e (c (c.symm (initialSlice p)))∈d.target
    rw [cp'];exact ⟨⟨c.map_target cp,es⟩,sub₂ (e.map_source es)⟩
  intro y hy cy fy
  let z:=initialSlice y
  let x:=c.symm z
  have cx:c x=z:=c.right_inv cy
  have ey:z∈e.source:=by rw [←cx];exact (src fy).1.2
  obtain ⟨fix,der⟩:=mark y hy ey
  change e z=z at fix
  change fderiv ℝ e z (markedNormal (h₁ z))=markedNormal (h₂ z) at der
  have dy:z∈d.target:=by rw [←fix];exact sub₂ (e.map_source ey)
  have dx:F x=d.symm z:=by change d.symm (e (c x))=d.symm z;rw [cx,fix]
  have fx:F x∈d.source:=d.map_target (src fy).2
  refine ⟨dy,dx,?_⟩
  apply (AtlasChart.deriv_invertible d hd fx).injective
  let n₁:=markedNormal (h₁ z)
  let n₂:=markedNormal (h₂ z)
  have pc:mvfderiv I₄ c x (AtlasChart.field c n₁ x)=n₁:=AtlasChart.push_field c hc n₁ (c.map_target cy)
  have pd:mvfderiv I₄ d (F x) (AtlasChart.field d n₂ (F x))=n₂:=AtlasChart.push_field d hd n₂ fx
  change mvfderiv I₄ d (F x) (mfderiv I₄ I₄ F x (AtlasChart.field c n₁ x)) = mvfderiv I₄ d (F x) (AtlasChart.field d n₂ (F x))
  rw [chain x fy,pc,pd,cx]
  exact der

end
end TruthMines.VacuumTrappedSurfaces.WaveCoordinates
