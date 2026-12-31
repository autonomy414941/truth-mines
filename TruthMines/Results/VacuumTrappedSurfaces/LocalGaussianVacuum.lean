module

public import TruthMines.Results.VacuumTrappedSurfaces.GaussianCoordinateChart

/-! # Local smooth vacuum developments in unit-lapse, zero-shift gauges

The real harmonic-coordinate existence theorem is combined with the native
Gaussian normal geodesic theorem. Both prescribed initial forms survive the
change of coordinates. This is the local ingredient for gluing one spacetime
around an entire initial manifold.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Finset Bundle Topology Matrix
open scoped ContDiff Manifold Topology BigOperators
open TruthMines.Core.Geometry.Lorentzian TruthMines.BlackHoleUniqueness
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
open TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.WaveEvolution
open TruthMines.Core.Geometry.Lorentzian.OpenMetricRealization
open TruthMines.BlackHoleUniqueness.ManifoldConnection TruthMines.BlackHoleUniqueness.ManifoldVacuum
open TruthMines.VacuumTrappedSurfaces.GaussianData
open TruthMines.VacuumTrappedSurfaces.WaveCoordinates
namespace TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
local notation "I₃" => 𝓘(ℝ,Vec3)
local notation "I₄" => 𝓘(ℝ,Vec4)
local notation "Iₚ" => 𝓘(ℝ,ℝ × Vec3)
local notation "M" => Matrix (Fin 4) (Fin 4) ℝ
local notation "Conn" => CovariantDerivative I₄ Vec4 (TangentSpace I₄ : _ → Type _)

/-- The full native pairing, not just its diagonal, is determined by the
coordinate metric in the open Euclidean model. -/
theorem native_pair {U : TopologicalSpace.Opens Vec4} (G : LorentzianMetric I₄ U)
    (h : Sym2Field4) (rep : ∀ q : U, ∀ z∈U,metricInChart4 G.toPseudoRiemannianMetric (chartAt Vec4 q) z = h z)
    (q : U) (v w : Vec4) : G.form q v w = matrixPair (h q) v w := by
  have pair (i j : Fin 4) : G.form q (basisVec4 i) (basisVec4 j) = h q i j := by
    have E := congrFun (congrFun (rep q q q.2) i) j
    change G.form ((chartAt Vec4 q).symm (chartAt Vec4 q q))
      (AtlasChart.field (chartAt Vec4 q) (basisVec4 i) ((chartAt Vec4 q).symm (chartAt Vec4 q q)))
      (AtlasChart.field (chartAt Vec4 q) (basisVec4 j) ((chartAt Vec4 q).symm (chartAt Vec4 q q))) = _ at E
    rw [(chartAt Vec4 q).left_inv (mem_chart_source Vec4 q),open_frame,open_frame] at E
    exact E
  let b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hb (i : Fin 4) : b i = basisVec4 i := EuclideanSpace.basisFun_apply (Fin 4) ℝ i
  have p (i j : Fin 4) : G.form q (b i) (b j) = matrixPair (h q) (b i) (b j) := by
    rw [hb,hb,pair,TruthMines.BlackHoleUniqueness.ManifoldVacuum.matrixPair_on_basisVec4]
  calc
    _ = G.form q (∑ i,b.repr v i • b i) (∑ j,b.repr w j • b j) := by rw [b.sum_repr,b.sum_repr]
    _ = matrixPair (h q) (∑ i,b.repr v i • b i) (∑ j,b.repr w j • b j) := by
      simp only [map_sum,map_smul,_root_.sum_apply,_root_.smul_apply,smul_eq_mul,p]
    _ = _ := by rw [b.sum_repr,b.sum_repr]

/-- The actual second form of a normalized initial marking gives the
coordinate time Christoffel with the correct sign. -/
theorem native_second {U : TopologicalSpace.Opens Vec4} (G : LorentzianMetric I₄ U)
    (h : Sym2Field4) (q : U) (m k : Mat3)
    (rep : ∀ z∈U,metricInChart4 G.toPseudoRiemannianMetric (chartAt Vec4 q) z = h z)
    (ini : HasInitialFormsAt G q m k)
    (D : Conn) (hm : G.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) (i j : Fin 3) :
    -christoffel4 h q 0 i.succ j.succ = k i j := by
  let c := chartAt Vec4 q
  let e := fun a : Fin 4 => AtlasChart.field c (basisVec4 a) q
  have hc : c ∈ IsManifold.maximalAtlas I₄ ∞ U := IsManifold.chart_mem_maximalAtlas q
  have hp : q∈c.source := mem_chart_source Vec4 q
  have cq : c q = q.val := rfl
  have unu : G.form q (e 0) (e 0) = -1 := ini.1
  have ort (i : Fin 3) : G.form q (e 0) (e i.succ) = 0 := ini.2.1 i
  have normal (v : TangentSpace I₄ q) : G.form q (e 0) v = -(mvfderiv I₄ c q v) 0 := by
    calc
      _ = G.form q (e 0) (∑ a : Fin 4,(mvfderiv I₄ c q v) a • e a) :=
        congrArg (G.form q (e 0)) (ManifoldCurvatureDerivative.chartFrameExpansion c hc hp v)
      _ = _ := by
        simp only [map_sum,map_smul,smul_eq_mul,GaussianData.split_time]
        simp [unu,ort]
  have K := ini.2.2.2 D hm ht i j
  change G.form q (e 0) (D (AtlasChart.field c (basisVec4 j.succ)) q (e i.succ)) = k i j at K
  rw [normal] at K
  change -connectionComponent4 D c q 0 i.succ j.succ = k i j at K
  rw [connectionComponent4_eq_christoffel4 G.toPseudoRiemannianMetric D hm ht c hc hp,cq,
    christoffel4_congr_open U.isOpen rep q.property] at K
  exact K

/-- A genuine Gaussian neighborhood has this rectangular coordinate domain. -/
def box (δ : ℝ) (W : Set Vec3) : Set Vec4 := splitChart ⁻¹' (Ioo (-δ) δ ×ˢ W)

/-- The actual metric in a Gaussian gauge has unit lapse, zero shift and
positive spatial block. -/
structure IsGaussianBlock (h : Sym2Field4) (O : Set Vec4) : Prop where
  unit : ∀ z∈O,h z 0 0 = -1
  orthogonal : ∀ z∈O,∀ i : Fin 3,h z 0 i.succ = 0
  positive : ∀ z∈O,∀ v : Vec3,v ≠ 0 →
    0 < matrixPair (h z) (splitChart.symm (0,v)) (splitChart.symm (0,v))

/-- The first and signed second forms of the real local Einstein solution
are unchanged by its genuine Gaussian normal gauge, on a product neighborhood. -/
theorem local_gaussian_vacuum {g k : Sym2Field3} {Ω : Set Vec3} (oΩ : IsOpen Ω)
    (sg : ∀ i j,ContDiffOn ℝ ∞ (fun y => g y i j) Ω)
    (sk : ∀ i j,ContDiffOn ℝ ∞ (fun y => k y i j) Ω)
    (constraint : SatisfiesVacuumConstraints3 g k Ω) {p : Vec3} (hp : p∈Ω) :
    ∃ (δ : ℝ) (W : Set Vec3) (h : Sym2Field4),0 < δ ∧ IsOpen W ∧ p∈W ∧ W ⊆ Ω ∧
      SatisfiesEinsteinVacuum4 h (box δ W) ∧ IsGaussianBlock h (box δ W) ∧
      ∀ y∈W,h (initialSlice y) = border (-1) 0 (g y) ∧
        ∀ i j : Fin 3,-christoffel4 h (initialSlice y) 0 i.succ j.succ = k y i j := by
  obtain ⟨U,h,G,pU,_,vac,rep,_,ini⟩ := local_vacuum_development oΩ sg sk constraint hp
  let pD : initialDomain Ω oΩ U := ⟨p,hp,pU⟩
  let m := coordinateMarking Ω oΩ U G g k constraint.riemannian (fun y hy hu => (ini y hy hu).2)
  let u := chartAt Vec3 pD
  let q := initialMap Ω oΩ U pD
  obtain ⟨D,e,δ,W,hm,ht,_,hδ,pW,et,H,_,HG⟩ :=
    m.exists_gaussianCoordinatesOn splitChart.symm.toLinearEquiv.finrank_eq u
      (IsManifold.chart_mem_maximalAtlas _) (mem_chart_source Vec3 pD)
  let A := collarChart q e
  have src : A.source = box δ W := by simp only [A,collarChart_source,et,box]
  have sm := collarChart_smooth q e H.smooth H.inverse
  have maps : MapsTo A A.source U := fun z _ => (e.symm (splitChart z)).property
  have jd (z : Vec4) (hz : z∈A.source) : (jacobianMat4 A z).det ≠ 0 :=
    (jacobian_inverse A sm.1 sm.2 hz).2.2.1
  let Hh := pullbackSym2_4 A h
  have hv : SatisfiesEinsteinVacuum4 Hh A.source := vacuum_pullback vac A.open_source maps sm.1 jd
  have jet (y : Vec3) (hy : y∈W) := collarChart_initial_jet Ω oΩ U G g k constraint.riemannian
    (fun y hy hu => (ini y hy hu).2) pD e W H hy
  have pf : p∈W := pW
  have sub : W ⊆ Ω := fun y hy => (jet y hy).1
  have pair (z : Vec4) (hz : z∈A.source) (v w : Vec4) :
      matrixPair (Hh z) v w = -((splitChart v).1 * (splitChart w).1) +
        G.productSliceMetric e (splitChart z) (splitChart v).2 (splitChart w).2 := by
    have he : splitChart z∈e.target := by simpa only [A,collarChart_source,Set.mem_preimage] using hz
    have dA := (sm.1.contDiffAt (A.open_source.mem_nhds hz)).differentiableAt (by simp)
    have pull := pullbackSym2_4_to_bilinForm4 (g₁ := Hh) (g₂ := h) dA rfl v w
    rw [←matrixPair4_eq_bilinForm4,←matrixPair4_eq_bilinForm4] at pull
    rw [←pull,collarChart_derivative q e H.inverse hz,collarChart_derivative q e H.inverse hz]
    change matrixPair (h (e.symm (splitChart z)))
      (mfderiv Iₚ I₄ e.symm (splitChart z) (splitChart v))
      (mfderiv Iₚ I₄ e.symm (splitChart z) (splitChart w)) = _
    rw [←native_pair G h rep]
    exact (HG.2 _ he).1 _ _
  have blk : IsGaussianBlock Hh A.source := by
    refine ⟨?_,?_,?_⟩
    · intro z hz
      rw [←TruthMines.BlackHoleUniqueness.ManifoldVacuum.matrixPair_on_basisVec4 (Hh z) 0 0,pair z hz,basisVec4,split_time_axis]
      simp
    · intro z hz i
      rw [←TruthMines.BlackHoleUniqueness.ManifoldVacuum.matrixPair_on_basisVec4 (Hh z) 0 i.succ,pair z hz,basisVec4,basisVec4,split_time_axis,split_spatial_axis]
      simp
    · intro z hz v vn
      rw [pair z hz,splitChart.apply_symm_apply]
      have he : splitChart z∈e.target := by simpa only [A,collarChart_source,Set.mem_preimage] using hz
      simpa using (HG.2 _ he).2.2 v vn
  refine ⟨δ,W,Hh,hδ,H.spatial,pf,sub,src ▸ hv,src ▸ blk,?_⟩
  intro y hy
  obtain ⟨yΩ,yA,fix,J⟩ := jet y hy
  have yU : initialSlice y∈U := fix ▸ maps yA
  have transport := slice_forms_under_identity A.open_source vac.isOpen_domain H.spatial maps sm.1 vac.smooth
    (fun z hz => (vac.lorentzian z hz).isSymm) (fun z hz => ne_of_lt (vac.lorentzian z hz).det_neg)
    (fun x hx _ => (jet x hx).2.2.1) hy yA J
  refine ⟨transport.1.trans (ini y yΩ yU).1,?_⟩
  intro i j
  rw [transport.2 i j]
  exact native_second G h ⟨initialSlice y,yU⟩ (g y) (k y) (rep _) (ini y yΩ yU).2 D hm ht i j

end TruthMines.VacuumTrappedSurfaces.CoordinateGaussian
