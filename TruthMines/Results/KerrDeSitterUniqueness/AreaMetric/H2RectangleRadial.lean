module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WalledNormalDistance
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.LocalRadialBoundary
import Mathlib.Tactic

/-! # The nondegenerate orbit two-metric, including its reflected corners.
Unlike the V² area metric, this metric has positive length density on
the whole closed rectangle. The four sides are totally geodesic.
-/
@[expose] public noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)
local notation "Dπ" => (Set.prod (Icc (0:ℝ) Real.pi) (Icc 0 Real.pi))
local notation "Ωπ" => (Set.prod (Ioo (0:ℝ) Real.pi) (Ioo 0 Real.pi))

/-- Reuse the genuine conformal-distance machinery with unit axial factor;
its length density is precisely exp(a), the length density of h₂. -/
def orbitMetricFields (a:Plane→ℝ):Fields:=⟨fun _=>1,fun _=>1,a,fun _=>0⟩

theorem orbitMetricFields_k (a:Plane→ℝ):(orbitMetricFields a).k=a:=by
  funext q;unfold Routhian.VacuumFields.k Routhian.logArea orbitMetricFields;simp

theorem orbitMetricFields_density (a:Plane→ℝ)(p:Plane):completionDensity (orbitMetricFields a) p=Real.exp (a p):=by
  unfold completionDensity orbitMetricFields;simp

theorem second_normal_derivative_zero {a:Plane→ℝ}{edge x:ℝ}
    (ha:DifferentiableAt ℝ a (x,edge))
    (even:(fun y:ℝ=>a (x,y))=ᶠ[𝓝 edge] fun y=>a (x,2*edge-y)):
    orbitD 1 a (x,edge)=0:=by
  let v:Plane:=planarBasis 1
  let b:ℝ:=orbitD 1 a (x,edge)
  have X:HasDerivAt (fun y:ℝ=>(x,y)) v edge:=
    (hasDerivAt_const edge x).prodMk (hasDerivAt_id edge)
  have A:HasDerivAt (fun y:ℝ=>a (x,y)) b edge:=ha.hasFDerivAt.comp_hasDerivAt edge X
  have refl:HasDerivAt (fun y:ℝ=>2*edge-y) (-1) edge:=by
    simpa using (hasDerivAt_id edge).const_sub (2*edge)
  have eq:2*edge-edge=edge:=by ring
  have B:HasDerivAt (fun y:ℝ=>a (x,2*edge-y)) (-b) edge:=by
    have H:=A.comp_of_eq edge refl eq.symm
    change HasDerivAt (fun y:ℝ=>a (x,2*edge-y)) (b*(-1)) edge at H
    convert H using 1
    ring
  have H:=A.unique (B.congr_of_eventuallyEq even)
  change b= -b at H
  linarith only [H]

def coordinateProjection (i:OrbitSlot)(p z:Plane):Plane:=
  if i=0 then (p.1,z.2) else (z.1,p.2)

theorem projection_mem_ball (i:OrbitSlot){p z:Plane}{r:ℝ}(r0:0<r)(hz:z∈ball p r):
    coordinateProjection i p z∈ball p r:=by
  rw [mem_ball,dist_eq_norm,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,Real.norm_eq_abs,max_lt_iff] at hz
  fin_cases i <;> simp [coordinateProjection,mem_ball,dist_eq_norm,Prod.norm_def,Real.norm_eq_abs,Prod.fst_sub,Prod.snd_sub,max_lt_iff,hz.1,hz.2,r0]

theorem projection_difference (i:OrbitSlot)(p z:Plane):
    ‖z-coordinateProjection i p z‖=|planeCoordinate i z-planeCoordinate i p|:=by
  fin_cases i <;> simp [coordinateProjection,planeCoordinate,Prod.norm_def,Prod.fst_sub,Prod.snd_sub,Real.norm_eq_abs,abs_nonneg]

theorem coordinate_derivative_bound {a:Plane→ℝ}(ha:ContDiff ℝ ∞ a)(i:OrbitSlot)
    {p:Plane}{r B:ℝ}(r0:0<r)
    (zero:∀z∈ball p r,orbitD i a (coordinateProjection i p z)=0)
    (second:∀z∈ball p r,‖fderiv ℝ (orbitD i a) z‖≤B):
    ∀z∈ball p r,|orbitD i a z|≤B*|planeCoordinate i z-planeCoordinate i p|:=by
  intro z hz
  have G:ContDiff ℝ ∞ (orbitD i a):=(ha.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have H:=Convex.norm_image_sub_le_of_norm_fderiv_le (s:=ball p r) (f:=orbitD i a) (C:=B)
    (fun z _=>G.differentiable (by simp) z) second (convex_ball p r) (projection_mem_ball i r0 hz) hz
  rw [zero z hz,sub_zero,Real.norm_eq_abs,projection_difference] at H
  exact H

def rectangleWall (p:Plane)(i:OrbitSlot)(e:ℝ)(side:Bool):Prop:=
  planeCoordinate i p=e∧((e=0∧side=true)∨(e=Real.pi∧side=false))

theorem orbit_rectangle_radial {μ:ℝ}(hm:0<μ){a:Plane→ℝ}(ha:ContDiff ℝ ∞ a)
    (even:∀x y,a (-x,y)=a (x,y)∧a (2*Real.pi-x,y)=a (x,y)∧
      a (x,-y)=a (x,y)∧a (x,2*Real.pi-y)=a (x,y))
    {p:Plane}(pD:p∈Dπ):
    HasLocalRadialDistance hm.ne' ha (orbitMetricFields a) Dπ p:=by
  intro N
  let L:=‖fderiv ℝ a p‖+1
  let B:=‖fderiv ℝ (orbitD 0 a) p‖+‖fderiv ℝ (orbitD 1 a) p‖+1
  have L0:0≤L:=by dsimp [L];positivity
  have B0:0≤B:=by dsimp [B];positivity
  have G(i:OrbitSlot):ContDiff ℝ ∞ (orbitD i a):=(ha.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const
  have EL:∀ᶠ z in 𝓝 p,‖fderiv ℝ a z‖<L:=
    (ha.contDiffAt.continuousAt_fderiv (by simp)).norm.tendsto.eventually (eventually_lt_nhds (lt_add_one _))
  have EB(i:OrbitSlot):∀ᶠ z in 𝓝 p,‖fderiv ℝ (orbitD i a) z‖<B:=by
    have h:‖fderiv ℝ (orbitD i a) p‖<B:=by
      fin_cases i
      · change ‖fderiv ℝ (orbitD 0 a) p‖<B
        dsimp only [B];linarith only [norm_nonneg (fderiv ℝ (orbitD 1 a) p)]
      · change ‖fderiv ℝ (orbitD 1 a) p‖<B
        dsimp only [B];linarith only [norm_nonneg (fderiv ℝ (orbitD 0 a) p)]
    have c:ContinuousAt (fun q=>‖fderiv ℝ (orbitD i a) q‖) p:=((G i).contDiffAt.continuousAt_fderiv (by simp)).norm
    exact c.tendsto.eventually (eventually_lt_nhds h)
  have posLeft:∀ᶠ z in 𝓝 p,p.1≠0→0<z.1:=by
    by_cases h:p.1=0
    · exact Eventually.of_forall fun z hz=>False.elim (hz h)
    · have h':0<p.1:=lt_of_le_of_ne pD.1.1 (Ne.symm h)
      exact (continuous_fst.continuousAt.tendsto.eventually (Ioi_mem_nhds h')).mono fun _ E _=>E
  have posRight:∀ᶠ z in 𝓝 p,p.1≠Real.pi→z.1<Real.pi:=by
    by_cases h:p.1=Real.pi
    · exact Eventually.of_forall fun z hz=>False.elim (hz h)
    · have h':p.1<Real.pi:=lt_of_le_of_ne pD.1.2 h
      exact (continuous_fst.continuousAt.tendsto.eventually (Iio_mem_nhds h')).mono fun _ E _=>E
  have posBottom:∀ᶠ z in 𝓝 p,p.2≠0→0<z.2:=by
    by_cases h:p.2=0
    · exact Eventually.of_forall fun z hz=>False.elim (hz h)
    · have h':0<p.2:=lt_of_le_of_ne pD.2.1 (Ne.symm h)
      exact (continuous_snd.continuousAt.tendsto.eventually (Ioi_mem_nhds h')).mono fun _ E _=>E
  have posTop:∀ᶠ z in 𝓝 p,p.2≠Real.pi→z.2<Real.pi:=by
    by_cases h:p.2=Real.pi
    · exact Eventually.of_forall fun z hz=>False.elim (hz h)
    · have h':p.2<Real.pi:=lt_of_le_of_ne pD.2.2 h
      exact (continuous_snd.continuousAt.tendsto.eventually (Iio_mem_nhds h')).mono fun _ E _=>E
  obtain ⟨r,r0,rb⟩:=Metric.mem_nhds_iff.mp (inter_mem EL (inter_mem (EB 0) (inter_mem (EB 1)
    (inter_mem posLeft (inter_mem posRight (inter_mem posBottom posTop))))))
  let O:=ball p r
  have hc:Continuous (completionDensity (orbitMetricFields a)):=by
    rw [funext (orbitMetricFields_density a)];exact Real.continuous_exp.comp ha.continuous
  have hDom(z:Plane)(hz:z∈O):
      z∈Dπ↔∀i e b,rectangleWall p i e b→if b then e≤planeCoordinate i z else planeCoordinate i z≤e:=by
    constructor
    · intro h i e b w
      rcases w.2 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · fin_cases i
        · simpa [planeCoordinate] using h.1.1
        · simpa [planeCoordinate] using h.2.1
      · fin_cases i
        · simpa [planeCoordinate] using h.1.2
        · simpa [planeCoordinate] using h.2.2
    · intro H
      have r:=rb hz
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
      · by_cases e:p.1=0
        · simpa [planeCoordinate] using H 0 0 true ⟨by simpa [planeCoordinate] using e,Or.inl ⟨rfl,rfl⟩⟩
        · exact (r.2.2.2.1 e).le
      · by_cases e:p.1=Real.pi
        · simpa [planeCoordinate] using H 0 Real.pi false ⟨by simpa [planeCoordinate] using e,Or.inr ⟨rfl,rfl⟩⟩
        · exact (r.2.2.2.2.1 e).le
      · by_cases e:p.2=0
        · simpa [planeCoordinate] using H 1 0 true ⟨by simpa [planeCoordinate] using e,Or.inl ⟨rfl,rfl⟩⟩
        · exact (r.2.2.2.2.2.1 e).le
      · by_cases e:p.2=Real.pi
        · simpa [planeCoordinate] using H 1 Real.pi false ⟨by simpa [planeCoordinate] using e,Or.inr ⟨rfl,rfl⟩⟩
        · exact (r.2.2.2.2.2.2 e).le
  have normal(i:OrbitSlot)(e:ℝ)(b:Bool)(w:rectangleWall p i e b):
      ∀z∈O,|orbitD i a z|≤B*|planeCoordinate i z-e|:=by
    have second(z:Plane)(hz:z∈O):‖fderiv ℝ (orbitD i a) z‖≤B:=by
      fin_cases i
      · exact (rb hz).2.1.le
      · exact (rb hz).2.2.1.le
    have zero(z:Plane)(hz:z∈O):orbitD i a (coordinateProjection i p z)=0:=by
      fin_cases i
      · have pe:p.1=e:=by simpa [planeCoordinate] using w.1
        simp only [coordinateProjection,Fin.isValue,if_pos rfl]
        rw [pe]
        apply reflected_normal_derivative_zero (ha.differentiable (by simp) _)
        apply Eventually.of_forall
        intro x
        rcases w.2 with ⟨rfl,_⟩|⟨rfl,_⟩
        · simpa using (even x z.2).1.symm
        · exact (even x z.2).2.1.symm
      · have pe:p.2=e:=by simpa [planeCoordinate] using w.1
        simp only [coordinateProjection,Fin.isValue,one_ne_zero,if_false]
        rw [pe]
        apply second_normal_derivative_zero (ha.differentiable (by simp) _)
        apply Eventually.of_forall
        intro y
        rcases w.2 with ⟨rfl,_⟩|⟨rfl,_⟩
        · simpa using (even z.1 y).2.2.1.symm
        · exact (even z.1 y).2.2.2.symm
    intro z hz
    have H:=coordinate_derivative_bound ha i r0 zero second z hz
    rwa [w.1] at H
  have H:=N.exact_walled_normal_distance_near hm
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc) hc.continuousOn
    isOpen_ball (mem_ball_self r0) pD (fun _ _=>by norm_num [orbitMetricFields])
    (fun z _=>by rw [orbitMetricFields_k]) L0 B0 (rectangleWall p) hDom (fun z hz=>(rb hz).1.le) normal
  filter_upwards [H] with q ⟨qO,qT,arc,dist⟩
  exact ⟨qO.2,qT,fun t ht=>(arc t ht).2,dist⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
