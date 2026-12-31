module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.RectangularRadialCoordinates
import Mathlib.Tactic

/-! # Exact normal distances at intersections of reflected half-spaces.
All active walls are handled by the same true short geodesic, so the
normal coordinate ball stays in the original domain even at a corner. -/
@[expose] public noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "Plane" => (ℝ × ℝ)
namespace ConformalNormalChart
variable {μ:ℝ}{a:Plane→ℝ}{p:Plane}{hm:μ≠0}{ha:ContDiff ℝ ∞ a}
variable (N:ConformalNormalChart hm a ha p)

theorem exact_walled_normal_distance_near (hμ:0<μ) {F:Fields}{D O:Set Plane}
    (hD:Convex ℝ D)(hK:IsCompact D)(hF:ContinuousOn (completionDensity F) D)
    (hO:IsOpen O)(hpO:p∈O)(hpD:p∈D)
    (positive:∀z∈O∩D,0<F.axial z)(same:EqOn a F.k (O∩D))
    {L B:ℝ}(L0:0≤L)(B0:0≤B)
    (walls:OrbitSlot→ℝ→Bool→Prop)
    (domain:∀q∈O,q∈D↔∀i e side,walls i e side→if side then e≤planeCoordinate i q else planeCoordinate i q≤e)
    (derivBound:∀z∈O,‖fderiv ℝ a z‖≤L)
    (normalBound:∀i e side,walls i e side→∀z∈O,|orbitD i a z|≤B*|planeCoordinate i z-e|):
    ∀ᶠ q in 𝓝[D] p,q∈O∩D∧q∈N.exp.target∧
      (∀t∈Icc (0:ℝ) 1,N.exp (t•N.exp.symm q)∈O∩D)∧
      finiteAreaDistance μ F D p q=radialNorm μ a p (N.exp.symm q):=by
  let A:ℝ:=(μ^2+1)*(1+μ⁻¹^2)*B
  let M:=2*L+A+1
  have A0:0≤A:=by dsimp [A];positivity
  have M0:1≤M:=by dsimp only [M];linarith only [A0,L0]
  let C:=1/(4*M)
  have C0:0<C:=by dsimp [C];positivity
  have C1:C≤1:=by
    dsimp [C];exact (div_le_iff₀ (by positivity)).2 (by nlinarith only [M0])
  have weight(i:OrbitSlot): inverseCoordinateWeight μ i≤1+μ⁻¹^2:=by
    unfold inverseCoordinateWeight;split <;> linarith only [sq_nonneg μ⁻¹]
  have tiny(i:OrbitSlot):2*(2*L*C+(μ^2+1)*inverseCoordinateWeight μ i*C^2*B)<1:=by
    have Q:0≤C-C^2:=by nlinarith only [mul_nonneg C0.le (sub_nonneg.mpr C1)]
    have Q':=(mul_nonneg A0 Q)
    have CM:C*M=1/4:=by dsimp [C];field_simp [(show M≠0 by positivity)]
    dsimp only [M] at CM
    have T:((μ^2+1)*inverseCoordinateWeight μ i*C^2*B)≤A*C^2:=by
      have H:=mul_le_mul_of_nonneg_left (weight i) (by positivity:0≤μ^2+1)
      have E:=mul_le_mul_of_nonneg_right H (mul_nonneg (sq_nonneg C) B0)
      unfold A;nlinarith only [E]
    nlinarith only [Q',CM,C0,T]
  obtain ⟨r,r0,vel⟩:=N.small_radial_velocity C0
  obtain ⟨R,hR,h⟩:=N.exact_radial_distance_relative hμ hD hK hF hO hpO hpD positive same
  have zS:(0:Plane)∈N.exp.source:=by rw [N.source];exact mem_ball_self N.positive
  have pT:p∈N.exp.target:=Eq.mp (congrArg (fun x=>x∈N.exp.target) N.base) (N.exp.map_source zS)
  have log0:N.exp.symm p=0:=(congrArg N.exp.symm N.base.symm).trans (N.exp.left_inv zS)
  have hlog:ContinuousAt N.exp.symm p:=N.exp.continuousAt_symm pT
  have H1:∀ᶠ q in 𝓝[D] p,‖N.exp.symm q‖<r:=
    (hlog.norm.tendsto.eventually (eventually_lt_nhds (by rwa [log0,norm_zero]))).filter_mono nhdsWithin_le_nhds
  have cf:ContinuousAt (fun q=>radialNorm μ a p (N.exp.symm q)) p:=
    (((conformalAreaPair μ a p).continuous.continuousAt.comp hlog).clm_apply hlog).sqrt
  have h0:radialNorm μ a p (N.exp.symm p)=0:=by rw [log0];simp [radialNorm]
  have H2:∀ᶠ q in 𝓝[D] p,radialNorm μ a p (N.exp.symm q)<R:=
    (cf.tendsto.eventually (eventually_lt_nhds (by rwa [h0]))).filter_mono nhdsWithin_le_nhds
  have H3:∀ᶠ q in 𝓝[D] p,q∈O∩D:=
    inter_mem (Filter.Eventually.filter_mono nhdsWithin_le_nhds (hO.mem_nhds hpO : ∀ᶠ z in 𝓝 p,z∈O)) self_mem_nhdsWithin
  have H4:∀ᶠ q in 𝓝[D] p,q∈N.exp.target:=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (N.exp.open_target.mem_nhds pT : ∀ᶠ z in 𝓝 p,z∈N.exp.target)
  filter_upwards [H1,H2,H3,H4] with q qr qR qOD qT
  let v:=N.exp.symm q
  obtain ⟨vS,v2,V⟩:=vel v qr
  obtain ⟨path,dist⟩:=h v vS qR.le
  have qeq:N.exp v=q:=N.exp.right_inv qT
  have side(i:OrbitSlot)(e:ℝ)(b:Bool)(w:walls i e b):∀t∈Icc (0:ℝ) 1,
      if b then e≤planeCoordinate i (N.exp (t•v)) else planeCoordinate i (N.exp (t•v))≤e:=
    N.radial_arc_coordinate_halfspace vS v2 i L0 B0 C0.le ((domain p hpO).1 hpD i e b w)
      (qeq.symm ▸ (domain q qOD.1).1 qOD.2 i e b w) (tiny i)
      (fun t ht=>derivBound _ (path t ht)) (fun t ht=>normalBound i e b w _ (path t ht)) V
  have pD(t:ℝ)(ht:t∈Icc 0 1):N.exp (t•v)∈D:=
    (domain _ (path t ht)).2 fun i e b w=>side i e b w t ht
  exact ⟨qOD,qT,fun t ht=>⟨path t ht,pD t ht⟩,by simpa only [qeq] using dist pD⟩

end ConformalNormalChart
end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
