module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.EndpointSupportTrace
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ChengYauBarrier
import Mathlib.Tactic

/-! # The actual conformal distance support in dimension three.

The radial Ricci inequality and the exact horizontal Hessian trace imply
the weighted Laplacian bound for the true squared-distance upper support.
No differentientiability of the distance itself at a cut point is assumed. -/
@[expose] public noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Topology ContDiff Manifold Interval Matrix BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Optical Bochner
local notation "Plane" => (ℝ × ℝ)
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X:Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

theorem native_weighted_endpoint_support {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{F:Fields}{shift:Plane→ℝ}
    {Ω K:Set Plane}{μ Λ r:ℝ}(hm:0<μ)(hΛ:0≤Λ)(hr:0<r)(Oo:IsOpen Ω)(sub:Ω⊆K)
    (S:F.Solves μ Λ Ω)(shiftEq:F.IsShift μ shift Ω)
    (every:∀z∈Ω,∃p:X,proj (c p)=z∧Nonempty
      (CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ))
    (hF:ContinuousOn (completionDensity F) K)(hk:ContDiffOn ℝ ∞ F.k Ω)
    {q:ℝ→Plane}{J:Set ℝ}(Jo:IsOpen J)(inc:Icc 0 r⊆J)
    (qs:ContDiffOn ℝ ∞ q J)(img:MapsTo q (Icc 0 r) Ω)
    (unit:∀t∈Icc 0 r,areaMetric μ F (q t) (deriv q t) (deriv q t)=1)
    (acc:∀t∈Icc 0 r,HasDerivAt (deriv q) (conformalAcceleration μ F.k (q t) (deriv q t)) t)
    (minim:finiteAreaDistance μ F K (q 0) (q r)=r):
    let U:=endpointEnergySupport μ F q (deriv q) r
    U (q r)=r^2 ∧ ContDiffAt ℝ 2 U (q r) ∧
      (∀ᶠ z in 𝓝 (q r),(finiteAreaDistance μ F K (q 0) z)^2≤U z) ∧
      drift μ (orbitRadius F) U (q r)/areaScale F (q r)≤6 ∧
      conformalDot μ U U (q r)/areaScale F (q r)=4*r^2 := by
  let U:=endpointEnergySupport μ F q (deriv q) r
  let T:=deriv q
  let N:=fun t=>rotateTangent μ (T t)
  let ρ:=orbitRadius F
  let endp:r∈Icc 0 r:=⟨hr.le,le_rfl⟩
  have kd(t:ℝ)(ht:t∈Icc 0 r):ContDiffAt ℝ ∞ F.k (q t):=hk.contDiffAt (Oo.mem_nhds (img ht))
  have QT(t:ℝ)(ht:t∈Icc 0 r):ContDiffAt ℝ ∞ q t:=qs.contDiffAt (Jo.mem_nhds (inc ht))
  obtain ⟨us,d1,d2,trace,grad⟩:=endpoint_support_trace hm.ne' Oo hk Jo hr inc qs img unit acc
  obtain ⟨value,upper⟩:=endpointEnergySupport_upper hm.ne' hF Oo sub (fun z hz=>(S.positive z hz).2) Jo hr inc qs
    (qs.deriv_of_isOpen Jo (by simp)) img (fun t _=>rfl) unit minim
  have A:ContinuousOn (fun t=>t^2*gaussianCurvature μ F (q t)) (Icc 0 r):=
    (continuous_id.continuousOn.pow 2).mul (fun t ht=>
      ((gaussian_curvature_continuousAt (kd t ht)).comp (QT t ht).continuousAt).continuousWithinAt)
  have int:IntegrableOn (fun t=>t^2*gaussianCurvature μ F (q t)) (Icc 0 r):=
    A.integrableOn_compact isCompact_Icc
  have cmap:∀t∈Icc 0 r,∃p:X,proj (c p)=q t∧Nonempty
      (CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ):=
    fun t ht=>every _ (img ht)
  let points:=fun t:ℝ=>if ht:t∈Icc 0 r then (cmap t ht).choose else (cmap r endp).choose
  have cp(t:ℝ)(ht:t∈Icc 0 r):proj (c (points t))=q t:=by
    simp only [points,dif_pos ht]
    exact (cmap t ht).choose_spec.1
  have P(t:ℝ)(ht:t∈Icc 0 r):CircularEinsteinPoint g D c (points t)
      (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ:=by
    simp only [points,dif_pos ht]
    exact (cmap t ht).choose_spec.2.some
  let x:=fun t=>(q t).1
  let y:=fun t=>(q t).2
  let a:=fun t=>(T t).1
  let b:=fun t=>(T t).2
  have dQ(t:ℝ)(ht:t∈Icc 0 r):HasDerivAt q (T t) t:=((QT t ht).differentiableAt (by simp)).hasDerivAt
  have dT(t:ℝ)(ht:t∈Icc 0 r):HasDerivAt T (geoAcceleration μ F (q t) (a t) (b t) 0,
      geoAcceleration μ F (q t) (a t) (b t) 1) t:=by
    rw [geoAcceleration_frame hm.ne' ((kd t ht).differentiableAt (by simp)),←conformal_acceleration_frame hm.ne']
    exact acc t ht
  have B:=geodesic_weighted_index_bound hm hΛ hr P cp S shiftEq (x:=x) (z:=y) (a:=a) (b:=b) unit
    (fun t ht=>(dQ t ht).fst) (fun t ht=>(dQ t ht).snd)
    (fun t ht=>(dT t ht).fst) (fun t ht=>(dT t ht).snd) int trace.le
  have dot:=direction_metric_dot hm.ne' (unit r endp) ρ U
  rw [d1,d2,mul_zero,add_zero,directional_components] at dot
  refine ⟨value.trans (by rw [minim]),us,upper,?_,grad⟩
  unfold drift
  rw [add_div]
  change areaLap μ F U (q r)+conformalDot μ ρ U (q r)/ρ (q r)/areaScale F (q r)≤6
  rw [div_right_comm,←dot]
  convert B using 1
  simp only [scalarSpeed,a,b,T,curvePoint,x,y]
  ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
