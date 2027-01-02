module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OrbitSigmaHessian
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.H2MinimizingGeodesic
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeWarpedIndex
import Mathlib.Tactic

/-! # Weighted Ricci along the actual orbit minimizing geodesic -/
@[expose] public noncomputable section
open Bundle Set Filter
open scoped Topology ContDiff Manifold Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
open Optical
local notation "Plane" => (ℝ × ℝ)
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X:Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

theorem orbitMetric_einstein_curvature {μ Λ:ℝ}{F:Fields}{Ω:Set Plane}
    (S:F.Solves μ Λ Ω){p:Plane}(hp:p∈Ω):
    gaussianCurvature μ (orbitMetricFields F.conformal) p=Λ/3-orbitRealWeyl μ Λ F p:=by
  have E:=S.equationA p hp
  unfold conformalEqA at E
  have L:conformalLaplacian μ F.conformal p=
      conformalDot μ F.lapse F.axial p/(F.lapse p*F.axial p)+rotationSq μ F p/4:=by
    calc _=conformalDot μ F.lapse F.axial p/(F.lapse p*F.axial p)+conformalDot μ F.twist F.twist p/(4*F.axial p^4):=by linarith only [E]
         _=_:=by unfold rotationSq;ring
  unfold gaussianCurvature areaLap areaScale orbitRealWeyl
  rw [orbitMetricFields_k,L,show (-2:ℝ)*F.conformal p=-(2*F.conformal p) by ring,Real.exp_neg]
  ring

theorem starRotation_unit_sq {μ:ℝ}(hm:μ≠0){F:Fields}{p T:Plane}(v:0<F.axial p)
    (unit:areaMetric μ (orbitMetricFields F.conformal) p T T=1):
    (T.1*starRotation μ F.axial F.twist p 0+T.2*starRotation μ F.axial F.twist p 1)^2
      ≤rotationSq μ F p/Real.exp (2*F.conformal p):=by
  have H:=direction_metric_dot hm unit F.twist F.twist
  rw [←sq,←sq,directional_components,directional_components] at H
  have Q0:((rotateTangent μ T).1*orbitD 0 F.twist p+(rotateTangent μ T).2*orbitD 1 F.twist p)^2≤
      conformalDot μ F.twist F.twist p/areaScale (orbitMetricFields F.conformal) p:=by nlinarith only [H,sq_nonneg (T.1*orbitD 0 F.twist p+T.2*orbitD 1 F.twist p)]
  have Q:=div_le_div_of_nonneg_right Q0 (show 0≤(F.axial p)^4 by positivity)
  unfold areaScale at Q
  rw [orbitMetricFields_k] at Q
  have E:(T.1*starRotation μ F.axial F.twist p 0+T.2*starRotation μ F.axial F.twist p 1)^2=
      (-(T.2/μ)*orbitD 0 F.twist p+μ*T.1*orbitD 1 F.twist p)^2/(F.axial p)^4:=by
    simp [starRotation]
    field_simp [hm,v.ne'];ring
  rw [E,rotationSq]
  simpa only [rotateTangent,neg_div] using Q.trans (le_of_eq (by ring))

theorem orbit_curve_scalar_jets {μ:ℝ}(hm:μ≠0){a f:Plane→ℝ}{O:Set Plane}
    (ha:ContDiff ℝ ∞ a)(hO:IsOpen O)(hf:ContDiffOn ℝ 2 f O)
    {q:ℝ→Plane}{t:ℝ}{J:Set ℝ}(Jo:IsOpen J)(qs:ContDiffOn ℝ ∞ q J)(ht:t∈J)(img:q t∈O)
    (acc:HasDerivAt (deriv q) (conformalAcceleration μ a (q t) (deriv q t)) t):
    deriv (fun s=>f (q s)) t=scalarSpeed f (q t) (deriv q t).1 (deriv q t).2∧
    deriv (deriv (fun s=>f (q s))) t=
      eval2 (fun i j=>orbitHess (conformalBase μ a) f i j (q t)) (deriv q t).1 (deriv q t).2:=by
  let F:=orbitMetricFields a
  let x:=fun s=>(q s).1;let z:=fun s=>(q s).2
  let u:=fun s=>(deriv q s).1;let v:=fun s=>(deriv q s).2
  have hq:=qs.contDiffAt (Jo.mem_nhds ht)
  have dq:= (hq.differentiableAt (by simp)).hasDerivAt
  have Q:HasDerivAt (deriv q) (geoAcceleration μ F (q t) (u t) (v t) 0,
      geoAcceleration μ F (q t) (u t) (v t) 1) t:=by
    change HasDerivAt (deriv q) (geoAcceleration μ F (q t) (deriv q t).1 (deriv q t).2 0,
      geoAcceleration μ F (q t) (deriv q t).1 (deriv q t).2 1) t
    rw [geoAcceleration_frame hm (by rw [orbitMetricFields_k];exact ha.contDiffAt.differentiableAt (by simp)),
      ←conformal_acceleration_frame hm,orbitMetricFields_k]
    exact acc
  have E:=hessian_along_geodesic (μ:=μ) (F:=F) (f:=f) (x:=x) (z:=z) (a:=u) (b:=v) (s:=t)
      (hf.contDiffAt (hO.mem_nhds img)) dq.fst dq.snd Q.fst Q.snd
  have O':∀ᶠ s in 𝓝 t,q s∈O:=hq.continuousAt.tendsto.eventually (hO.mem_nhds img)
  have first(s:ℝ)(hq':ContDiffAt ℝ ∞ q s)(hs:q s∈O):
      deriv (fun w=>f (q w)) s=scalarSpeed f (q s) (deriv q s).1 (deriv q s).2:=by
    have H:=((hf.contDiffAt (hO.mem_nhds hs)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s
      (hq'.differentiableAt (by simp)).hasDerivAt
    change HasDerivAt (fun w=>f (q w)) (directional (deriv q s) f (q s)) s at H
    rw [directional_components] at H
    exact H.deriv
  have congr':deriv (fun w=>f (q w))=ᶠ[𝓝 t] fun s=>scalarSpeed f (curvePoint x z s) (u s) (v s):=by
    filter_upwards [O',Jo.mem_nhds ht] with s hs hr
    exact first s (qs.contDiffAt (Jo.mem_nhds hr)) hs
  have H:HasDerivAt (deriv (fun w=>f (q w)))
      (eval2 (fun i j=>orbitHess (conformalBase μ F.k) f i j (q t)) (deriv q t).1 (deriv q t).2) t:=
    E.congr_of_eventuallyEq congr'
  rw [orbitMetricFields_k] at H
  exact ⟨first t hq img,H.deriv⟩

theorem native_orbit_sigma_jets {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀:X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{p:X}{F:Fields}{shift:Plane→ℝ}{Ω:Set Plane}
    {μ Λ C:ℝ}(hm:0<μ)(ha:ContDiff ℝ ∞ F.conformal)
    (P:CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ)
    (S:F.Solves μ Λ Ω)(twist:F.IsShift μ shift Ω)
    {q:ℝ→Plane}{t:ℝ}{J:Set ℝ}(hp:q t=proj (c p))(Jo:IsOpen J)(qs:ContDiffOn ℝ ∞ q J)(ht:t∈J)
    (unit:areaMetric μ (orbitMetricFields F.conformal) (q t) (deriv q t) (deriv q t)=1)
    (acc:HasDerivAt (deriv q) (conformalAcceleration μ F.conformal (q t) (deriv q t)) t):
    let σ:=fun s=>orbitSigma F C (q s)
    let z:=q t;let T:=deriv q t
    deriv (deriv σ) t=
      2*Λ/3+orbitRealWeyl μ Λ F z-
      (T.1*starRotation μ F.axial F.twist z 0+T.2*starRotation μ F.axial F.twist z 1)^2/2+
      (deriv σ t)^2/2+(scalarSpeed (orbitLogRatio F) z T.1 T.2)^2/2:=by
  let σ:=fun s=>orbitSigma F C (q s)
  let z:=q t;let T:=deriv q t
  have O:=P.regular.isOpen
  have hσ:ContDiffOn ℝ 2 (orbitSigma F C) Ω:=by
    unfold orbitSigma
    exact (contDiffOn_const.sub (S.Ureg.log (fun q hq=>(S.positive q hq).1.ne'))).sub
      (S.Vreg.log (fun q hq=>(S.positive q hq).2.ne'))
  have Qp:q t∈Ω:=by rw [hp];exact P.interior
  have G:=orbit_curve_scalar_jets hm.ne' ha O hσ Jo qs ht Qp acc
  have H(i j:OrbitSlot):orbitHess (conformalBase μ F.conformal) (orbitSigma F C) i j z=
      (2*Λ/3+orbitRealWeyl μ Λ F z)*conformalBase μ F.conformal z j i-
      starRotation μ F.axial F.twist z i*starRotation μ F.axial F.twist z j/2+
      (orbitD i (orbitSigma F C) z*orbitD j (orbitSigma F C) z)/2+
      (orbitD i (orbitLogRatio F) z*orbitD j (orbitLogRatio F) z)/2:=by
    unfold z;rw [hp];exact native_orbit_sigma_hessian hm C P S twist i j
  change deriv (deriv σ) t=_
  rw [G.2,G.1]
  simp only [eval2,Fin.sum_univ_two,coords,Matrix.cons_val_zero,Matrix.cons_val_one]
  change (_*_*orbitHess _ _ 0 0 z+_*_*orbitHess _ _ 0 1 z)+
    (_*_*orbitHess _ _ 1 0 z+_*_*orbitHess _ _ 1 1 z)=_
  rw [H 0 0,H 0 1,H 1 0,H 1 1]
  simp [conformalBase_entry,flatBaseEntry,scalarSpeed]
  unfold areaMetric areaScale at unit
  rw [orbitMetricFields_k] at unit
  have U:=congrArg (fun x:ℝ=>(2*Λ/3+orbitRealWeyl μ Λ F z)*x) unit
  dsimp only [z,T] at *
  nlinarith only [U]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
