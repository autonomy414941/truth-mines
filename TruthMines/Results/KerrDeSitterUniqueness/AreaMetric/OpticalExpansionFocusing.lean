module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WavefrontTurning
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.OpticalFocusing
import Mathlib.Tactic

/-! # Local optical focusing for the actual area speed

The expansion is a scalar on the parameter strip, independent of any
choice of angle. A local inverse gives an angle only for the proof;
the Einstein-derived focusing inequality gives its time derivative.
This is the pointwise form used for the compact meridian comparison. -/
@[expose] public noncomputable section
open Bundle Set Filter
open scoped Topology ContDiff Manifold Matrix BigOperators
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
open Comparison Bochner
local notation "Plane" => (ℝ × ℝ)
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)

def squaredMeridianSpeed (μ:ℝ)(F:Fields)(φ:Plane→Plane)(z:Plane):ℝ:=
  areaMetric μ F (φ z) (planeD 0 φ z) (planeD 0 φ z)

def meridianOpticalExpansion (μ:ℝ)(F:Fields)(φ:Plane→Plane)(z:Plane):ℝ:=
  orbitD 1 (squaredMeridianSpeed μ F φ) z /
    (2*(orbitRadius F (φ z))^2*squaredMeridianSpeed μ F φ z)

theorem metric_pair_comparison (μ:ℝ)(F:Fields)(p v w:Plane):
    areaMetric μ F p v w=conformalAreaPair μ F.k p v w := by
  simp [areaMetric,areaScale,conformalAreaPair,smul_eq_mul]

theorem optical_pair_comparison {μ:ℝ}{F:Fields}{p:Plane}
    (ρ0:0<orbitRadius F p)(v w:Plane):
    areaMetric μ F p v w=(orbitRadius F p)^2*
      conformalAreaPair μ (fun q=>F.k q-Real.log (orbitRadius F q)) p v w := by
  rw [metric_pair_comparison]
  simp only [conformalAreaPair,smul_apply,smul_eq_mul]
  rw [show 2*(F.k p-Real.log (orbitRadius F p))=
    2*F.k p+(-2)*Real.log (orbitRadius F p) by ring,Real.exp_add,
    show (-2:ℝ)*Real.log (orbitRadius F p)= -(Real.log (orbitRadius F p)+Real.log (orbitRadius F p)) by ring,
    Real.exp_neg,Real.exp_add,Real.exp_log ρ0]
  field_simp [ρ0.ne']

private theorem deriv_orbit_regular {f:Plane→ℝ}{p:Plane}
    (hf:ContDiffAt ℝ 2 f p)(i:OrbitSlot):DifferentiableAt ℝ (orbitD i f) p:=by
  unfold orbitD
  exact ((hf.fderiv_right (m:=1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)

private theorem kappa_differentiable {μ:ℝ}{k θ:Plane→ℝ}{p:Plane}
    (hk:ContDiffAt ℝ 2 k p)(hθ:ContDiffAt ℝ 2 θ p):
    DifferentiableAt ℝ (fun q=>frameD (normalFrame μ k θ) k q-
      frameD (tangentFrame μ k θ) θ q) p:=by
  have dK:=hk.differentiableAt (by norm_num)
  have dθ:=hθ.differentiableAt (by norm_num)
  unfold frameD
  exact (((frame_component_differentiable μ dK dθ 0).2.mul (deriv_orbit_regular hk 0)).add
    ((frame_component_differentiable μ dK dθ 1).2.mul (deriv_orbit_regular hk 1))).sub
    (((frame_component_differentiable μ dK dθ 0).1.mul (deriv_orbit_regular hθ 0)).add
      ((frame_component_differentiable μ dK dθ 1).1.mul (deriv_orbit_regular hθ 1)))

private theorem comp_time_direction {f:Plane→ℝ}{φ:Plane→Plane}{z:Plane}
    (hf:DifferentiableAt ℝ f (φ z))(hφ:DifferentiableAt ℝ φ z):
    orbitD 1 (fun x=>f (φ x)) z=directional (planeD 1 φ z) f (φ z):=by
  unfold orbitD directional
  rw [planeD_eq_fderiv 1 hφ]
  rw [show fderiv ℝ (fun x=>f (φ x)) z=(fderiv ℝ f (φ z)).comp (fderiv ℝ φ z)
    from (hf.hasFDerivAt.comp z hφ.hasFDerivAt).fderiv,ContinuousLinearMap.comp_apply]

theorem squared_speed_positive {μ:ℝ}(hm:μ≠0){F:Fields}{φ:Plane→Plane}{z:Plane}
    (regular:planeD 0 φ z≠0):0<squaredMeridianSpeed μ F φ z:=by
  unfold squaredMeridianSpeed
  rw [metric_pair_comparison]
  exact conformalAreaPair_positive hm F.k (φ z) _ regular

variable {X : Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]
theorem actual_expansion_focusing {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀ : X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{p:X}{F:Fields}{shift:Plane→ℝ}
    {Ω:Set Plane}{μ Λ:ℝ}(hm:0<μ)
    (P:CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ)
    (S:F.Solves μ Λ Ω)(shiftEq:F.IsShift μ shift Ω)
    {φ:Plane→Plane}{z:Plane}(point:φ z=proj (c p))(reg:ContDiffAt ℝ 3 φ z)
    (regular:planeD 0 φ z≠0)
    (unit:∀ᶠ w in 𝓝 z,conformalAreaPair μ (fun q=>F.k q-Real.log (orbitRadius F q))
      (φ w) (planeD 1 φ w) (planeD 1 φ w)=1)
    (orth:∀ᶠ w in 𝓝 z,conformalAreaPair μ (fun q=>F.k q-Real.log (orbitRadius F q))
      (φ w) (planeD 0 φ w) (planeD 1 φ w)=0)
    (geo:∀ᶠ w in 𝓝 z,planeD 1 (planeD 1 φ) w=
      conformalAcceleration μ (fun q=>F.k q-Real.log (orbitRadius F q)) (φ w) (planeD 1 φ w)):
    DifferentiableAt ℝ (meridianOpticalExpansion μ F φ) z ∧
      orbitD 1 (meridianOpticalExpansion μ F φ) z≤0 := by
  let q:=φ z
  let ρ:=orbitRadius F
  let l:=fun x=>Real.log (ρ x)
  let E:=squaredMeridianSpeed μ F φ
  have qo:q∈Ω:=by dsimp [q];rw [point];exact P.interior
  have ⟨u,v⟩:=S.positive _ qo
  have k:ContDiffAt ℝ 2 F.k q:=
    (S.Areg.contDiffAt (P.regular.isOpen.mem_nhds qo)).add
      ((S.Vreg.contDiffAt (P.regular.isOpen.mem_nhds qo)).log v.ne')
  have r:ContDiffAt ℝ 2 ρ q:=
    (S.Ureg.contDiffAt (P.regular.isOpen.mem_nhds qo)).mul
      (S.Vreg.contDiffAt (P.regular.isOpen.mem_nhds qo))
  have r0:0<ρ q:=mul_pos u v
  have hs:ContDiffAt ℝ 2 l q:=r.log r0.ne'
  obtain ⟨θ,θs,velocity,turn⟩:=wavefront_geodesic_angle hm.ne' reg k hs regular unit orth.self_of_nhds geo
  let N:=normalFrame μ F.k θ
  let T:=tangentFrame μ F.k θ
  let κ:=fun x=>frameD N F.k x-frameD T θ x
  have rpos:∀ᶠ w in 𝓝 z,0<ρ (φ w):=
    (r.continuousAt.comp reg.continuousAt).eventually (eventually_gt_nhds r0)
  have vel:planeD 1 φ=ᶠ[𝓝 z] fun w=>ρ (φ w)•framePlane (N (φ w)):=by
    filter_upwards [velocity,rpos] with w h hr
    exact h.trans (by dsimp [l];rw [Real.exp_log hr])
  have nz:∀ᶠ w in 𝓝 z,planeD 0 φ w≠0:=
    (planeD_regular (reg.of_le (by norm_num)) 0).continuousAt.eventually (eventually_ne_nhds regular)
  have expEq:meridianOpticalExpansion μ F φ=ᶠ[𝓝 z] fun w=>κ (φ w)/ρ (φ w):=by
    filter_upwards [reg.eventually (by norm_num),reg.continuousAt.tendsto.eventually (k.eventually (by norm_num)),
      reg.continuousAt.tendsto.eventually (r.eventually (by norm_num)),
      reg.continuousAt.tendsto.eventually (θs.eventually (by norm_num)),vel.eventuallyEq_nhds,rpos,nz,orth]
      with w hw kw rW θw velw rp nw ort
    have H:planeD 1 φ w=ρ (φ w)•framePlane (N (φ w)):=velw.self_of_nhds
    have B:areaMetric μ F (φ w) (planeD 0 φ w) (planeD 1 φ w)=0:=by
      rw [optical_pair_comparison rp,ort,mul_zero]
    rw [H,metric_pair_comparison,map_smul,smul_eq_mul] at B
    have Q:areaMetric μ F (φ w) (planeD 0 φ w) (framePlane (N (φ w)))=0:=by
      rw [metric_pair_comparison]
      exact (mul_eq_zero.mp B).resolve_left rp.ne'
    have d:=optical_area_speed_jet hm.ne' (θ:=θ) (ρ:=ρ) (hw.of_le (by norm_num))
      (kw.differentiableAt (by norm_num)) (rW.differentiableAt (by norm_num))
      (θw.differentiableAt (by norm_num)) velw Q
    change orbitD 1 E w=2*ρ (φ w)*κ (φ w)*E w at d
    have Ep:0<E w:=squared_speed_positive hm.ne' nw
    unfold meridianOpticalExpansion
    change orbitD 1 E w / (2*(ρ (φ w))^2*E w)=_
    rw [d]
    field_simp [rp.ne',Ep.ne']
  have kd:DifferentiableAt ℝ κ q:=kappa_differentiable k θs
  have rd:=r.differentiableAt (by norm_num)
  have ri:DifferentiableAt ℝ (fun x=> (ρ x)⁻¹) q:=
    (hasDerivAt_inv (show ρ q≠0 from r0.ne')).differentiableAt.comp q rd
  have fd:DifferentiableAt ℝ (fun x=>κ x/ρ x) q:=by
    simp only [div_eq_mul_inv]
    exact kd.mul ri
  have C:=fd.comp z (reg.differentiableAt (by norm_num))
  refine ⟨C.congr_of_eventuallyEq expEq,?_⟩
  change directional (planarBasis 1) (meridianOpticalExpansion μ F φ) z≤0
  rw [directional_congr _ expEq]
  change orbitD 1 (fun w=>κ (φ w)/ρ (φ w)) z≤0
  rw [comp_time_direction fd (reg.differentiableAt (by norm_num)),vel.self_of_nhds]
  change directional (ρ q•framePlane (N q)) (fun x=>κ x/ρ x) q≤0
  have scl:directional (ρ q•framePlane (N q)) (fun x=>κ x/ρ x) q=
      ρ q*directional (framePlane (N q)) (fun x=>κ x/ρ x) q:=by
    unfold directional;rw [map_smul];rfl
  rw [scl,show (fun x=>κ x/ρ x)=(fun x=>κ x*(ρ x)⁻¹) by funext x;rw [div_eq_mul_inv],
    directional_mul_real _ kd ri,dir_chain rd (hasDerivAt_inv (show ρ q≠0 from r0.ne'))]
  have Foc:frameD N κ q-κ q*frameD N l q≤0:=by
    change frameD N κ (φ z)-κ (φ z)*frameD N l (φ z)≤0
    have Q:ContDiffAt ℝ 2 θ (proj (c p)):=by simpa only [←point] using θs
    have B:=focusing_sign hm P S shiftEq Q (by simpa only [←point] using turn)
    simpa only [←point] using B
  have Log:frameD N l q=frameD N ρ q/ρ q:=by
    rw [frameD_directional,frameD_directional]
    change directional (framePlane (N q)) (fun x=>Real.log (ρ x)) q=_
    rw [dir_chain (v:=framePlane (N q)) rd (Real.hasDerivAt_log (show ρ q≠0 from r0.ne'))]
    ring
  rw [Log,frameD_directional,frameD_directional] at Foc
  convert Foc using 1
  field_simp [show ρ q≠0 from r0.ne'];ring

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical
