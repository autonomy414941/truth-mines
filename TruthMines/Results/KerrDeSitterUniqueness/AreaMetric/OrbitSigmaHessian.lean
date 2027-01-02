module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AreaRicci
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.SlowRotationGapConstants
import Mathlib.Tactic

/-! # Actual orbit-metric Hessian of the negative log density.
This is the tensor behind the weighted dimension-four Ricci and Duhamel
comparisons. The scalar Gauss equation gives the real Coulomb Weyl value,
without assuming a sign or a gradient estimate for it. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Set Filter
open scoped Topology ContDiff Manifold Matrix
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
local notation "I₀" => 𝓘(ℝ,SpacetimeModel)
variable {X:Type*} [TopologicalSpace X] [ChartedSpace SpacetimeModel X] [IsManifold I₀ ∞ X]

def orbitSigma (F:Fields)(C:ℝ)(q:OrbitPlane):ℝ:=
  C-Real.log (F.lapse q)-Real.log (F.axial q)

def orbitLogRatio (F:Fields)(q:OrbitPlane):ℝ:=Real.log (F.axial q)-Real.log (F.lapse q)

/-- The real Weyl scalar expressed without divisions by that scalar.
It is the normalized Gauss curvature defect Λ/3−K of the actual orbit
metric on the reduced vacuum field equations. -/
def orbitRealWeyl (μ Λ:ℝ)(F:Fields)(q:OrbitPlane):ℝ:=
  Λ/3 + Real.exp (-2*F.conformal q)*
    (conformalDot μ F.lapse F.axial q/(F.lapse q*F.axial q)+rotationSq μ F q/4)

theorem orbitSigma_rate {F:Fields}{p:OrbitPlane}(C:ℝ)
    (U:DifferentiableAt ℝ F.lapse p)(V:DifferentiableAt ℝ F.axial p)
    (u:0<F.lapse p)(v:0<F.axial p)(i:OrbitSlot):
    orbitD i (orbitSigma F C) p= -orbitD i F.lapse p/F.lapse p-orbitD i F.axial p/F.axial p:=by
  have A:orbitD i (fun z=>Real.log (F.lapse z)) p=(F.lapse p)⁻¹*orbitD i F.lapse p:=dir_chain U (Real.hasDerivAt_log u.ne')
  have B:orbitD i (fun z=>Real.log (F.axial z)) p=(F.axial p)⁻¹*orbitD i F.axial p:=dir_chain V (Real.hasDerivAt_log v.ne')
  have du:=U.log u.ne';have dv:=V.log v.ne'
  have d₁:orbitD i (fun q=>C-Real.log (F.lapse q)) p= -orbitD i (fun q=>Real.log (F.lapse q)) p:=by
    have der:HasDerivAt (fun t:ℝ=>C-t) (-1) (Real.log (F.lapse p)):=by
      simpa using (hasDerivAt_id _).const_sub C
    simpa only [orbitD,directional,neg_one_mul] using dir_chain (v:=planarBasis i) du der
  unfold orbitSigma
  have eq:orbitD i (fun q=> C-Real.log (F.lapse q)-Real.log (F.axial q)) p=
      orbitD i (fun q=>C-Real.log (F.lapse q)) p-orbitD i (fun q=>Real.log (F.axial q)) p:=by
    unfold orbitD
    have h:DifferentiableAt ℝ (fun q=>C-Real.log (F.lapse q)) p:=(differentiableAt_const C).sub du
    change (fderiv ℝ ((fun q=>C-Real.log (F.lapse q))-(fun q=>Real.log (F.axial q))) p) (planarBasis i)=_
    rw [fderiv_sub h dv,ContinuousLinearMap.sub_apply]
  rw [eq,d₁,A,B];ring

theorem orbitLogRatio_rate {F:Fields}{p:OrbitPlane}
    (U:DifferentiableAt ℝ F.lapse p)(V:DifferentiableAt ℝ F.axial p)
    (u:0<F.lapse p)(v:0<F.axial p)(i:OrbitSlot):
    orbitD i (orbitLogRatio F) p=orbitD i F.axial p/F.axial p-orbitD i F.lapse p/F.lapse p:=by
  have A:orbitD i (fun z=>Real.log (F.lapse z)) p=(F.lapse p)⁻¹*orbitD i F.lapse p:=dir_chain U (Real.hasDerivAt_log u.ne')
  have B:orbitD i (fun z=>Real.log (F.axial z)) p=(F.axial p)⁻¹*orbitD i F.axial p:=dir_chain V (Real.hasDerivAt_log v.ne')
  unfold orbitLogRatio
  have eq:orbitD i (fun z=>Real.log (F.axial z)-Real.log (F.lapse z)) p=
      orbitD i (fun z=>Real.log (F.axial z)) p-orbitD i (fun z=>Real.log (F.lapse z)) p:=by
    unfold orbitD
    change (fderiv ℝ ((fun q=>Real.log (F.axial q))-(fun q=>Real.log (F.lapse q))) p) (planarBasis i)=_
    rw [fderiv_sub (V.log v.ne') (U.log u.ne'),ContinuousLinearMap.sub_apply]
  rw [eq,A,B];ring

theorem sigma_hessian_actual {F:Fields}{p:OrbitPlane}{Ω:Set OrbitPlane}
    (O:IsOpen Ω){μ Λ:ℝ}(S:F.Solves μ Λ Ω)(hp:p∈Ω)(C:ℝ)(i j:OrbitSlot):
    orbitHess (conformalBase μ F.conformal) (orbitSigma F C) i j p=
      -orbitHess (conformalBase μ F.conformal) F.lapse i j p/F.lapse p-
      orbitHess (conformalBase μ F.conformal) F.axial i j p/F.axial p+
      orbitD i F.lapse p*orbitD j F.lapse p/(F.lapse p)^2+
      orbitD i F.axial p*orbitD j F.axial p/(F.axial p)^2:=by
  have N:=O.mem_nhds hp
  have U:=S.Ureg.contDiffAt N;have V:=S.Vreg.contDiffAt N
  obtain ⟨u,v⟩:=S.positive _ hp
  have E:orbitD j (orbitSigma F C)=ᶠ[𝓝 p] fun q=> -(orbitD j F.lapse q/F.lapse q)-(orbitD j F.axial q/F.axial q):=by
    filter_upwards [N] with q hq
    obtain ⟨u',v'⟩:=S.positive q hq
    have H:=orbitSigma_rate C (S.Ureg.contDiffAt (O.mem_nhds hq) |>.differentiableAt (by norm_num))
      (S.Vreg.contDiffAt (O.mem_nhds hq) |>.differentiableAt (by norm_num)) u' v' j
    rw [H];ring
  have Uj:DifferentiableAt ℝ (orbitD j F.lapse) p:=(directional_contDiffAt (n:=1) (planarBasis j) U).differentiableAt (by norm_num)
  have Vj:DifferentiableAt ℝ (orbitD j F.axial) p:=(directional_contDiffAt (n:=1) (planarBasis j) V).differentiableAt (by norm_num)
  have dqU:DifferentiableAt ℝ (fun q=>orbitD j F.lapse q/F.lapse q) p:=by
    simp only [div_eq_mul_inv]
    change DifferentiableAt ℝ (orbitD j F.lapse * F.lapse⁻¹) p
    exact Uj.mul ((U.differentiableAt (by norm_num)).inv u.ne')
  have dqV:DifferentiableAt ℝ (fun q=>orbitD j F.axial q/F.axial q) p:=by
    simp only [div_eq_mul_inv]
    change DifferentiableAt ℝ (orbitD j F.axial * F.axial⁻¹) p
    exact Vj.mul ((V.differentiableAt (by norm_num)).inv v.ne')
  have D:orbitD i (orbitD j (orbitSigma F C)) p=
      -orbitD i (fun q=>orbitD j F.lapse q/F.lapse q) p-orbitD i (fun q=>orbitD j F.axial q/F.axial q) p:=by
    rw [show orbitD i (orbitD j (orbitSigma F C)) p=orbitD i (fun q=> -(orbitD j F.lapse q/F.lapse q)-(orbitD j F.axial q/F.axial q)) p from directional_congr _ E]
    unfold orbitD
    change (fderiv ℝ (-(fun q=>orbitD j F.lapse q/F.lapse q)-(fun q=>orbitD j F.axial q/F.axial q)) p) (planarBasis i)=_
    rw [fderiv_sub dqU.neg dqV,fderiv_neg,ContinuousLinearMap.sub_apply,ContinuousLinearMap.neg_apply]
  unfold orbitHess
  rw [D,orbitD_ratio_rate U u.ne',orbitD_ratio_rate V v.ne']
  simp only [Fin.sum_univ_two,orbitSigma_rate C (U.differentiableAt (by norm_num)) (V.differentiableAt (by norm_num)) u v]
  field_simp [u.ne',v.ne'];ring

theorem native_orbit_sigma_hessian {g:PseudoRiemannianMetric I₀ X}
    {D:CovariantDerivative I₀ SpacetimeModel (TangentSpace I₀:X→Type _)}
    {c:OpenPartialHomeomorph X SpacetimeModel}{p:X}{F:Fields}{shift:OrbitPlane→ℝ}{Ω:Set OrbitPlane}
    {μ Λ:ℝ}(hm:0<μ)(C:ℝ)
    (P:CircularEinsteinPoint g D c p (conformalBase μ F.conformal) F.lapse F.axial shift Ω Λ)
    (S:F.Solves μ Λ Ω)(twist:F.IsShift μ shift Ω)(i j:OrbitSlot):
    let q:=proj (c p)
    orbitHess (conformalBase μ F.conformal) (orbitSigma F C) i j q=
      (2*Λ/3+orbitRealWeyl μ Λ F q)*conformalBase μ F.conformal q j i-
      starRotation μ F.axial F.twist q i*starRotation μ F.axial F.twist q j/2+
      (orbitD i (orbitSigma F C) q*orbitD j (orbitSigma F C) q)/2+
      (orbitD i (orbitLogRatio F) q*orbitD j (orbitLogRatio F) q)/2:=by
  let q:=proj (c p)
  have O:=P.regular.isOpen;have N:=O.mem_nhds P.interior
  have U:=S.Ureg.contDiffAt N;have V:=S.Vreg.contDiffAt N;have A:=S.Areg.contDiffAt N
  obtain ⟨u,v⟩:=S.positive _ P.interior
  have H:=horizontalEinstein_constraint P (twist_of_isShift twist P.interior) i j
  have Hσ:=sigma_hessian_actual O S P.interior C i j
  have ric:=conformal_base_ric hm.ne' A i j
  have E:=S.equationA q P.interior
  unfold conformalEqA at E
  have L:conformalLaplacian μ F.conformal q=
      conformalDot μ F.lapse F.axial q/(F.lapse q*F.axial q)+rotationSq μ F q/4:=by
    calc _=conformalDot μ F.lapse F.axial q/(F.lapse q*F.axial q)+conformalDot μ F.twist F.twist q/(4*(F.axial q)^4):=by linarith only [E]
         _=_:=by unfold rotationSq;ring
  have Hric:horizontalRic (conformalBase μ F.conformal) q i j=
      (Λ/3-orbitRealWeyl μ Λ F q)*conformalBase μ F.conformal q j i:=by
    rw [ric,L,conformalBase_entry]
    change -_*flatBaseEntry μ i j=_
    unfold orbitRealWeyl
    rw [show Real.exp (-2*F.conformal q)= (Real.exp (2*F.conformal q))⁻¹ by rw [show (-2:ℝ)*F.conformal q=-(2*F.conformal q) by ring,Real.exp_neg]]
    field_simp [(Real.exp_pos (2*F.conformal q)).ne'];ring
  dsimp only at H ⊢
  change horizontalRic (conformalBase μ F.conformal) q i j-_ -_= _ at H
  rw [Hric] at H
  rw [Hσ,orbitSigma_rate C (U.differentiableAt (by norm_num)) (V.differentiableAt (by norm_num)) u v,
    orbitSigma_rate C (U.differentiableAt (by norm_num)) (V.differentiableAt (by norm_num)) u v,
    orbitLogRatio_rate (U.differentiableAt (by norm_num)) (V.differentiableAt (by norm_num)) u v,
    orbitLogRatio_rate (U.differentiableAt (by norm_num)) (V.differentiableAt (by norm_num)) u v]
  dsimp only [q] at H ⊢
  field_simp [u.ne',v.ne'] at H ⊢
  have HH:=congrArg (fun x:ℝ=>x*F.lapse (proj (c p))*F.axial (proj (c p))) H
  nlinarith only [HH]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
