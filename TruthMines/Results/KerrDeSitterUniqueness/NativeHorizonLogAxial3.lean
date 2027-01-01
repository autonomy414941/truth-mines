/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonConductivity3D
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonDensityLift
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAxisCurrentGeometry
import Mathlib.Tactic

/-! The actual logarithmic axial radius has a nonsingular three-dimensional
weighted divergence at an open horizon. Its right hand side is the
nonpositive target source, including on the radial axis. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff RealInnerProductSpace
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def horizonAxialProfile (S:Space)(right:Bool):OrbitPlane→ℝ:=S.V∘horizonOrbit S right

theorem horizonAxialProfile_smooth (S:Space)(right:Bool):
    ContDiff ℝ ∞ (horizonAxialProfile S right):=
  (V_smooth S).comp (horizonOrbit_smooth S right)

theorem horizonAxialProfile_even (S:Space)(right:Bool)(x y:ℝ):
    horizonAxialProfile S right (-x,y)=horizonAxialProfile S right (x,y):=by
  unfold horizonAxialProfile TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  change Real.sin y*S.v₀ (horizonOrbit S right (-x,y))=Real.sin y*S.v₀ (horizonOrbit S right (x,y))
  rw [horizonOrbit_even S right S.v₀_reflected]

theorem horizonAxialProfile_pos (S:Space)(right:Bool){p:OrbitPlane}
    (hy:p.2∈Ioo (0:ℝ) Real.pi):0<horizonAxialProfile S right p:=by
  unfold horizonAxialProfile TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  change 0<Real.sin p.2*S.v₀ (horizonOrbit S right p)
  exact mul_pos (Real.sin_pos_of_pos_of_lt_pi hy.1 hy.2) (vProfile_pos S _)

def horizonLogAxialProfile (S:Space)(right:Bool):OrbitPlane→ℝ:=
  fun p=>Real.log (horizonAxialProfile S right p)

theorem horizonLogAxialProfile_smoothAt (S:Space)(right:Bool){p:OrbitPlane}
    (hy:p.2∈Ioo (0:ℝ) Real.pi):ContDiffAt ℝ ∞ (horizonLogAxialProfile S right) p:=
  (horizonAxialProfile_smooth S right).contDiffAt.log (horizonAxialProfile_pos S right hy).ne'

private theorem log_rate {f:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f p)(hn:f p≠0)(i:Fin 2):
    orbD i (fun z=>Real.log (f z)) p=orbD i f p/f p:=by
  unfold orbD
  rw [(hf.hasFDerivAt.log hn).fderiv]
  simp [div_eq_mul_inv,mul_comm]

def horizonLogAxialSource (S:Space)(T:GlobalTwist S)(right:Bool)(p:OrbitPlane):ℝ:=
  S.Λ*Real.exp (2*S.a (horizonOrbit S right p))+
    2*∑i:Fin 2,(targetB S.μ (actualTargetBackground S T) i (horizonOrbit S right p))^2

private theorem target_p_eq (S:Space)(T:GlobalTwist S):
    (actualTargetBackground S T).p=fun z=>Real.log (S.V z):=by
  change (nativeRegularFields S T).logAxial=_
  unfold RegularTrialFields.logAxial
  rw [nativeRegularFields_axial]

private theorem target_potential_eq (S:Space)(T:GlobalTwist S)(p:OrbitPlane):
    targetPotential (actualTargetBackground S T) p=S.Λ*Real.exp (2*S.a p):=by
  unfold targetPotential
  change S.Λ*Real.exp (2*((nativeRegularFields S T).conformalLogField p-
    (nativeRegularFields S T).logAxial p))=_
  unfold RegularTrialFields.conformalLogField
  congr 2
  change 2*((nativeRegularFields S T).logAxial p+S.a p-
    (nativeRegularFields S T).logAxial p)=2*S.a p
  ring

private theorem logAxial_flux (S:Space)(T:GlobalTwist S){q:OrbitPlane}(hq:q∈Exterior):
    let G:=fun i:Fin 2=>fun z=>S.U z*orbD i S.V z
    S.μ⁻¹^2*orbD 0 (G 0) q+orbD 1 (G 1) q=
      -(S.U q*S.V q)*(S.Λ*Real.exp (2*S.a q)+
        2*∑i:Fin 2,(targetB S.μ (actualTargetBackground S T) i q)^2):=by
  let A:=actualTargetBackground S T
  let G:=fun i:Fin 2=>fun z=>S.U z*orbD i S.V z
  have gs(i:Fin 2):ContDiff ℝ ∞ (G i):=(U_smooth S).mul (orbD_smooth (V_smooth S) i)
  have Ho:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have h(i:Fin 2): (fun z=>A.ρ z*d S.μ i A.p z)=ᶠ[𝓝 q]
      fun z=>(if i=0 then S.μ⁻¹ else 1)*G i z:=by
    filter_upwards [Ho.mem_nhds hq] with z hz
    have hρ:A.ρ z=S.U z*S.V z:=congrFun (nativeRegularFields_rho S T) z
    rw [hρ,show A.p=(fun z=>Real.log (S.V z)) from target_p_eq S T]
    fin_cases i
    · change S.U z*S.V z*d S.μ 0 (fun w=>Real.log (S.V w)) z=
          S.μ⁻¹*G 0 z
      rw [d0]
      change S.U z*S.V z*(S.μ⁻¹*orbD 0 (fun w=>Real.log (S.V w)) z)=_
      rw [log_rate ((V_smooth S).differentiable (by simp) z) (V_pos S hz).ne']
      dsimp [G]
      field_simp [(V_pos S hz).ne']
    · change S.U z*S.V z*d S.μ 1 (fun w=>Real.log (S.V w)) z=
          (if (1:Fin 2)=0 then S.μ⁻¹ else 1)*G 1 z
      rw [d1,ite_eq_right (by decide : (1:Fin 2)≠0),one_mul]
      change S.U z*S.V z*orbD 1 (fun w=>Real.log (S.V w)) z=_
      rw [log_rate ((V_smooth S).differentiable (by simp) z) (V_pos S hz).ne']
      dsimp [G]
      field_simp [(V_pos S hz).ne']
  have H:targetDivergence S.μ A q= -A.ρ q*(2*(∑i,(targetB S.μ A i q)^2)+targetPotential A q):=
    (actualTargetBackground_equations S T hq).2.1
  unfold targetDivergence at H
  simp only [Fin.sum_univ_two] at H
  rw [d_local_eq S.μ 0 (h 0),d_local_eq S.μ 1 (h 1)] at H
  simp only [ite_true,Fin.isValue,one_ne_zero,ite_false,one_mul] at H
  rw [d_scale S.μ 0 _ ((gs 0).differentiable (by simp) q),d0,d1,
    show A.ρ q=S.U q*S.V q from congrFun (nativeRegularFields_rho S T) q,
    show targetPotential A q=_ from target_potential_eq S T q] at H
  change S.μ⁻¹*(S.μ⁻¹*orbD 0 (G 0) q)+orbD 1 (G 1) q=
    -(S.U q*S.V q)*(2*((targetB S.μ A 0 q)^2+(targetB S.μ A 1 q)^2)+
      S.Λ*Real.exp (2*S.a q)) at H
  change S.μ⁻¹^2*orbD 0 (G 0) q+orbD 1 (G 1) q=_
  simp only [Fin.sum_univ_two]
  linear_combination H

private theorem horizonLogAxial_weighted_equation (S:Space)(T:GlobalTwist S)(right:Bool)
    {p:OrbitPlane}(hx:p.1∈Ioo 0 (S.μ*Real.pi))(hy:p.2∈Ioo (0:ℝ) Real.pi):
    let R:=horizonDensityProfile S right
    let u:=horizonLogAxialProfile S right
    orbD 0 (fun z=>z.1*R z*orbD 0 u z) p+
      orbD 1 (fun z=>z.1*R z*orbD 1 u z) p=
      -p.1*R p*horizonLogAxialSource S T right p:=by
  let R:=horizonDensityProfile S right
  let u:=horizonLogAxialProfile S right
  let q:=horizonOrbit S right p
  let G:=fun i:Fin 2=>fun z=>S.U z*orbD i S.V z
  have hq:q∈Exterior:=horizonOrbit_exterior S right hx hy
  have gs(i:Fin 2):ContDiff ℝ ∞ (G i):=(U_smooth S).mul (orbD_smooth (V_smooth S) i)
  have near:∀ᶠ z:OrbitPlane in 𝓝 p,z.2∈Ioo (0:ℝ) Real.pi:=
    (isOpen_Ioo.preimage continuous_snd).mem_nhds hy
  have E(i:Fin 2):(fun z=>z.1*R z*orbD i u z)=ᶠ[𝓝 p]
      fun z=>(if i=0 then orbitNormalScale S right else 1)*(G i∘horizonOrbit S right) z:=by
    filter_upwards [near] with z hz
    change z.1*R z*orbD i (fun w=>Real.log (horizonAxialProfile S right w)) z=_
    rw [horizonDensityProfile_radius,log_rate ((horizonAxialProfile_smooth S right).differentiable (by simp) z)
      (horizonAxialProfile_pos S right hz).ne']
    change _*(_/(S.V (horizonOrbit S right z)))=_
    rw [show orbD i (horizonAxialProfile S right) z=_ from horizonOrbitD S right i
      ((V_smooth S).differentiable (by simp) (horizonOrbit S right z))]
    unfold G
    change _=(if i=0 then orbitNormalScale S right else 1)*
      (S.U (horizonOrbit S right z)*orbD i S.V (horizonOrbit S right z))
    field_simp [show S.V (horizonOrbit S right z)≠0 from (horizonAxialProfile_pos S right hz).ne']
  have D0:orbD 0 (fun z=>z.1*R z*orbD 0 u z) p=
      orbD 0 (fun z=>orbitNormalScale S right*(G 0∘horizonOrbit S right) z) p:=by
    unfold orbD
    simpa only [ite_true] using congrArg (fun L:OrbitPlane→L[ℝ]ℝ=>L (planarBasis 0)) (E 0).fderiv_eq
  have D1:orbD 1 (fun z=>z.1*R z*orbD 1 u z) p=
      orbD 1 (G 1∘horizonOrbit S right) p:=by
    unfold orbD
    simpa only [Fin.isValue,one_ne_zero,ite_false,one_mul] using
      congrArg (fun L:OrbitPlane→L[ℝ]ℝ=>L (planarBasis 1)) (E 1).fderiv_eq
  change orbD 0 (fun z=>z.1*R z*orbD 0 u z) p+
    orbD 1 (fun z=>z.1*R z*orbD 1 u z) p=_
  rw [D0,D1,orbD_scale_local 0 _ (((gs 0).comp (horizonOrbit_smooth S right)).differentiable (by simp) p),
    horizonOrbitD S right 0 ((gs 0).differentiable (by simp) q),
    horizonOrbitD S right 1 ((gs 1).differentiable (by simp) q),
    show -p.1*horizonDensityProfile S right p=-(p.1*horizonDensityProfile S right p) by ring,
    horizonDensityProfile_radius]
  simp only [ite_true,Fin.isValue,one_ne_zero,ite_false,one_mul]
  have H:=logAxial_flux S T hq
  change S.μ⁻¹^2*orbD 0 (G 0) q+orbD 1 (G 1) q=_
    at H
  change orbitNormalScale S right*(orbitNormalScale S right*orbD 0 (G 0) q)+orbD 1 (G 1) q=
    -(S.U q*S.V q)*horizonLogAxialSource S T right p
  rw [←orbitNormalScale_sq S right] at H
  unfold horizonLogAxialSource
  linear_combination H

def horizonDensityLift3 (S:Space)(right:Bool):E₃→ℝ:=lift3 (horizonDensityProfile S right)
def horizonAxialLift3 (S:Space)(right:Bool):E₃→ℝ:=lift3 (horizonAxialProfile S right)
def horizonLogAxial3 (S:Space)(right:Bool)(z:E₃):ℝ:=Real.log (horizonAxialLift3 S right z)

theorem horizonDensityLift3_smooth (S:Space)(right:Bool):
    ContDiff ℝ ∞ (horizonDensityLift3 S right):=
  lift3_smooth (horizonDensityProfile_smooth S right) (horizonDensityProfile_even S right)

theorem horizonDensityLift3_pos (S:Space)(right:Bool){z:E₃}(hz:z∈horizonCylinder3 S):
    0<horizonDensityLift3 S right z:=
  horizonDensityProfile_pos S right ⟨norm_nonneg _,hz.1⟩ hz.2

theorem horizonAxialLift3_smooth (S:Space)(right:Bool):
    ContDiff ℝ ∞ (horizonAxialLift3 S right):=
  lift3_smooth (horizonAxialProfile_smooth S right) (horizonAxialProfile_even S right)

theorem horizonAxialLift3_pos (S:Space)(right:Bool){z:E₃}(hz:z∈horizonCylinder3 S):
    0<horizonAxialLift3 S right z:=horizonAxialProfile_pos S right hz.2

theorem horizonLogAxial3_smoothOn (S:Space)(right:Bool):
    ContDiffOn ℝ ∞ (horizonLogAxial3 S right) (horizonCylinder3 S):=
  (horizonAxialLift3_smooth S right).contDiffOn.log
    (fun _ hz=>(horizonAxialLift3_pos S right hz).ne')

private theorem horizonLogAxial_source_continuousOn (S:Space)(T:GlobalTwist S)(right:Bool):
    ContinuousOn (lift3 (horizonLogAxialSource S T right)) (horizonCylinder3 S):=by
  let Q:=fun z:E₃=>horizonOrbit S right (radialPoint z)
  have Qc:Continuous Q:=(horizonOrbit_smooth S right).continuous.comp radialPoint_continuous
  have E:EqOn (lift3 (horizonLogAxialSource S T right))
      (fun z:E₃=>S.Λ*Real.exp (2*S.a (Q z))+2*∑i:Fin 2,(nativeCurrentTwist S T i (Q z))^2)
      (horizonCylinder3 S):=by
    intro z hz
    have hp:0<S.V (Q z):=horizonAxialLift3_pos S right hz
    simp only [lift3,horizonLogAxialSource,Q]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    rw [nativeCurrentTwist_eq_target S T i hp]
  apply ContinuousOn.congr _ E
  exact ((continuous_const.mul (Real.continuous_exp.comp ((continuous_const (y:=(2:ℝ))).mul (S.a_smooth.continuous.comp Qc)))).add
    (continuous_const.mul (continuous_finsetSum _ fun i _=>((nativeCurrentTwist_smooth S T i).continuous.comp Qc).pow 2))).continuousOn

private theorem horizonLogAxial3_equation_away (S:Space)(T:GlobalTwist S)(right:Bool)
    {z:E₃}(hz:z∈horizonCylinder3 S)(ha:radialProj z≠0):
    conductivityDiv (horizonDensityLift3 S right) (horizonLogAxial3 S right) z=
      -horizonDensityLift3 S right z*lift3 (horizonLogAxialSource S T right) z:=by
  let a:=horizonDensityProfile S right
  let v:=horizonAxialProfile S right
  let u:=horizonLogAxialProfile S right
  let p:=radialPoint z
  have H:= (horizonCylinder3_mem S z).mp hz
  have hx:p.1∈Ioo 0 (S.μ*Real.pi):=⟨norm_pos_iff.mpr ha,H.1⟩
  have hy:p.2∈Ioo (0:ℝ) Real.pi:=H.2
  obtain ⟨g,gs,ge,gfac⟩:=even_normal_derivative_quotient (horizonAxialProfile_smooth S right)
    (horizonAxialProfile_even S right)
  let b:=fun q=>a q*g q/v q
  let c:=fun q=>a q*orbD 1 v q/v q
  have as:=horizonDensityProfile_smooth S right
  have vs:=horizonAxialProfile_smooth S right
  have bs:ContDiffAt ℝ ∞ b p:=(as.mul gs).contDiffAt.div vs.contDiffAt (horizonAxialProfile_pos S right hy).ne'
  have cs:ContDiffAt ℝ ∞ c p:=(as.mul (orbD_smooth vs 1)).contDiffAt.div vs.contDiffAt
    (horizonAxialProfile_pos S right hy).ne'
  have rd:DifferentiableAt ℝ radialPoint z:=(radialPoint_hasFDerivAt ha).differentiableAt
  have b3:DifferentiableAt ℝ (lift3 b) z:=(bs.differentiableAt (by simp)).comp z rd
  have c3:DifferentiableAt ℝ (lift3 c) z:=(cs.differentiableAt (by simp)).comp z rd
  have flux(i:Fin 3){w:E₃}(hw:radialProj w≠0)(hwy:(radialPoint w).2∈Ioo (0:ℝ) Real.pi):
      horizonDensityLift3 S right w*partialDeriv i (horizonLogAxial3 S right) w=
      if i=2 then lift3 c w else w i*lift3 b w:=by
    have D:=lift3_partial hw ((horizonLogAxialProfile_smoothAt S right hwy).differentiableAt (by simp)) i
    change lift3 a w*partialDeriv i (lift3 u) w=_
    rw [D]
    have hr(j:Fin 2):orbD j u (radialPoint w)=orbD j v (radialPoint w)/v (radialPoint w):=
      log_rate (vs.differentiable (by simp) _) (horizonAxialProfile_pos S right hwy).ne' j
    by_cases hi:i=2
    · rw [ite_eq_left hi,ite_eq_left hi,hr]
      unfold lift3 c
      ring
    · rw [ite_eq_right hi,ite_eq_right hi,hr,gfac (radialPoint w)]
      change a (radialPoint w)*(w i/‖radialProj w‖*(‖radialProj w‖*g (radialPoint w)/v (radialPoint w)))=
        w i*(a (radialPoint w)*g (radialPoint w)/v (radialPoint w))
      field_simp [(norm_pos_iff.mpr hw).ne']
  have near:∀ᶠ w in 𝓝 z,radialProj w≠0:=
    ((isClosed_singleton (X:=E₂) (x:=0)).isOpen_compl.preimage radialProj.continuous).mem_nhds ha
  have ny:∀ᶠ w in 𝓝 z,(radialPoint w).2∈Ioo (0:ℝ) Real.pi:=
    (isOpen_Ioo.preimage (continuous_snd.comp radialPoint_continuous)).mem_nhds hy
  have h0:(fun w=>horizonDensityLift3 S right w*partialDeriv 0 (horizonLogAxial3 S right) w)=ᶠ[𝓝 z]
      fun w=>w 0*lift3 b w:=by
    filter_upwards [near,ny] with w hw hyw
    simpa using flux 0 hw hyw
  have h1:(fun w=>horizonDensityLift3 S right w*partialDeriv 1 (horizonLogAxial3 S right) w)=ᶠ[𝓝 z]
      fun w=>w 1*lift3 b w:=by
    filter_upwards [near,ny] with w hw hyw
    simpa using flux 1 hw hyw
  have h2:(fun w=>horizonDensityLift3 S right w*partialDeriv 2 (horizonLogAxial3 S right) w)=ᶠ[𝓝 z]
      lift3 c:=by
    filter_upwards [near,ny] with w hw hyw
    simpa using flux 2 hw hyw
  unfold conductivityDiv
  simp only [Fin.sum_univ_three]
  rw [partial_eq_germ 0 h0,partial_eq_germ 1 h1,partial_eq_germ 2 h2,
    partial_coordinate_product 0 0 b3,partial_coordinate_product 1 1 b3,
    lift3_partial ha (bs.differentiableAt (by simp)) 0,
    lift3_partial ha (bs.differentiableAt (by simp)) 1,
    lift3_partial ha (cs.differentiableAt (by simp)) 2]
  have neary:∀ᶠ q:OrbitPlane in 𝓝 p,q.2∈Ioo (0:ℝ) Real.pi:=
    (isOpen_Ioo.preimage continuous_snd).mem_nhds hy
  have er0:(fun q=>q.1*a q*orbD 0 u q)=ᶠ[𝓝 p] fun q=>q.1^2*b q:=by
    filter_upwards [neary] with q hq
    change q.1*a q*orbD 0 (fun w=>Real.log (v w)) q=_
    rw [log_rate (vs.differentiable (by simp) q) (horizonAxialProfile_pos S right hq).ne',gfac q]
    unfold b
    ring
  have er1:(fun q=>q.1*a q*orbD 1 u q)=ᶠ[𝓝 p] fun q=>q.1*c q:=by
    filter_upwards [neary] with q hq
    change q.1*a q*orbD 1 (fun w=>Real.log (v w)) q=_
    rw [log_rate (vs.differentiable (by simp) q) (horizonAxialProfile_pos S right hq).ne']
    unfold c
    ring
  have H:=horizonLogAxial_weighted_equation S T right hx hy
  change orbD 0 (fun q=>q.1*a q*orbD 0 u q) p+
    orbD 1 (fun q=>q.1*a q*orbD 1 u q) p= -p.1*a p*horizonLogAxialSource S T right p at H
  have d0eq:orbD 0 (fun q=>q.1*a q*orbD 0 u q) p=orbD 0 (fun q=>q.1^2*b q) p:=by
    unfold orbD
    rw [er0.fderiv_eq]
  have d1eq:orbD 1 (fun q=>q.1*a q*orbD 1 u q) p=orbD 1 (fun q=>q.1*c q) p:=by
    unfold orbD
    rw [er1.fderiv_eq]
  rw [d0eq,d1eq] at H
  have D0:orbD 0 (fun q=>q.1^2*b q) p=2*p.1*b p+p.1^2*orbD 0 b p:=by
    unfold orbD
    change fderiv ℝ ((fun q:OrbitPlane=>q.1^2)*b) p (planarBasis 0)=_
    rw [(((hasFDerivAt_fst (𝕜:=ℝ) (p:=p)).pow 2).mul (bs.differentiableAt (by simp)).hasFDerivAt).fderiv]
    simp [planarBasis]
    ring
  have D1:orbD 1 (fun q=>q.1*c q) p=p.1*orbD 1 c p:=by
    unfold orbD
    change fderiv ℝ ((Prod.fst:OrbitPlane→ℝ)*c) p (planarBasis 1)=_
    rw [((hasFDerivAt_fst (𝕜:=ℝ) (p:=p)).mul (cs.differentiableAt (by simp)).hasFDerivAt).fderiv]
    simp [planarBasis]
  rw [D0,D1] at H
  have E:2*b p+p.1*orbD 0 b p+orbD 1 c p= -a p*horizonLogAxialSource S T right p:=by
    apply (mul_left_cancel₀ hx.1.ne')
    linear_combination H
  have RN:‖radialProj z‖^2=(z 0)^2+(z 1)^2:=radialNorm_sq z
  simp [stdBasis,lift3]
  change b p+z 0*(z 0/‖radialProj z‖*orbD 0 b p)+
      (b p+z 1*(z 1/‖radialProj z‖*orbD 0 b p))+orbD 1 c p=
      -(a p*horizonLogAxialSource S T right p)
  change 2*b p+‖radialProj z‖*orbD 0 b p+orbD 1 c p=_ at E
  field_simp [(norm_pos_iff.mpr ha).ne']
  linear_combination ‖radialProj z‖*E - orbD 0 b p*RN

/-- The actual lifted axial logarithm satisfies the weighted equation
also on its radial axis, without assigning any singular derivative there. -/
theorem horizonLogAxial3_equation (S:Space)(T:GlobalTwist S)(right:Bool)
    {z:E₃}(hz:z∈horizonCylinder3 S):
    conductivityDiv (horizonDensityLift3 S right) (horizonLogAxial3 S right) z=
      -horizonDensityLift3 S right z*lift3 (horizonLogAxialSource S T right) z:=by
  by_cases ha:radialProj z=0
  · let U:=horizonCylinder3 S
    let a:=horizonDensityLift3 S right
    let u:=horizonLogAxial3 S right
    let D:=conductivityDiv a u
    let G:=fun w=> -a w*lift3 (horizonLogAxialSource S T right) w
    have ho:IsOpen U:=horizonCylinder3_open S
    have AS:ContDiff ℝ ∞ a:=horizonDensityLift3_smooth S right
    have US:ContDiffOn ℝ ∞ u U:=horizonLogAxial3_smoothOn S right
    have fs:∀i:Fin 3,ContDiffOn ℝ ∞ (fun z=>a z*partialDeriv i u z) U:=fun i=>
      AS.contDiffOn.mul (((US.fderiv_of_isOpen ho (m:=∞) (by simp)).clm_apply contDiffOn_const))
    have H:ContinuousOn D U:=by
      unfold D conductivityDiv partialDeriv
      apply continuousOn_finsetSum
      intro i _
      exact (((fs i).fderiv_of_isOpen ho (m:=∞) (by simp)).clm_apply contDiffOn_const).continuousOn
    have HG:ContinuousOn G U:=AS.continuous.continuousOn.neg.mul
      (horizonLogAxial_source_continuousOn S T right)
    let path:ℝ→E₃:=fun t=>z+t•stdBasis (0:Fin 3)
    have pathc:Continuous path:=continuous_const.add (continuous_id.smul continuous_const)
    have path0:path 0=z:=by simp [path]
    have P:Tendsto path (𝓝[>] (0:ℝ)) (𝓝 z):=by
      rw [←path0]
      exact pathc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hrad:∀t>0,radialProj (path t)≠0:=by
      intro t ht hp
      have A:=(radialAxis_zero_iff z).mp ha
      have B:=((radialAxis_zero_iff (path t)).mp hp).1
      change (path t) 0=0 at B
      simp [path,A.1,stdBasis] at B
      linarith
    have E:∀ᶠ t in 𝓝[>] (0:ℝ),D (path t)=G (path t):=by
      filter_upwards [P.eventually (ho.mem_nhds hz),self_mem_nhdsWithin] with t ht ht0
      exact horizonLogAxial3_equation_away S T right ht (hrad t ht0)
    have T0:Tendsto (D∘path) (𝓝[>] (0:ℝ)) (𝓝 (D z)):=
      (H.continuousAt (ho.mem_nhds hz)).tendsto.comp P
    have T1:Tendsto (G∘path) (𝓝[>] (0:ℝ)) (𝓝 (G z)):=
      (HG.continuousAt (ho.mem_nhds hz)).tendsto.comp P
    exact tendsto_nhds_unique T0 (T1.congr' (E.mono fun _ h=>h.symm))
  · exact horizonLogAxial3_equation_away S T right hz ha

theorem horizonLogAxial3_superharmonic (S:Space)(T:GlobalTwist S)(right:Bool)
    {z:E₃}(hz:z∈horizonCylinder3 S):
    conductivityDiv (horizonDensityLift3 S right) (horizonLogAxial3 S right) z≤0:=by
  rw [horizonLogAxial3_equation S T right hz]
  have h:0≤lift3 (horizonLogAxialSource S T right) z:=by
    unfold lift3 horizonLogAxialSource
    exact add_nonneg (mul_nonneg S.Λ_pos.le (Real.exp_pos _).le)
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _=>sq_nonneg _))
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (horizonDensityLift3_pos S right hz).le) h

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
