/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHolderBaseZero
public import TruthMines.Results.KerrDeSitterUniqueness.RegularConstraintActual
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannInteriorMax
import Mathlib.Tactic

/-! # Actual regular polar jets in the two-pole Busemann estimate

The three scalar identities are the continuous, regularized limits
of the vacuum radius, logarithmic axial and real Virasoro equations.
Their finite elimination gives the longitudinal lapse curvature
coefficient in the axis expansion. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RegularTrialFields
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.HolderCoefficients

namespace TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget

/-- The smooth extension of cot(y)f_y is the true second derivative
at both axes. It is obtained by exact smooth sine division. -/
theorem exists_axisCot_extension {f:OrbitPlane→ℝ}(hf:ContDiff ℝ ∞ f)
    (he:IsReflectedEven2D f):
    ∃ C:OrbitPlane→ℝ,ContDiff ℝ ∞ C ∧
      (∀p,Real.sin p.2≠0→C p=cotY p*orbD 1 f p) ∧
      ∀p,Real.sin p.2=0→C p=orbD 1 (orbD 1 f) p:=by
  obtain ⟨g,gs,gf⟩:=smooth_divideY (orbD_smooth hf 1)
    (fun p hp=>reflected_derivativeY_zero hf he hp)
  refine ⟨fun p=>Real.cos p.2*g p,(Real.contDiff_cos.comp contDiff_snd).mul gs,?_,?_⟩
  · intro p hp
    rw [gf p]
    unfold cotY
    field_simp [hp]
  · intro p hp
    rw [funext gf]
    change Real.cos p.2*g p=orbD 1 (fun q=>sineCoord 1 q*g q) p
    rw [orbD_mul (sineCoord_smooth 1) gs,sineCoord_first]
    simp [sineCoord,cosineCoord,hp]

theorem nativeRegularConstraint_exterior_zero (S:Space)(T:GlobalTwist S)
    {p:OrbitPlane}(hp:p∈Exterior):
    (nativeRegularFields S T).regularConstraint S.μ T.J p=0:=by
  rw [(nativeRegularFields S T).regularConstraint_eq_routhian S.μ T.J hp,
    nativeRegularFields_rho,nativeRegularFields_conformalLogField,
    nativeRegularFields_routhianTargetLog,nativeRegularFields_twist]
  have E:=routhian_euler_lagrange_and_virasoro_equivalence (Λ:=S.Λ)
    S.μ_pos.ne' (isOpen_Ioo.prod isOpen_Ioo) hp
    ((U_smooth S).of_le (by simp)).contDiffOn ((V_smooth S).of_le (by simp)).contDiffOn
    (S.a_smooth.of_le (by simp)).contDiffOn (T.smooth.of_le (by simp)).contDiffOn
    (fun q hq=>U_pos S hq) (fun q hq=>V_pos S hq)
  dsimp only at E
  rw [E.2.2.2.2,virasoro_real S T hp,virasoro_imag S T hp]
  simp

theorem nativeAxis_log_tangent (S:Space)(T:GlobalTwist S){x y:ℝ}
    (hx:x∈Ioo 0 Real.pi)(hy:y=0∨y=Real.pi):
    orbD 0 (nativeRegularFields S T).a (x,y)=orbD 0 (nativeRegularFields S T).b (x,y):=by
  let F:=nativeRegularFields S T
  have E:(fun t=>F.a (t,y))=ᶠ[𝓝 x] fun t=>F.b (t,y):=by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    change Real.log (S.v₀ (t,y))=S.a (t,y)
    rcases hy with rfl|rfl
    · rw [(S.strut_free_axes t (Ioo_subset_Icc_self ht)).1,Real.log_exp]
    · rw [(S.strut_free_axes t (Ioo_subset_Icc_self ht)).2,Real.log_exp]
  change orbD 0 F.a (x,y)=orbD 0 F.b (x,y)
  rw [←(sliceX_hasDeriv F.a_smooth x y).deriv,←(sliceX_hasDeriv F.b_smooth x y).deriv]
  exact E.deriv_eq

def nativeAxisRadiusX (μ:ℝ)(F:RegularTrialFields)(p:OrbitPlane):ℝ:=
  μ⁻¹^2*(orbD 0 (orbD 0 F.r) p+(orbD 0 F.r p)^2+2*cotX p*orbD 0 F.r p-1)

/-- The actual first three equations needed for the polar coefficient.
The real constraint is divided only on the open exterior; its
smooth normalized limit is evaluated on the axis afterwards. -/
theorem nativeAxis_jet_equations (S:Space)(T:GlobalTwist S){x y:ℝ}
    (hx:x∈Ioo 0 Real.pi)(hy:y=0∨y=Real.pi):
    let F:=nativeRegularFields S T
    let p:OrbitPlane:=(x,y)
    let A:=orbD 1 (orbD 1 F.a) p
    let B:=orbD 1 (orbD 1 F.b) p
    let R:=orbD 1 (orbD 1 F.r) p
    let h:=cotX p+orbD 0 F.r p
    let ax:=orbD 0 F.a p
    let lam:=S.Λ*Real.exp (2*F.b p)
    nativeAxisRadiusX S.μ F p+3*R-1+2*lam=0 ∧
    2*A+R=1-lam-S.μ⁻¹^2*(orbD 0 (orbD 0 F.a) p+h*ax) ∧
    nativeAxisRadiusX S.μ F p+1-R-2*A+2*B-
      4*S.μ⁻¹^2*h*ax+2*S.μ⁻¹^2*ax^2=0:=by
  let F:=nativeRegularFields S T
  obtain ⟨Cr,Cr_s,Cr_eq,Cr_ax⟩:=exists_axisCot_extension F.r_smooth F.r_reflected
  obtain ⟨Ca,Ca_s,Ca_eq,Ca_ax⟩:=exists_axisCot_extension F.a_smooth F.a_reflected
  obtain ⟨Cb,Cb_s,Cb_eq,Cb_ax⟩:=exists_axisCot_extension F.b_smooth F.b_reflected
  let cx:=Real.cos x/Real.sin x
  let rx:=fun z:ℝ=>orbD 0 F.r (x,z)
  let ry:=fun z:ℝ=>orbD 1 F.r (x,z)
  let rxx:=fun z:ℝ=>orbD 0 (orbD 0 F.r) (x,z)
  let ryy:=fun z:ℝ=>orbD 1 (orbD 1 F.r) (x,z)
  let ax:=fun z:ℝ=>orbD 0 F.a (x,z)
  let ay:=fun z:ℝ=>orbD 1 F.a (x,z)
  let axx:=fun z:ℝ=>orbD 0 (orbD 0 F.a) (x,z)
  let ayy:=fun z:ℝ=>orbD 1 (orbD 1 F.a) (x,z)
  let bx:=fun z:ℝ=>orbD 0 F.b (x,z)
  let byy:=fun z:ℝ=>orbD 1 F.b (x,z)
  let Bx:=fun z:ℝ=>F.Bx (x,z)
  let By:=fun z:ℝ=>F.By T.J (x,z)
  let b:=fun z:ℝ=>F.b (x,z)
  let cr:=fun z:ℝ=>Cr (x,z)
  let ca:=fun z:ℝ=>Ca (x,z)
  let cb:=fun z:ℝ=>Cb (x,z)
  let K:=fun z:ℝ=>S.μ⁻¹^2*(rxx z+(rx z)^2+2*cx*rx z-1)
  let R0:=fun z:ℝ=>K z+ryy z+(ry z)^2+2*cr z-1+2*S.Λ*Real.exp (2*b z)
  let R1:=fun z:ℝ=>S.μ⁻¹^2*(axx z+cx*ax z)+ayy z+ca z+cr z+
    S.μ⁻¹^2*(rx z*ax z)+ry z*ay z-1+2*(S.μ⁻¹^2*(Bx z)^2+(By z)^2)+S.Λ*Real.exp (2*b z)
  let C:=fun z:ℝ=>K z-(ryy z+(ry z)^2+2*cr z-1)-
    2*S.μ⁻¹^2*(rx z+cx)*(ax z+bx z)+2*(ry z*(ay z+byy z)+ca z+cb z)+
    2*(S.μ⁻¹^2*(ax z)^2-(ay z)^2)+2*(cr z-2*ca z)+2*(S.μ⁻¹^2*(Bx z)^2-(By z)^2)
  have lc{g:OrbitPlane→ℝ}(hs:ContDiff ℝ ∞ g):Continuous (fun z:ℝ=>g (x,z)):=
    hs.continuous.comp (continuous_const.prodMk continuous_id)
  have rx_c:Continuous rx:=lc (orbD_smooth F.r_smooth 0)
  have ry_c:Continuous ry:=lc (orbD_smooth F.r_smooth 1)
  have rxx_c:Continuous rxx:=lc (orbD_smooth (orbD_smooth F.r_smooth 0) 0)
  have ryy_c:Continuous ryy:=lc (orbD_smooth (orbD_smooth F.r_smooth 1) 1)
  have ax_c:Continuous ax:=lc (orbD_smooth F.a_smooth 0)
  have ay_c:Continuous ay:=lc (orbD_smooth F.a_smooth 1)
  have axx_c:Continuous axx:=lc (orbD_smooth (orbD_smooth F.a_smooth 0) 0)
  have ayy_c:Continuous ayy:=lc (orbD_smooth (orbD_smooth F.a_smooth 1) 1)
  have bx_c:Continuous bx:=lc (orbD_smooth F.b_smooth 0)
  have byy_c:Continuous byy:=lc (orbD_smooth F.b_smooth 1)
  have Bx_c:Continuous Bx:=lc F.Bx_smooth
  have By_c:Continuous By:=lc (F.By_smooth T.J)
  have b_c:Continuous b:=lc F.b_smooth
  have cr_c:Continuous cr:=lc Cr_s
  have ca_c:Continuous ca:=lc Ca_s
  have cb_c:Continuous cb:=lc Cb_s
  have Kc:Continuous K:=by dsimp only [K];fun_prop
  have R0c:Continuous R0:=by dsimp only [R0];fun_prop
  have R1c:Continuous R1:=by dsimp only [R1];fun_prop
  have Cc:Continuous C:=by dsimp only [C];fun_prop
  have h0:EqOn R0 (fun _=>0) (Ioo 0 Real.pi):=by
    intro z hz
    have hp:(x,z)∈Exterior:=⟨hx,hz⟩
    have hsin:Real.sin z≠0:=(Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2).ne'
    rw [show R0 z=F.regularTrialRow S.μ S.Λ T.J 0 (x,z) by
      dsimp only [R0,K,rx,ry,rxx,ryy,cr,b,cx]
      rw [Cr_eq _ hsin]
      norm_num [regularTrialRow,angularScalarRow,cotX]
      have hd:conformalDot S.μ F.r F.r (x,z)=
        S.μ⁻¹^2*(orbD 0 F.r (x,z)*orbD 0 F.r (x,z))+orbD 1 F.r (x,z)*orbD 1 F.r (x,z):=rfl
      rw [hd]
      ring]
    exact nativeRegularTrialRows_zero S T hp 0
  have h1:EqOn R1 (fun _=>0) (Ioo 0 Real.pi):=by
    intro z hz
    have hp:(x,z)∈Exterior:=⟨hx,hz⟩
    have hsin:Real.sin z≠0:=(Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2).ne'
    rw [show R1 z=F.regularTrialRow S.μ S.Λ T.J 1 (x,z) by
      dsimp only [R1,rx,ry,ax,ay,axx,ayy,ca,cr,Bx,By,b,cx]
      rw [Ca_eq _ hsin,Cr_eq _ hsin]
      norm_num [regularTrialRow,angularScalarRow,trialSpinDensity,cotX]
      have hd:conformalDot S.μ F.r F.a (x,z)=
        S.μ⁻¹^2*(orbD 0 F.r (x,z)*orbD 0 F.a (x,z))+orbD 1 F.r (x,z)*orbD 1 F.a (x,z):=rfl
      rw [hd]
      ring]
    exact nativeRegularTrialRows_zero S T hp 1
  have hC:EqOn C (fun _=>0) (Ioo 0 Real.pi):=by
    intro z hz
    have hp:(x,z)∈Exterior:=⟨hx,hz⟩
    have hsin:Real.sin z≠0:=(Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2).ne'
    have hRe:F.constraintRe4 S.μ T.J (x,z)=0:=by
      have E:=congrArg Complex.re (nativeRegularConstraint_exterior_zero S T hp)
      simp [regularConstraint,Complex.add_re,Complex.mul_re] at E
      linarith
    have Cnorm:F.constraintRe4 S.μ T.J (x,z)=F.rho (x,z)*C z:=by
      unfold constraintRe4
      rw [(F.trial_rho_sameDir hp 0).1,(F.trial_rho_sameDir hp 0).2,
        (F.trial_rho_sameDir hp 1).1,(F.trial_rho_sameDir hp 1).2]
      dsimp only [C,K,rx,ry,rxx,ryy,ax,ay,bx,byy,Bx,By,cr,ca,cb,cx]
      rw [Cr_eq _ hsin,Ca_eq _ hsin,Cb_eq _ hsin]
      unfold cotCoordinate sineCoord cosineCoord cotY rho
      norm_num
      field_simp [hsin,(Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne']
      ring
    exact (mul_eq_zero.mp (Cnorm.symm.trans hRe)).resolve_left (F.rho_pos hp).ne'
  have hyc:y∈Icc 0 Real.pi:=by rcases hy with rfl|rfl <;> simp [Real.pi_nonneg]
  have Z0:=h0.closure R0c continuous_const
  have Z1:=h1.closure R1c continuous_const
  have ZC:=hC.closure Cc continuous_const
  rw [closure_Ioo Real.pi_pos.ne] at Z0 Z1 ZC
  have hZ0:R0 y=0:=Z0 hyc
  have hZ1:R1 y=0:=Z1 hyc
  have hZC:C y=0:=ZC hyc
  have hs:Real.sin y=0:=by rcases hy with rfl|rfl <;>simp
  have hr:ry y=0:=reflected_derivativeY_zero F.r_smooth F.r_reflected hs
  have ha:ay y=0:=reflected_derivativeY_zero F.a_smooth F.a_reflected hs
  have hb:byy y=0:=reflected_derivativeY_zero F.b_smooth F.b_reflected hs
  have hBx:Bx y=0:=by simp [Bx,RegularTrialFields.Bx,hs]
  have hBy:By y=0:=by simp [By,RegularTrialFields.By,hs]
  have ht:ax y=bx y:=nativeAxis_log_tangent S T hx hy
  have hcr:cr y=ryy y:=Cr_ax _ hs
  have hca:ca y=ayy y:=Ca_ax _ hs
  have hcb:cb y=orbD 1 (orbD 1 F.b) (x,y):=Cb_ax _ hs
  change K y+3*ryy y-1+2*(S.Λ*Real.exp (2*b y))=0 ∧
    2*ayy y+ryy y=1-S.Λ*Real.exp (2*b y)-S.μ⁻¹^2*(axx y+(cx+rx y)*ax y) ∧
    K y+1-ryy y-2*ayy y+2*orbD 1 (orbD 1 F.b) (x,y)-
      4*S.μ⁻¹^2*(cx+rx y)*ax y+2*S.μ⁻¹^2*(ax y)^2=0
  dsimp only [R0] at hZ0
  rw [hr,hcr] at hZ0
  dsimp only [R1] at hZ1
  rw [hr,ha,hca,hcr,hBx,hBy] at hZ1
  dsimp only [C] at hZC
  rw [hr,ha,hb,hcr,hca,hcb,hBx,hBy,←ht] at hZC
  exact ⟨by linarith only [hZ0],by linarith only [hZ1],by linarith only [hZC]⟩

/-- Actual polar coefficient of the geometric lapse curvature. The
coefficient of y² in log V after removing log y is (a_yy−1/3),
where a is the smooth logarithm of the axial sine quotient. -/
theorem nativeAxis_jet_relation (S:Space)(T:GlobalTwist S){x y:ℝ}
    (hx:x∈Ioo 0 Real.pi)(hy:y=0∨y=Real.pi):
    let F:=nativeRegularFields S T
    let p:OrbitPlane:=(x,y)
    3*orbD 1 (orbD 1 F.a) p-1-orbD 1 (orbD 1 F.b) p+
      S.μ⁻¹^2*(orbD 0 F.b p)^2=
      S.μ⁻¹^2*(orbD 0 (orbD 0 S.U) p-orbD 0 F.b p*orbD 0 S.U p)/S.U p:=by
  let F:=nativeRegularFields S T
  let p:OrbitPlane:=(x,y)
  have ht:orbD 0 F.a p=orbD 0 F.b p:=nativeAxis_log_tangent S T hx hy
  obtain ⟨h0,h1,h2⟩:=nativeAxis_jet_equations S T hx hy
  have h0':nativeAxisRadiusX S.μ F p+3*orbD 1 (orbD 1 F.r) p-1+
      2*(S.Λ*Real.exp (2*F.b p))=0:=h0
  have h1':2*orbD 1 (orbD 1 F.a) p+orbD 1 (orbD 1 F.r) p=
      1-S.Λ*Real.exp (2*F.b p)-S.μ⁻¹^2*(orbD 0 (orbD 0 F.a) p+
        (cotX p+orbD 0 F.r p)*orbD 0 F.a p):=h1
  have h2':nativeAxisRadiusX S.μ F p+1-orbD 1 (orbD 1 F.r) p-
      2*orbD 1 (orbD 1 F.a) p+2*orbD 1 (orbD 1 F.b) p-
      4*S.μ⁻¹^2*(cotX p+orbD 0 F.r p)*orbD 0 F.a p+
      2*S.μ⁻¹^2*(orbD 0 F.a p)^2=0:=h2
  have L:3*orbD 1 (orbD 1 F.a) p-1-orbD 1 (orbD 1 F.b) p+
      S.μ⁻¹^2*(orbD 0 F.a p)^2=
      nativeAxisRadiusX S.μ F p-S.μ⁻¹^2*orbD 0 (orbD 0 F.a) p-
        3*S.μ⁻¹^2*(cotX p+orbD 0 F.r p)*orbD 0 F.a p+
        2*S.μ⁻¹^2*(orbD 0 F.a p)^2:=by
    linarith only [h0',h1',h2']
  let u:=fun q=>F.r q-F.a q
  have us:ContDiff ℝ ∞ u:=F.r_smooth.sub F.a_smooth
  have hxsin:sineCoord 0 p≠0:=(Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2).ne'
  have eU:F.lapse=S.U:=nativeRegularFields_lapse S T
  have dU:orbD 0 u p=orbD 0 F.r p-orbD 0 F.a p:=orbD_sub F.r_smooth F.a_smooth p 0
  have ddU:orbD 0 (orbD 0 u) p=orbD 0 (orbD 0 F.r) p-orbD 0 (orbD 0 F.a) p:=by
    rw [show orbD 0 u=fun q=>orbD 0 F.r q-orbD 0 F.a q from funext fun q=>orbD_sub F.r_smooth F.a_smooth q 0]
    exact orbD_sub (orbD_smooth F.r_smooth 0) (orbD_smooth F.a_smooth 0) p 0
  have U1:orbD 0 S.U p/S.U p=orbD 0 F.r p-orbD 0 F.a p+cotX p:=by
    have H:=sineExp_ratio us 0 0 hxsin
    change orbD 0 F.lapse p/F.lapse p=orbD 0 u p+(if (0:OrbitSlot)=0 then cosineCoord 0 p/sineCoord 0 p else 0) at H
    rw [eU,dU] at H
    simpa [cotX,cosineCoord,sineCoord] using H
  have U2:orbD 0 (orbD 0 S.U) p/S.U p=
      orbD 0 (orbD 0 F.r) p-orbD 0 (orbD 0 F.a) p+
        (orbD 0 F.r p-orbD 0 F.a p)^2+2*cotX p*(orbD 0 F.r p-orbD 0 F.a p)-1:=by
    have H:=sineExp_second_ratio us 0 0 hxsin
    change orbD 0 (orbD 0 F.lapse) p/F.lapse p=
      orbD 0 (orbD 0 u) p+(orbD 0 u p)^2+
        (if (0:OrbitSlot)=0 then 2*(cosineCoord 0 p/sineCoord 0 p)*orbD 0 u p-1 else 0) at H
    rw [eU,dU,ddU] at H
    simp [cosineCoord,sineCoord,cotX] at H ⊢
    linarith only [H]
  change 3*orbD 1 (orbD 1 F.a) p-1-orbD 1 (orbD 1 F.b) p+S.μ⁻¹^2*(orbD 0 F.b p)^2=_
  rw [←ht,L]
  calc _=S.μ⁻¹^2*(orbD 0 (orbD 0 S.U) p/S.U p-
        orbD 0 F.a p*(orbD 0 S.U p/S.U p)):=by
        rw [U1,U2]
        unfold nativeAxisRadiusX
        ring
       _=_:=by ring


end TruthMines.Results.KerrDeSitterUniqueness.BusemannTarget
end
